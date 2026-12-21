// SPDX-License-Identifier: Apache-2.0
package org.oxura.rattle;

import android.content.Context;
import android.graphics.Bitmap;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
import android.graphics.Typeface;
import android.graphics.drawable.Drawable;
import android.text.Layout;
import android.text.StaticLayout;
import android.text.TextPaint;
import android.text.TextUtils;
import android.util.TypedValue;
import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.FloatBuffer;
import java.util.HashMap;
import static android.opengl.GLES30.*;
import static org.oxura.rattle.SceneFrame.*;

/** GL-thread only. No Android widget or Canvas is used for scene composition. */
final class SceneGpu {
    private static final int STRIDE = 20 * 4, BATCH = 128;
    private final Context context;
    private final float dp;
    private final int ink, muted, accent, background, gutter;
    private final FloatBuffer instances = ByteBuffer.allocateDirect(BATCH * STRIDE)
        .order(ByteOrder.nativeOrder()).asFloatBuffer();
    private int width, height, program, viewport, shift, vbo, atlas, atlasWidth, atlasHeight;
    private int blur, step, fbo, lowWidth, lowHeight;
    private final int[] layers = new int[2];
    private static final int[] ICONS = {
        R.drawable.ic_account_balance_wallet, R.drawable.ic_history, R.drawable.ic_tune,
        R.drawable.ic_airplanemode_active, R.drawable.ic_photo_camera, R.drawable.ic_security,
        R.drawable.ic_arrow_back_ios_new, R.drawable.ic_chevron_right
    };
    private final Mask[] icons = new Mask[ICONS.length];
    private final TextPaint[] fonts = new TextPaint[6];
    private final HashMap<String, Mask>[] cache;
    private int nextX, nextY, line;
    private Bitmap scratch;
    private final Canvas canvas = new Canvas();
    private ByteBuffer pixels;
    private SceneFrame last;
    private int lastScroll, lastPull, exitScroll, exitPull;
    private SceneFrame exiting;
    private long started;
    private boolean reverse;

    @SuppressWarnings("unchecked")
    SceneGpu(Context context, int gutter) {
        this.context = context;
        this.gutter = gutter;
        dp = context.getResources().getDisplayMetrics().density;
        ink = context.getColor(R.color.ink);
        muted = context.getColor(R.color.muted);
        accent = context.getColor(R.color.accent);
        background = context.getColor(R.color.background);
        cache = new HashMap[fonts.length];
        int[] sizes = {30, 18, 14, 16, 40, 12};
        for (int i = 0; i < fonts.length; i++) {
            cache[i] = new HashMap<>();
            TextPaint font = fonts[i] = new TextPaint(Paint.ANTI_ALIAS_FLAG | Paint.SUBPIXEL_TEXT_FLAG);
            font.setTextSize(TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, sizes[i],
                context.getResources().getDisplayMetrics()));
            font.setColor(Color.WHITE);
            if (i != 2) font.setTypeface(Typeface.create("sans-serif-medium", 0));
            if (i == 4) font.setLetterSpacing(-.035f);
        }
    }

    private int shader(int type, int resource) {
        StringBuilder text = new StringBuilder();
        try (BufferedReader reader = new BufferedReader(new InputStreamReader(
                context.getResources().openRawResource(resource)))) {
            for (String s; (s = reader.readLine()) != null; ) text.append(s).append('\n');
        } catch (IOException e) { throw new IllegalStateException(e); }
        int shader = glCreateShader(type);
        glShaderSource(shader, text.toString());
        glCompileShader(shader);
        int[] status = new int[1];
        glGetShaderiv(shader, GL_COMPILE_STATUS, status, 0);
        if (status[0] == 0) throw new IllegalStateException(glGetShaderInfoLog(shader));
        return shader;
    }

    private int link(int vert, int frag) {
        int id = glCreateProgram(), v = shader(GL_VERTEX_SHADER, vert), f = shader(GL_FRAGMENT_SHADER, frag);
        glAttachShader(id, v);
        glAttachShader(id, f);
        glLinkProgram(id);
        glDeleteShader(v);
        glDeleteShader(f);
        int[] status = new int[1];
        glGetProgramiv(id, GL_LINK_STATUS, status, 0);
        if (status[0] == 0) throw new IllegalStateException(glGetProgramInfoLog(id));
        return id;
    }

    private void texture(int name, int format, int w, int h) {
        glBindTexture(GL_TEXTURE_2D, name);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MIN_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_MAG_FILTER, GL_LINEAR);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_S, GL_CLAMP_TO_EDGE);
        glTexParameteri(GL_TEXTURE_2D, GL_TEXTURE_WRAP_T, GL_CLAMP_TO_EDGE);
        glTexImage2D(GL_TEXTURE_2D, 0, format, w, h, 0, format == GL_R8 ? GL_RED : GL_RGBA,
            GL_UNSIGNED_BYTE, null);
    }

    void create() {
        program = link(R.raw.scene_vert, R.raw.scene_frag);
        viewport = glGetUniformLocation(program, "viewport");
        shift = glGetUniformLocation(program, "shift");
        int[] id = new int[1];
        glGenBuffers(1, id, 0);
        glBindBuffer(GL_ARRAY_BUFFER, vbo = id[0]);
        glBufferData(GL_ARRAY_BUFFER, STRIDE * BATCH, null, GL_STREAM_DRAW);
        for (int i = 0; i < 5; i++) {
            glEnableVertexAttribArray(i);
            glVertexAttribPointer(i, 4, GL_FLOAT, false, STRIDE, i * 16);
            glVertexAttribDivisor(i, 1);
        }
        glGenTextures(1, id, 0);
        atlas = id[0];
        glBlendFunc(GL_ONE, GL_ONE_MINUS_SRC_ALPHA);
        glClearColor(Color.red(background)/255f, Color.green(background)/255f, Color.blue(background)/255f, 1);
    }

    void resize(int w, int h) {
        width = w;
        height = h;
        last = exiting = null;
        started = 0;
        lowWidth = lowHeight = 0;
        // One line must fit, but a landscape screen doesn't need a square atlas.
        int[] limit = new int[1];
        glGetIntegerv(GL_MAX_TEXTURE_SIZE, limit, 0);
        atlasWidth = Math.min(limit[0], Math.max(512, (w - 2 * gutter + 67) & ~63));
        atlasHeight = Math.min(limit[0], Math.max(512, Math.round(fonts[0].getTextSize() * 8)));
        texture(atlas, GL_R8, atlasWidth, atlasHeight);
        clearAtlas();
    }

    private void clearAtlas() {
        for (HashMap<String, Mask> map : cache) map.clear();
        java.util.Arrays.fill(icons, null);
        nextX = nextY = line = 0;
    }

    private static final class Mask {
        int x, y, width, height, available;
    }

    // Android shapes a complete line (including fallback fonts and bidi). The GPU
    // receives only its coverage, not a screenshot or a software-rendered row.
    private Mask mask(String text, int style, int available) {
        Mask mask = cache[style].get(text);
        if (mask != null && mask.available == available) return mask;
        TextPaint font = fonts[style];
        int w = Math.min(Math.min(available, atlasWidth - 4), (int)Math.ceil(font.measureText(text)) + 2);
        StaticLayout layout = StaticLayout.Builder.obtain(text, 0, text.length(), font, w)
            .setAlignment(Layout.Alignment.ALIGN_NORMAL).setIncludePad(false).setMaxLines(1)
            .setEllipsize(TextUtils.TruncateAt.END).build();
        int h = Math.min(layout.getHeight(), atlasHeight - 2);
        mask = upload(w, h, layout, null);
        mask.available = available;
        cache[style].put(text, mask);
        return mask;
    }

    private Mask icon(int index) {
        if (icons[index] == null) {
            int size = Math.round(26 * dp);
            Drawable vector = context.getDrawable(ICONS[index]);
            vector.setBounds(0, 0, size, size);
            icons[index] = upload(size, size, null, vector);
        }
        return icons[index];
    }

    private Mask upload(int w, int h, StaticLayout layout, Drawable vector) {
        int stride = (w + 5) & ~3, rows = h + 2;
        if (nextX + stride > atlasWidth) { nextY += line; line = nextX = 0; }
        if (nextY + rows > atlasHeight) { flush(); clearAtlas(); }
        if (pixels == null || pixels.capacity() < stride * rows) {
            pixels = ByteBuffer.allocateDirect(stride * rows);
            scratch = Bitmap.createBitmap(stride, rows, Bitmap.Config.ALPHA_8);
        } else scratch.reconfigure(stride, rows, Bitmap.Config.ALPHA_8);
        scratch.eraseColor(0);
        canvas.setBitmap(scratch);
        canvas.translate(1, 1);
        if (vector == null) layout.draw(canvas);
        else vector.draw(canvas);
        canvas.setBitmap(null);
        pixels.clear();
        scratch.copyPixelsToBuffer(pixels);
        pixels.flip();
        glTexSubImage2D(GL_TEXTURE_2D, 0, nextX, nextY, stride, rows, GL_RED, GL_UNSIGNED_BYTE, pixels);
        Mask mask = new Mask();
        mask.x = nextX + 1; mask.y = nextY + 1; mask.width = w; mask.height = h;
        nextX += stride;
        line = Math.max(line, rows);
        return mask;
    }

    private void flush() {
        if (instances.position() == 0) return;
        instances.flip();
        glBindBuffer(GL_ARRAY_BUFFER, vbo);
        glBufferSubData(GL_ARRAY_BUFFER, 0, instances.remaining() * 4, instances);
        glDrawArraysInstanced(GL_TRIANGLE_STRIP, 0, 4, instances.limit() * 4 / STRIDE);
        instances.clear();
    }

    private void color(int argb) {
        instances.put(Color.red(argb)/255f).put(Color.green(argb)/255f)
            .put(Color.blue(argb)/255f).put(Color.alpha(argb)/255f);
    }

    private void quad(float x, float y, float w, float h, int a, int b, float radius, float softness, Mask m) {
        if (!instances.hasRemaining()) flush();
        instances.put(x).put(y).put(w).put(h);
        if (m == null) instances.put(0).put(0).put(0).put(0);
        else instances.put((float)m.x/atlasWidth).put((float)m.y/atlasHeight)
                      .put((float)m.width/atlasWidth).put((float)m.height/atlasHeight);
        color(a); color(b);
        instances.put(radius).put(softness).put(m == null ? 0 : 1).put(0);
    }

    private void page(SceneFrame frame, int scroll, int focus, int pressed, float scale, float offset, int drag) {
        glUseProgram(program);
        glUniform2f(viewport, width, height);
        glUniform1f(shift, offset);
        glBindTexture(GL_TEXTURE_2D, atlas);
        glEnable(GL_BLEND);
        int bg = frame.background == 0 ? background : frame.background;
        int origin = frame.origin(height) + drag, view = frame.viewport(height);
        if (frame.below != null) {
            float inset = frame.layer == SHEET ? 0 : gutter / 2f;
            int dim = Math.round(126 * Math.max(0, 1 - (float)drag / Math.max(1, view))) << 24 | 0x05121c;
            quad(0, 0, width, height, dim, dim, 0, 0, null);
            quad(inset, origin, width - 2*inset, view + (inset == 0 ? 24*dp : 0), bg, bg, 24*dp, 0, null);
            if (frame.layer == SHEET)
                quad(width/2f - 19*dp, origin + 10*dp, 38*dp, 4*dp, muted, muted, 2*dp, 0, null);
            flush();
            glEnable(GL_SCISSOR_TEST);
            glScissor(0, height - origin - view, width, Math.max(0, view - frame.handle()));
        } else if (offset != 0 || bg != background) quad(0, 0, width, height, bg, bg, 0, 0, null);
        for (int i = frame.first(scroll); i < frame.rows.length; i++) {
            if (i < frame.end && frame.tops[i] >= scroll + view) {
                i = frame.end;
                if (i == frame.rows.length) break;
            }
            if (i == frame.end) {
                quad(0, view, width, frame.bar, bg, bg, 0, 0, null);
                int rule = (ink & 0xffffff) | 0x28000000;
                quad(0, view, width, 1, rule, rule, 0, 0, null);
            }
            Item row = frame.rows[i];
            float content = (width - 2f * gutter) / row.columns;
            if (content <= 0 || row.width == 0) continue;
            float zoom = row.key == pressed ? scale : 1;
            float left = gutter + (row.column + (1 - zoom) / 2) * content;
            float top = (i < frame.end ? origin + frame.tops[i] - scroll : view) + (1 - zoom) * row.height * dp / 2;
            float dx = content * zoom / row.width, dy = dp * zoom;
            if (row.key == focus || zoom != 1) {
                int tint = (accent & 0xffffff) | (row.key == focus ? 0x35000000 : 0x21000000);
                quad(left - 6*dp, top, content * zoom + 12*dp, row.height*dy, tint, tint, 12*dp, 0, null);
            }
            if (row.kind == TILE) {
                int divider = (ink & 0xffffff) | 0x20000000;
                quad(left, top + row.height*dy - 1, content * zoom, 1, divider, divider, 0, 0, null);
            }
            boolean inverse = false;
            for (Part p : row.parts()) {
                float x = left + p.x * dx, y = top + p.y * dy, w = p.w * dx, h = p.h * dy;
                if (p.kind == SURFACE) {
                    if (p.shadow > 0) quad(x, y + p.shadow*dy*.6f, w, h, 0x35061723, 0x35061723,
                        p.radius*dy, Math.min(32, p.shadow)*dy, null);
                    quad(x, y, w, h, p.from, p.to, p.radius * dy, 0, null);
                } else if (p.kind == TRACK || p.kind == FILL) {
                    int c = p.kind == TRACK ? (inverse ? 0x52ffffff : (ink & 0xffffff) | 0x26000000)
                                            : (inverse ? 0xff86ebc9 : accent);
                    quad(x, y, w, h, c, c, h/2, 0, null);
                } else if (p.kind == PAINT && (p.to & 0x10000) != 0) {
                    float side = Math.min(Math.min(w, h), 32 * dy);
                    quad(x + (w-side)/2, y + (h-side)/2, side, side, p.from, p.from, 0, 0, icon(p.to & 255));
                } else if (p.text != null && w > 0) {
                    inverse = p.kind >= INVERSE_TITLE && p.kind <= INVERSE_NOTE;
                    int style = p.kind == PAINT ? p.to & 255 : p.kind >= AMOUNT ? 7 + p.kind - AMOUNT
                        : p.kind - (inverse ? INVERSE_TITLE : TITLE);
                    if (style >= 7) style -= 3;
                    else if (style >= 4) style -= 4;
                    int c = p.kind == PAINT ? p.from : inverse ? Color.WHITE : style == 2 ? muted : style == 3 ? accent : ink;
                    Mask m = mask(p.text, style, Math.max(1, Math.round(p.w * content / row.width)));
                    float mw = m.width * zoom, mh = m.height * zoom;
                    int align = p.kind == PAINT ? p.to >> 8 : p.kind == ACTION && row.kind != BACK ? 2 : 0;
                    if (align == 1) x += (w - mw) / 2;
                    else if (align == 2) x += w - mw;
                    quad(x, y + (h - mh)/2, mw, mh, c, c, 0, 0, m);
                }
            }
        }
        flush();
        if (frame.below != null) glDisable(GL_SCISSOR_TEST);
    }

    private void target(int layer) {
        glBindFramebuffer(GL_FRAMEBUFFER, fbo);
        glFramebufferTexture2D(GL_FRAMEBUFFER, GL_COLOR_ATTACHMENT0, GL_TEXTURE_2D, layers[layer], 0);
        if (glCheckFramebufferStatus(GL_FRAMEBUFFER) != GL_FRAMEBUFFER_COMPLETE)
            throw new IllegalStateException("Incomplete transition framebuffer");
        glViewport(0, 0, lowWidth, lowHeight);
    }

    private void filter(int layer, float x, float y) {
        glDisable(GL_BLEND);
        glUseProgram(blur);
        glBindTexture(GL_TEXTURE_2D, layers[layer]);
        glUniform2f(step, x, y);
        glDrawArrays(GL_TRIANGLE_STRIP, 0, 4);
    }

    private void capture() {
        if (blur == 0) {
            blur = link(R.raw.blur_vert, R.raw.blur_frag);
            step = glGetUniformLocation(blur, "stepUV");
            int[] id = new int[1];
            glGenFramebuffers(1, id, 0);
            fbo = id[0];
            glGenTextures(2, layers, 0);
        }
        if (lowWidth == 0) {
            lowWidth = Math.max(1, width / 4); lowHeight = Math.max(1, height / 4);
            for (int name : layers) texture(name, GL_RGBA8, lowWidth, lowHeight);
        }
        target(0);
        glClear(GL_COLOR_BUFFER_BIT);
        page(last, lastScroll, 0, 0, 1, 0, 0);
        target(1);
        filter(0, 1f / lowWidth, 0);
        glBindFramebuffer(GL_FRAMEBUFFER, 0);
    }

    boolean draw(SceneFrame frame, int scroll, int focus, int pressed, float scale, boolean animate,
                 int drag, int under) {
        if (!animate || frame.below != null) { started = 0; exiting = null; }
        else if (last != null && last.below != null) {
            if (last.layer == SHEET) {
                exiting = last;
                exitScroll = lastScroll;
                exitPull = lastPull;
                started = System.nanoTime();
            }
        } else if (last != null && last.page != frame.page) {
            exiting = null;
            reverse = last.back >= 0 && frame.back < 0;
            capture();
            started = System.nanoTime();
        }
        glViewport(0, 0, width, height);
        float offset = 0;
        if (started != 0 && exiting == null) {
            float t = (System.nanoTime() - started) / (reverse ? 185000000f : 235000000f);
            if (t < 1) {
                filter(1, 0, 1f / lowHeight);
                offset = (reverse ? -1 : 1) * width * (1-t)*(1-t)*(1-t);
            } else started = 0;
        }
        if (offset == 0) glClear(GL_COLOR_BUFFER_BIT);
        if (frame.below != null) page(frame.below, under, 0, 0, 1, 0, 0);
        page(frame, scroll, focus, pressed, scale, offset, drag);
        if (exiting != null) {
            float t = (System.nanoTime() - started) / 165000000f;
            if (t >= 1) { exiting = null; started = 0; }
            else page(exiting, exitScroll, 0, 0, 1, 0,
                exitPull + Math.round((exiting.viewport(height) - exitPull) * t * (2 - t)));
        }
        last = frame;
        lastScroll = scroll;
        lastPull = drag;
        return started != 0;
    }
}
