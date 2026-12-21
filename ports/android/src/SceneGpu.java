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
import java.util.HashMap;
import static android.opengl.GLES30.*;
import static org.oxura.rattle.SceneFrame.*;

/** GL-thread only. No Android widget or Canvas is used for scene composition. */
final class SceneGpu {
    private static final int STRIDE = 44, BATCH = 128;
    private static final int DEVICE = 0, ROW = 1, RECT = 2, SHADOW = 3, BAR = 4,
        ICON = 5, TEXT_LEFT = 6, FOCUS = 9, DIVIDER = 10;
    private static final int INIT = 0, DRAW = 1, PAGE_PASS = 2, FILTER = 3, TEXTURE = 4;
    private static final int TARGET = 5, CLEAR = 6, CLIP = 7, UNCLIP = 8;
    private static final int[] SIZES = {30, 18, 14, 16, 40, 12};
    private final Context context;
    private final float dp;
    private final int ink, muted, accent, background, gutter;
    static native long open(android.view.Surface surface);
    static native void close(long window);
    private static native int submit(ByteBuffer data, int bytes, long window);
    private final ByteBuffer batch = ByteBuffer.allocateDirect(BATCH * STRIDE + 512).order(ByteOrder.nativeOrder());
    private int instances;
    private Item row;
    private float content, rowTop, zoom;
    private boolean needBasis;
    private int width, height, program, viewport, shift, vbo, atlas, atlasWidth, atlasHeight, atlasLimit;
    private int blur, step, fbo, lowWidth, lowHeight;
    private final int[] layers = new int[2];
    private static final int[] ICONS = {
        R.drawable.ic_account_balance_wallet, R.drawable.ic_history, R.drawable.ic_tune,
        R.drawable.ic_airplanemode_active, R.drawable.ic_photo_camera, R.drawable.ic_security,
        R.drawable.ic_arrow_back_ios_new, R.drawable.ic_chevron_right
    };
    private final Mask[] icons = new Mask[ICONS.length];
    private final TextPaint[] fonts = new TextPaint[SIZES.length];
    private final HashMap<String, Mask>[] cache;
    private int nextX, nextY, line;
    private Bitmap scratch;
    private Canvas canvas;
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
    }

    private float sp(int size) {
        return TypedValue.applyDimension(TypedValue.COMPLEX_UNIT_SP, size, context.getResources().getDisplayMetrics());
    }

    private TextPaint font(int i) {
        if (fonts[i] != null) return fonts[i];
        cache[i] = new HashMap<>();
        TextPaint font = fonts[i] = new TextPaint(Paint.ANTI_ALIAS_FLAG | Paint.SUBPIXEL_TEXT_FLAG);
        font.setTextSize(sp(SIZES[i]));
        font.setColor(Color.WHITE);
        if (i != 2) font.setTypeface(Typeface.create("sans-serif-medium", 0));
        if (i == 4) font.setLetterSpacing(-.035f);
        return font;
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

    // Seal a draw when state changes, but keep recording until the frame
    // ends, the arena fills or the host must overwrite a texture in use.
    int present(long window) {
        seal();
        int status = submit(batch, batch.position(), window);
        batch.clear();
        return status;
    }

    private void seal() {
        if (instances == 0) return;
        batch.putInt(instances - 4, batch.position() - instances);
        instances = 0;
        needBasis = true;
    }

    private void command(int op, int object, int bytes) {
        seal();
        if (batch.remaining() < 12 + bytes) present(0);
        batch.putInt(op).putInt(object).putInt(bytes);
    }

    private void texture(int name, int format, int w, int h) {
        command(TEXTURE, name, 12);
        batch.putInt(format).putInt(w).putInt(h);
    }

    void create() {
        program = link(R.raw.scene_vert, R.raw.scene_frag);
        viewport = glGetUniformLocation(program, "viewport");
        shift = glGetUniformLocation(program, "shift");
        int[] id = new int[1];
        glGenBuffers(1, id, 0);
        vbo = id[0];
        command(INIT, vbo, 4);
        batch.putInt(background);
        glGenTextures(1, id, 0);
        atlas = id[0];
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
        atlasLimit = Math.min(limit[0], Math.max(512, Math.round(sp(30) * 8)));
        atlasHeight = Math.min(atlasLimit, Math.max(128, Math.round(sp(40) * 2)));
        texture(atlas, GL_R8, atlasWidth, atlasHeight);
        present(0);
        clearAtlas();
    }

    private void clearAtlas() {
        for (HashMap<String, Mask> map : cache) if (map != null) map.clear();
        java.util.Arrays.fill(icons, null);
        nextX = nextY = line = 0;
    }

    private static final class Mask {
        int x, y, width, height, available;
    }

    // Android shapes a complete line (including fallback fonts and bidi). The GPU
    // receives only its coverage, not a screenshot or a software-rendered row.
    private Mask mask(String text, int style, int available) {
        TextPaint font = font(style);
        Mask mask = cache[style].get(text);
        if (mask != null && mask.available == available) return mask;
        int w = Math.min(Math.min(available, atlasWidth - 4), (int)Math.ceil(font.measureText(text)) + 2);
        StaticLayout layout = StaticLayout.Builder.obtain(text, 0, text.length(), font, w)
            .setAlignment(Layout.Alignment.ALIGN_NORMAL).setIncludePad(false).setMaxLines(1)
            .setEllipsize(TextUtils.TruncateAt.END).build();
        int h = Math.min(layout.getHeight(), atlasLimit - 2);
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
        if (nextY + rows > atlasHeight) {
            if (atlasHeight < atlasLimit) {
                atlasHeight = Math.min(atlasLimit, Math.max(rows, atlasHeight * 2));
                texture(atlas, GL_R8, atlasWidth, atlasHeight);
            }
            present(0);
            clearAtlas();
        }
        if (canvas == null) canvas = new Canvas();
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
        glBindTexture(GL_TEXTURE_2D, atlas);
        glTexSubImage2D(GL_TEXTURE_2D, 0, nextX, nextY, stride, rows, GL_RED, GL_UNSIGNED_BYTE, pixels);
        Mask mask = new Mask();
        mask.x = nextX + 1; mask.y = nextY + 1; mask.width = w; mask.height = h;
        nextX += stride;
        line = Math.max(line, rows);
        return mask;
    }

    private void device(float x, float y, float w, float h, int color, float radius) {
        primitive(DEVICE, x, y, w, h, color, color, radius, 0, null);
    }

    private void primitive(int kind, float x, float y, float w, float h, int a, int b,
                           float radius, float shadow, Mask m) {
        // A split (including an atlas reset) must replay the row transform.
        int bytes = (kind != DEVICE && needBasis ? 2 : 1) * STRIDE;
        if (batch.remaining() < bytes + 12 || instances != 0 && batch.position() - instances + bytes > STRIDE * BATCH)
            present(0);
        if (instances == 0) {
            command(DRAW, vbo, 0);
            instances = batch.position();
        }
        if (kind != DEVICE && needBasis) {
            batch.putInt(ROW).putFloat(gutter).putFloat(rowTop).putFloat(content).putFloat(dp);
            batch.putFloat(row.column).putFloat(zoom).putFloat(row.width).putFloat(row.height).putLong(0);
            needBasis = false;
        }
        batch.putInt(kind).putFloat(x).putFloat(y).putFloat(w).putFloat(h);
        if (m == null) batch.putLong(0);
        else batch.putShort((short)m.x).putShort((short)m.y).putShort((short)m.width).putShort((short)m.height);
        batch.putInt(a).putInt(b).putFloat(radius).putFloat(shadow);
    }

    private void page(SceneFrame frame, int scroll, int focus, int pressed, float scale, float offset, int drag) {
        command(PAGE_PASS, program, 24);
        batch.putInt(viewport).putInt(width).putInt(height).putInt(shift).putFloat(offset).putInt(atlas);
        int bg = frame.background == 0 ? background : frame.background;
        int origin = frame.origin(height) + drag, view = frame.viewport(height);
        if (frame.below != null) {
            float inset = frame.layer == SHEET ? 0 : gutter / 2f;
            int dim = Math.round(126 * Math.max(0, 1 - (float)drag / Math.max(1, view))) << 24 | 0x05121c;
            device(0, 0, width, height, dim, 0);
            device(inset, origin, width - 2*inset, view + (inset == 0 ? 24*dp : 0), bg, 24*dp);
            if (frame.layer == SHEET)
                device(width/2f - 19*dp, origin + 10*dp, 38*dp, 4*dp, muted, 2*dp);
            command(CLIP, width, 16);
            batch.putInt(height).putInt(origin).putInt(view).putInt(frame.handle());
        } else if (offset != 0 || bg != background) device(0, 0, width, height, bg, 0);
        for (int i = frame.first(scroll); i < frame.rows.length; i++) {
            if (i < frame.end && frame.tops[i] >= scroll + view) {
                i = frame.end;
                if (i == frame.rows.length) break;
            }
            if (i == frame.end) {
                device(0, view, width, frame.bar, bg, 0);
                device(0, view, width, 1, (ink & 0xffffff) | 0x28000000, 0);
            }
            row = frame.rows[i];
            content = (width - 2f * gutter) / row.columns;
            if (content <= 0 || row.width == 0) continue;
            zoom = row.key == pressed ? scale : 1;
            rowTop = i < frame.end ? origin + frame.tops[i] - scroll : view;
            needBasis = true;
            if (row.key == focus || zoom != 1) {
                int tint = (accent & 0xffffff) | (row.key == focus ? 0x35000000 : 0x21000000);
                primitive(FOCUS, 0, 0, row.width, row.height, tint, tint, 0, 0, null);
            }
            if (row.kind == TILE) {
                int divider = (ink & 0xffffff) | 0x20000000;
                primitive(DIVIDER, 0, 0, row.width, row.height, divider, divider, 0, 0, null);
            }
            boolean inverse = false;
            for (Part p : row.parts()) {
                if (p.kind == SURFACE) {
                    if (p.shadow > 0) primitive(SHADOW, p.x, p.y, p.w, p.h, 0x35061723, 0x35061723,
                        p.radius, p.shadow, null);
                    primitive(RECT, p.x, p.y, p.w, p.h, p.from, p.to, p.radius, 0, null);
                } else if (p.kind == TRACK || p.kind == FILL) {
                    int c = p.kind == TRACK ? (inverse ? 0x52ffffff : (ink & 0xffffff) | 0x26000000)
                                            : (inverse ? 0xff86ebc9 : accent);
                    primitive(BAR, p.x, p.y, p.w, p.h, c, c, 0, 0, null);
                } else if (p.kind == PAINT && (p.to & 0x10000) != 0) {
                    primitive(ICON, p.x, p.y, p.w, p.h, p.from, p.from, 0, 0, icon(p.to & 255));
                } else if (p.text != null && p.w > 0) {
                    inverse = p.kind >= INVERSE_TITLE && p.kind <= INVERSE_NOTE;
                    int style = p.kind == PAINT ? p.to & 255 : p.kind >= AMOUNT ? 7 + p.kind - AMOUNT
                        : p.kind - (inverse ? INVERSE_TITLE : TITLE);
                    if (style >= 7) style -= 3;
                    else if (style >= 4) style -= 4;
                    int c = p.kind == PAINT ? p.from : inverse ? Color.WHITE : style == 2 ? muted : style == 3 ? accent : ink;
                    Mask m = mask(p.text, style, Math.max(1, Math.round(p.w * content / row.width)));
                    int align = p.kind == PAINT ? p.to >> 8 : p.kind == ACTION && row.kind != BACK ? 2 : 0;
                    primitive(TEXT_LEFT + align, p.x, p.y, p.w, p.h, c, c, 0, 0, m);
                }
            }
        }
        if (frame.below != null) command(UNCLIP, 0, 0);
    }

    private void target(int layer) {
        command(TARGET, layer < 0 ? 0 : fbo, 12);
        if (layer < 0) batch.putInt(0).putInt(width).putInt(height);
        else batch.putInt(layers[layer]).putInt(lowWidth).putInt(lowHeight);
    }

    private void filter(int layer, boolean horizontal) {
        command(FILTER, blur, 16);
        batch.putInt(layers[layer]).putInt(step).putInt(horizontal ? 1 : 0).putInt(horizontal ? lowWidth : lowHeight);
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
        command(CLEAR, 0, 0);
        page(last, lastScroll, 0, 0, 1, 0, 0);
        target(1);
        filter(0, true);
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
        target(-1);
        float offset = 0;
        if (started != 0 && exiting == null) {
            float t = (System.nanoTime() - started) / (reverse ? 185000000f : 235000000f);
            if (t < 1) {
                filter(1, false);
                offset = (reverse ? -1 : 1) * width * (1-t)*(1-t)*(1-t);
            } else started = 0;
        }
        if (offset == 0) command(CLEAR, 0, 0);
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
