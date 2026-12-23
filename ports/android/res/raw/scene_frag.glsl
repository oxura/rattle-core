#version 300 es
// SPDX-License-Identifier: Apache-2.0
precision highp float;
#ifdef VULKAN
layout(set = 0, binding = 0) uniform sampler2D atlas;
layout(set = 1, binding = 0) uniform sampler2D photo;
#else
uniform sampler2D atlas;
uniform sampler2D photo;
#endif
in vec2 local;
in vec2 texel;
flat in vec2 extent;
flat in vec4 firstColor;
flat in vec4 lastColor;
flat in vec4 effect;
flat in vec4 lowerLeft;
flat in vec4 lowerRight;
flat in float continuous;
out vec4 outColor;
float distanceToPanel(vec2 p) {
    vec2 q = abs(p) - extent;
    if (min(q.x, q.y) <= 0.0) return max(q.x, q.y) - effect.x;
    if (continuous > 0.5) {
        vec2 square = q * q;
        return sqrt(sqrt(dot(square, square))) - effect.x;
    }
    return length(q) - effect.x;
}
float coverage(float d) { return 1.0 - smoothstep(-0.65, 0.65, d); }

vec4 brush(float mode, vec2 uv) {
    if (mode < 0.5) return firstColor;
    float t = mode < 1.5 ? uv.x : mode < 2.5 ? uv.y : min(length(2.0 * uv - 1.0), 1.0);
    return mix(firstColor, lastColor, t);
}

void main() {
    vec4 color = firstColor;
    if (effect.w == 8.0) {
        vec2 t = smoothstep(vec2(0.0), vec2(1.0), texel);
        outColor = mix(mix(firstColor, lastColor, t.x), mix(lowerLeft, lowerRight, t.x), t.y)
                 * coverage(distanceToPanel(local));
        return;
    } else if (effect.w == 7.0) {
        float cutout = distanceToPanel(local - texel) + effect.z;
        outColor = color * (coverage(distanceToPanel(local)) * smoothstep(0.0, 1.0, 0.5 + cutout * effect.y));
        return;
    } else if (effect.w == 6.0) {
        // Cut out the unshifted panel: translucent glass must not reveal
        // its own shadow. Spread dilates or erodes the rounded silhouette.
        float panel = distanceToPanel(local);
        if (panel <= -0.65) { outColor = vec4(0.0); return; }
        float d = (texel == vec2(0.0) ? panel : distanceToPanel(local - texel)) - effect.z;
        float shadow = 1.0 - smoothstep(0.0, 1.0, 0.5 + d * effect.y);
        outColor = color * (shadow * smoothstep(-0.65, 0.65, panel));
        return;
    } else if (effect.w == 5.0) {
        outColor = texture(atlas, min(texel, effect.yz)) * (color.a * coverage(distanceToPanel(local)));
        return;
    } else if (effect.w > 0.0) {
        float d = distanceToPanel(local);
        float alpha = coverage(d);
        if (effect.y > 0.0) alpha -= coverage(d + effect.y);
        outColor = brush(effect.w - 1.0, texel) * alpha;
        return;
    } else if (effect.y < 0.0) {
        // Android decodes premultiplied RGBA. Do not premultiply it again.
        outColor = texture(photo, texel) * (firstColor.a * coverage(distanceToPanel(local)));
        return;
    } else if (effect.z > 0.5) {
        float alpha = texture(atlas, texel).r;
        outColor = (effect.x > 0.5 ? brush(effect.x, local) : firstColor) * alpha;
        return;
    } else {
        float d = distanceToPanel(local);
        if (effect.y > 0.0) {
            if (d > 0.0) {
                float s = d * effect.y;
                color.a *= exp(-0.5 * s * s);
            }
        } else {
            color = mix(firstColor, lastColor, texel.x);
            color.a *= coverage(d);
        }
    }
    outColor = vec4(color.rgb * color.a, color.a);
}
