#version 300 es
// SPDX-License-Identifier: Apache-2.0
precision highp float;
uniform sampler2D atlas;
in vec2 local;
in vec2 texel;
flat in vec2 extent;
flat in vec4 firstColor;
flat in vec4 lastColor;
flat in vec4 effect;
out vec4 outColor;
float distanceToPanel(vec2 p) {
    float radius = min(effect.x, min(extent.x, extent.y) * 0.5);
    vec2 q = abs(p - 0.5 * extent) - 0.5 * extent + radius;
    return length(max(q, vec2(0.0))) + min(max(q.x, q.y), 0.0) - radius;
}
float coverage(float d) { return 1.0 - smoothstep(-0.65, 0.65, d); }

vec4 brush(float mode) {
    vec2 uv = local / extent;
    float t = mode < 1.5 ? uv.x : mode < 2.5 ? uv.y : min(length(2.0 * uv - 1.0), 1.0);
    // Interpolate premultiplied colors, including transparent stops.
    vec4 a = vec4(firstColor.rgb * firstColor.a, firstColor.a);
    vec4 b = vec4(lastColor.rgb * lastColor.a, lastColor.a);
    return mix(a, b, t);
}

void main() {
    vec4 color = firstColor;
    if (effect.w == 6.0) {
        // Cut out the unshifted panel: translucent glass must not reveal
        // its own shadow. Spread dilates or erodes the rounded silhouette.
        float d = distanceToPanel(local - texel) - effect.z;
        float falloff = max(0.65, effect.y * 2.5);
        color.a *= (1.0 - smoothstep(-falloff, falloff, d)) * (1.0 - coverage(distanceToPanel(local)));
    } else if (effect.w == 5.0) {
        outColor = texture(atlas, texel) * (color.a * coverage(distanceToPanel(local)));
        return;
    } else if (effect.w > 0.0) {
        float d = distanceToPanel(local);
        float alpha = coverage(d);
        if (effect.y > 0.0) alpha -= coverage(d + effect.y);
        outColor = brush(effect.w - 1.0) * alpha;
        return;
    } else if (effect.y < 0.0) {
        vec2 uv = local / extent - 0.5;
        vec2 ratio = extent / vec2(textureSize(atlas, 0));
        uv *= ratio / max(ratio.x, ratio.y);
        // Android decodes premultiplied RGBA. Do not premultiply it again.
        outColor = texture(atlas, uv + 0.5) * (firstColor.a * coverage(distanceToPanel(local)));
        return;
    } else if (effect.z > 0.5) {
        float alpha = texture(atlas, texel).r;
        if (effect.x > 0.5) {
            outColor = brush(effect.x) * alpha;
            return;
        }
        color.a *= alpha;
    } else {
        float d = distanceToPanel(local);
        float alpha = coverage(d);
        if (effect.y > 0.0) {
            float s = max(d, 0.0) / effect.y;
            alpha = exp(-0.5 * s * s);
        }
        color = mix(firstColor, lastColor, clamp(dot(local / extent, vec2(0.7, 0.3)), 0.0, 1.0));
        color.a *= alpha;
    }
    outColor = vec4(color.rgb * color.a, color.a);
}
