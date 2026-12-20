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
void main() {
    vec4 color = firstColor;
    if (effect.z > 0.5) {
        color.a *= texture(atlas, texel).r;
    } else {
        float radius = min(effect.x, min(extent.x, extent.y) * 0.5);
        vec2 q = abs(local - 0.5 * extent) - 0.5 * extent + radius;
        float d = length(max(q, vec2(0.0))) + min(max(q.x, q.y), 0.0) - radius;
        float coverage = 1.0 - smoothstep(-0.65, 0.65, d);
        if (effect.y > 0.0) {
            float s = max(d, 0.0) / effect.y;
            coverage = exp(-0.5 * s * s);
        }
        color = mix(firstColor, lastColor, clamp(dot(local / extent, vec2(0.7, 0.3)), 0.0, 1.0));
        color.a *= coverage;
    }
    outColor = vec4(color.rgb * color.a, color.a);
}
