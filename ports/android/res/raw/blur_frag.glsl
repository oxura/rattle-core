#version 300 es
// SPDX-License-Identifier: Apache-2.0
precision highp float;
uniform sampler2D source;
#ifdef VULKAN
layout(push_constant) uniform Blur { vec2 stepUV; float radius; };
#else
uniform vec2 stepUV;
uniform float radius;
#endif
in vec2 uv;
out vec4 outColor;
void main() {
    // Backdrop radius is in half-resolution texels. Sample adjacent pairs
    // together rather than spacing a fixed number of taps farther apart.
    if (radius > 0.0) {
        vec4 sum = texture(source, uv);
        float total = 1.0;
        for (float i = 1.5; i <= radius; i += 2.0) {
            float t = i / radius;
            float weight = 2.0 * exp(-4.5 * t * t);
            sum += (texture(source, uv - stepUV * i) + texture(source, uv + stepUV * i)) * weight;
            total += 2.0 * weight;
        }
        outColor = sum / total;
        return;
    }
#ifdef VULKAN
    if (stepUV == vec2(0.0)) { outColor = texture(source, uv); return; }
#endif
    // Transition: nine symmetric Gaussian taps using five bilinear samples.
    vec4 sum = texture(source, uv) * 0.227027;
    vec2 a = stepUV * 1.384615;
    vec2 b = stepUV * 3.230769;
    sum += (texture(source, uv-a) + texture(source, uv+a)) * 0.316216;
    sum += (texture(source, uv-b) + texture(source, uv+b)) * 0.070270;
    outColor = sum;
}
