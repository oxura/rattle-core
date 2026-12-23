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
    // Backdrop radius is in scratch texels. Sample adjacent pairs
    // together rather than spacing a fixed number of taps farther apart.
    if (radius > 0.0) {
        vec4 sum = texture(source, uv);
        float total = 1.0;
        // At i = 1.5, 3.5, ... the first squared distance is 2.25,
        // the first difference 10, and every second difference 8.
        vec3 kernel = exp(vec3(2.25, 10.0, 8.0) * (-4.5 / (radius * radius)));
        float weight = 2.0 * kernel.x;
        float ratio = kernel.y;
        for (float i = 1.5; i <= radius; i += 2.0) {
            sum += (texture(source, uv - stepUV * i) + texture(source, uv + stepUV * i)) * weight;
            total += 2.0 * weight;
            weight *= ratio;
            ratio *= kernel.z;
        }
        outColor = sum / total;
        return;
    }
    if (stepUV == vec2(0.0)) { outColor = texture(source, uv); return; }
    // Transition: nine symmetric Gaussian taps using five bilinear samples.
    vec4 sum = texture(source, uv) * 0.227027;
    vec2 a = stepUV * 1.384615;
    vec2 b = stepUV * 3.230769;
    sum += (texture(source, uv-a) + texture(source, uv+a)) * 0.316216;
    sum += (texture(source, uv-b) + texture(source, uv+b)) * 0.070270;
    outColor = sum;
}
