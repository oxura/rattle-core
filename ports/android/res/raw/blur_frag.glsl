#version 300 es
// SPDX-License-Identifier: Apache-2.0
precision highp float;
uniform sampler2D source;
#ifdef VULKAN
layout(push_constant) uniform Blur { vec2 stepUV; };
#else
uniform vec2 stepUV;
#endif
in vec2 uv;
out vec4 outColor;
void main() {
    // Nine symmetric Gaussian taps using five bilinear samples.
    vec4 sum = texture(source, uv) * 0.227027;
    vec2 a = stepUV * 1.384615;
    vec2 b = stepUV * 3.230769;
    sum += (texture(source, uv-a) + texture(source, uv+a)) * 0.316216;
    sum += (texture(source, uv-b) + texture(source, uv+b)) * 0.070270;
    outColor = sum;
}
