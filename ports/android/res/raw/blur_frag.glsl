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
flat in vec4 kernel;
flat in vec2 taps;
out vec4 outColor;

// A direct 8:1 blit could lose six out of every eight source columns.
// Filter the entire half-size capture while applying the Gaussian.
vec4 box(vec2 p, vec2 a) {
    vec2 b = vec2(a.x, -a.y);
    return (texture(source, p - a) + texture(source, p + a))
         + (texture(source, p - b) + texture(source, p + b));
}
void main() {
    if (radius > 0.0) {
        float weight = kernel.y;
        float ratio = kernel.z;
        vec2 size = vec2(textureSize(source, 0));
        if (stepUV.x * size.x > 3.5) {
            vec2 d = 1.0 / size;
            vec4 sum = box(uv, d) * kernel.x;
            for (float i = 1.0; i <= radius; i += 1.0) {
                sum += (box(uv - stepUV * i, d) + box(uv + stepUV * i, d)) * weight;
                weight *= ratio;
                ratio *= kernel.w;
            }
            outColor = 0.25 * sum;
            return;
        }
        vec4 sum = texture(source, uv) * kernel.x;
        for (float i = taps.x; i <= radius; i += taps.y) {
            sum += (texture(source, uv - stepUV * i) + texture(source, uv + stepUV * i)) * weight;
            weight *= ratio;
            ratio *= kernel.w;
        }
        outColor = sum;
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
