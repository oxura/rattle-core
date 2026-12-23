#version 300 es
// SPDX-License-Identifier: Apache-2.0
#ifdef VULKAN
#define VERTEX_ID gl_VertexIndex
layout(push_constant) uniform Blur { vec2 stepUV; float radius; };
#else
#define VERTEX_ID gl_VertexID
uniform vec2 stepUV;
uniform float radius;
#endif
uniform sampler2D source;
out vec2 uv;
flat out vec4 kernel;
flat out vec2 taps;

void main() {
    // One triangle per pass. Avoid helper fragments on a diagonal seam.
    uv = vec2((VERTEX_ID << 1) & 2, VERTEX_ID & 2);
    gl_Position = vec4(uv * 2.0 - 1.0, 0.0, 1.0);
    if (radius <= 0.0) return;

    // Only the horizontal pass can reduce a half-size capture further.
    // Use one bilinear read per 2x2 block or four for a 4x4 block.
    bool single = radius < 5.0 || stepUV.x * float(textureSize(source, 0).x) > 1.5;
    taps = single ? vec2(1.0) : vec2(1.5, 2.0);
    // Initial squared distance and its two finite differences. Compute
    // the exponentials and normalization three times, not per fragment.
    vec3 factors = exp((single ? vec3(1.0, 3.0, 2.0) : vec3(2.25, 10.0, 8.0))
                       * (-4.5 / (radius * radius)));
    float weight = taps.y * factors.x;
    float ratio = factors.y;
    float total = 1.0;
    for (float i = taps.x; i <= radius; i += taps.y) {
        total += 2.0 * weight;
        weight *= ratio;
        ratio *= factors.z;
    }
    kernel = vec4(1.0 / total, taps.y * factors.x / total, factors.yz);
}
