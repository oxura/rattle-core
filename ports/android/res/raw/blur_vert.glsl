#version 300 es
// SPDX-License-Identifier: Apache-2.0
#ifdef VULKAN
#define VERTEX_ID gl_VertexIndex
#else
#define VERTEX_ID gl_VertexID
#endif
out vec2 uv;
void main() {
    uv = vec2(VERTEX_ID & 1, VERTEX_ID >> 1);
    gl_Position = vec4(uv * 2.0 - 1.0, 0.0, 1.0);
}
