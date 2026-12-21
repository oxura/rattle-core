#version 300 es
// SPDX-License-Identifier: Apache-2.0
precision highp float;
layout(location = 0) in vec4 rect;
#ifdef VULKAN
layout(location = 1) in uvec4 uv;
layout(push_constant) uniform Scene { vec2 viewport; float shift; float scroll; };
#define INSTANCE_ID gl_InstanceIndex
#define VERTEX_ID gl_VertexIndex
#else
layout(location = 1) in vec4 uv;
uniform vec2 viewport;
uniform float shift;
uniform float scroll;
#define INSTANCE_ID gl_InstanceID
#define VERTEX_ID gl_VertexID
#endif
layout(location = 2) in vec4 startColor;
layout(location = 3) in vec4 endColor;
layout(location = 4) in vec2 params;
uniform sampler2D atlas;
out vec2 local;
out vec2 texel;
flat out vec2 extent;
flat out vec4 firstColor;
flat out vec4 lastColor;
flat out vec4 effect;
void main() {
    vec2 corner = vec2(VERTEX_ID & 1, VERTEX_ID >> 1);
    float pad = max(params.y, 0.0) * 3.0;
    local = corner * (rect.zw + 2.0 * pad) - pad;
    // Instance zero in a retained batch is the stationary page background.
    vec2 point = rect.xy + local + vec2(shift, INSTANCE_ID == 0 ? 0.0 : scroll);
    gl_Position = vec4(point / viewport * vec2(2.0, -2.0) + vec2(-1.0, 1.0), 0.0, 1.0);
#ifdef VULKAN
    gl_Position.y = -gl_Position.y;
#endif
    extent = rect.zw;
    texel = (vec2(uv.xy) + vec2(uv.zw) * corner) / vec2(textureSize(atlas, 0));
    // Little-endian ARGB words arrive as normalized BGRA bytes.
    firstColor = startColor.bgra;
    lastColor = endColor.bgra;
    effect = vec4(params, uv.z, 0.0);
}
