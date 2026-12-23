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
#ifdef VULKAN
layout(set = 0, binding = 0) uniform sampler2D atlas;
layout(set = 1, binding = 0) uniform sampler2D photo;
#else
uniform sampler2D atlas;
uniform sampler2D photo;
#endif
out vec2 local;
out vec2 texel;
flat out vec2 extent;
flat out vec4 firstColor;
flat out vec4 lastColor;
flat out vec4 effect;
void main() {
    vec2 corner = vec2(VERTEX_ID & 1, VERTEX_ID >> 1);
    // Masks use real atlas dimensions. Zero dimensions leave the first
    // short free for a panel brush; 65535 marks a signed shadow payload.
    vec4 data = vec4(uv);
    float mode = data.w == 65535.0 ? 6.0 : data.z == 0.0 ? data.x : 0.0;
    float spread = data.z - 32768.0;
    vec2 offset = mode == 6.0 ? data.xy - 32768.0 : vec2(0.0);
    float pad = mode == 6.0 ? max(0.0, params.y * 2.5 + spread) + 1.0
              : mode == 0.0 ? max(params.y, 0.0) * 3.0 : 0.0;
    // Negative spread can erase a small or shrinking caster entirely.
    if (mode == 6.0 && -2.0 * spread >= min(rect.z, rect.w)) corner = vec2(0.0);
    local = corner * (rect.zw + 2.0 * pad) - pad + offset;
    // Instance zero in a retained batch is the stationary page background.
    vec2 point = rect.xy + local + vec2(shift, INSTANCE_ID == 0 ? 0.0 : scroll);
    gl_Position = vec4(point / viewport * vec2(2.0, -2.0) + vec2(-1.0, 1.0), 0.0, 1.0);
#ifdef VULKAN
    gl_Position.y = -gl_Position.y;
#endif
    extent = rect.zw;
    if (mode == 5.0) {
        vec2 grid = ceil(viewport / (params.y >= 40.0 ? 4.0 : 2.0));
        vec2 sampleAt = point / viewport;
        sampleAt.y = 1.0 - sampleAt.y;
        texel = (sampleAt * grid - data.yw) / vec2(textureSize(atlas, 0));
#ifdef VULKAN
        texel.y = 1.0 - texel.y;
#endif
    } else if (mode == 6.0) {
        texel = offset;
    } else if (params.y < 0.0) {
        // Center crop is affine; compute it at four vertices, not per pixel.
        vec2 ratio = extent / vec2(textureSize(photo, 0));
        texel = (corner - 0.5) * ratio / max(ratio.x, ratio.y) + 0.5;
    } else if (data.z > 0.0) {
        texel = (data.xy + data.zw * corner) / vec2(textureSize(atlas, 0));
    } else {
        texel = corner;
    }
    // Little-endian ARGB words arrive as normalized BGRA bytes. Panel
    // and vector brushes interpolate premultiplied stops, including alpha.
    firstColor = startColor.bgra;
    lastColor = endColor.bgra;
    if (mode > 0.0 || data.z > 0.0) {
        firstColor.rgb *= firstColor.a;
        lastColor.rgb *= lastColor.a;
    }
    float radius = data.z > 0.0 && mode == 0.0 ? params.x : min(params.x, min(extent.x, extent.y) * 0.5);
    effect = vec4(radius, params.y, mode == 6.0 ? spread : data.z, mode);
}
