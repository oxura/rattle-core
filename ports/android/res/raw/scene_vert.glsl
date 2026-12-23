#version 300 es
// SPDX-License-Identifier: Apache-2.0
precision highp float;
layout(location = 0) in vec4 rect;
#ifdef VULKAN
layout(location = 1) in uvec4 uv;
layout(push_constant) uniform Scene { vec2 viewport; float shift; float dy; float firstDy; };
#define INSTANCE_ID gl_InstanceIndex
#define VERTEX_ID gl_VertexIndex
#else
layout(location = 1) in vec4 uv;
uniform vec2 viewport;
uniform float shift;
uniform vec2 scroll;
#define firstDy scroll.x
#define dy scroll.y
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
flat out vec4 lowerLeft;
flat out vec4 lowerRight;
flat out float continuous;

vec4 stopColor(vec2 pair) {
    vec4 c = vec4(mod(pair.y, 256.0), floor(pair.x / 256.0), mod(pair.x, 256.0), floor(pair.y / 256.0)) / 255.0;
    return vec4(c.rgb * c.a, c.a);
}
void main() {
    vec2 corner = vec2(VERTEX_ID & 1, VERTEX_ID >> 1);
    // Masks use real atlas dimensions. Zero dimensions leave the first
    // short free for a panel brush; 65535 marks a signed shadow payload.
    vec4 data = vec4(uv);
    float mode = data.w >= 65533.0 ? 65541.0 - data.w : data.z == 0.0 ? data.x : 0.0;
    continuous = params.x < 0.0 ? 1.0 : 0.0;
    float spread = data.z - 32768.0;
    vec2 offset = mode == 6.0 ? data.xy - 32768.0 : vec2(0.0);
    float falloff = max(0.65, params.y * 2.5);
    // At negative spread the entire soft edge can lie inside the old
    // bounds. Shrink the shadow quad too, keeping the full AA footprint.
    float pad = mode == 6.0 ? falloff + spread
              : mode == 0.0 ? max(params.y, 0.0) * 3.0 : 0.0;
    // Negative spread can erase a small or shrinking caster entirely.
    if (mode == 6.0 && -2.0 * spread >= min(rect.z, rect.w)) corner = vec2(0.0);
    local = corner * (rect.zw + 2.0 * pad) - pad + offset;
    // Only whole pages have a stationary first instance.
    vec2 point = rect.xy + local + vec2(shift, INSTANCE_ID == 0 ? firstDy : dy);
    gl_Position = vec4(point / viewport * vec2(2.0, -2.0) + vec2(-1.0, 1.0), 0.0, 1.0);
#ifdef VULKAN
    gl_Position.y = -gl_Position.y;
#endif
    vec2 halfSize = 0.5 * rect.zw;
    float radius = data.z > 0.0 && mode == 0.0 ? params.x : min(abs(params.x), min(halfSize.x, halfSize.y));
    // Center once per vertex. The fragment shader needs only abs(p) and
    // the straight section of each side to evaluate the rounded distance.
    local -= halfSize;
    extent = halfSize - radius;
    effect = vec4(radius, params.y, data.z, mode);
    if (mode == 5.0) {
        float factor = params.y < 4.0 ? 1.0 : params.y < 24.0 ? 2.0 : params.y < 48.0 ? 4.0 : 8.0;
        vec2 grid = ceil(viewport / factor);
        vec2 sampleAt = point / viewport;
        sampleAt.y = 1.0 - sampleAt.y;
        vec2 size = vec2(textureSize(atlas, 0));
        texel = (sampleAt * grid - data.yw) / size;
        // A wide capture reuses a corner for the filtered result.
        // Clamp at its last texel, never the unfiltered neighbor.
        float span = min(2.0 / factor, 1.0);
        effect.yz = span - 0.5 / size;
#ifdef VULKAN
        texel.y = span - texel.y;
#endif
    } else if (mode == 8.0) {
        lowerLeft = stopColor(data.xy);
        lowerRight = stopColor(vec2(data.z, params.y));
        texel = corner;
    } else if (mode == 6.0 || mode == 7.0) {
        texel = data.xy - 32768.0;
        effect.yz = vec2(0.5 / falloff, spread);
    } else if (params.y < 0.0) {
        // Center crop is affine; compute it at four vertices, not per pixel.
        vec2 ratio = rect.zw / vec2(textureSize(photo, 0));
        texel = (corner - 0.5) * ratio / max(ratio.x, ratio.y) + 0.5;
    } else if (data.z > 0.0) {
        texel = (data.xy + data.zw * corner) / vec2(textureSize(atlas, 0));
        local = corner; // normalized vector brush coordinates
    } else if (mode == 0.0) {
        texel = vec2(dot(corner, vec2(0.7, 0.3)), 0.0);
        if (params.y > 0.0) effect.y = 1.0 / params.y;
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
}
