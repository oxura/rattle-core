# SPDX-License-Identifier: Apache-2.0
"""Reuse a single LLD layout for direct ARM64 debug models, never release code."""
import hashlib
import os
import struct
import sys


# Only the SDK's own little-endian ELF64 emitter and the pinned NDK produce
# these files. Section numbers and file offsets are not stable across links.
def sections(data):
    table, = struct.unpack_from('<Q', data, 40)
    count, strings = struct.unpack_from('<HH', data, 60)
    names, = struct.unpack_from('<Q', data, table + 64 * strings + 24)
    for i in range(1, count):
        start = table + 64 * i
        index, kind = struct.unpack_from('<II', data, start)
        offset, size = struct.unpack_from('<QQ', data, start + 24)
        name = data[names + index:data.index(0, names + index)]
        yield bytes(name), (kind, offset, size)


# Debug links request a zero-filled NT_GNU_BUILD_ID. Hash the finished
# image in both paths, so a clean link and an incremental link agree exactly.
def publish(path, image, note):
    image[note:note + 20] = hashlib.sha256(image).digest()[:20]
    path.write_bytes(image)
    image[note:note + 20] = bytes(20)


class Layout:
    """Only raw constants and instructions not owned by LLD may change."""
    def __init__(self, model, image, output, note):
        self.image = image
        self.note = note
        self.model = model
        self.ready = False
        self.ranges = []
        self.constants = None
        inputs = dict(sections(model))
        # .rtcode and .rtconst are ordinary non-mergeable PROGBITS, unique
        # to the model. LLD relaxation and ICF are off on this path.
        protected = []
        for name, (kind, offset, size) in inputs.items():
            if kind not in (4, 9):
                continue
            if name in (b'.rela.data', b'.rela.data.rel.ro'):
                continue
            if name != b'.rela.rtcode' or kind != 4:
                return
            for at in range(offset, offset + size, 24):
                word, relocation = struct.unpack_from('<QI', model, at)
                # ADRP, ADD, B and BL fixups each own one whole instruction.
                if relocation not in (275, 277, 282, 283):
                    return
                protected.append(word)
        for name in (b'.rtcode', b'.rtconst'):
            if name not in inputs:
                continue
            _, src, length = inputs[name]
            if not length:
                continue
            if name not in output or output[name][2] != length:
                return
            dst = output[name][1]
            if name == b'.rtconst':
                self.constants = src, dst, length
            start = 0
            if name == b'.rtcode':
                for word in sorted(protected):
                    if word < start or word + 4 > length:
                        return
                    if start < word:
                        self.ranges.append((src + start, dst + start, word - start))
                    start = word + 4
            if start < length:
                self.ranges.append((src + start, dst + start, length - start))
        # Unexpected linker transformations (including inserted thunks) are
        # never copied back from an unlinked object.
        self.ready = bool(self.ranges) and all(model[a:a+n] == image[b:b+n] for a, b, n in self.ranges)

    def update(self, model, path):
        if len(model) != len(self.model):
            return False
        # A literal-only edit leaves even the relocated words intact. Test
        # the two surrounding spans before walking every relocation site.
        if self.constants:
            src, dst, length = self.constants
            end = src + length
            if model[:src] == self.model[:src] and model[end:] == self.model[end:]:
                self.image[dst:dst+length] = model[src:end]
                publish(path, self.image, self.note)
                return True
        # Compare *all* remaining bytes: symbols, section sizes, relocation
        # addends, relocated words, mutable data and RELRO must match.
        pos = 0
        for src, _, length in self.ranges:
            if model[pos:src] != self.model[pos:src]:
                return False
            pos = src + length
        if model[pos:] != self.model[pos:]:
            return False
        for src, dst, length in self.ranges:
            self.image[dst:dst+length] = model[src:src+length]
        self.model = model
        publish(path, self.image, self.note)
        return True


def link(session, obj, path, command):
    model = obj.read_bytes() if session else None
    previous = session.layout if session else None
    if previous and previous.update(model, path):
        if os.getenv('RATTLE_BUILD_STATS'):
            print('reused LLD layout', file=sys.stderr)
        return
    command()
    image = bytearray(path.read_bytes())
    output = dict(sections(image))
    _, offset, length = output[b'.note.gnu.build-id']
    if length != 36 or image[offset+12:offset+36] != b'GNU\0' + bytes(20):
        raise ValueError('unexpected NDK build ID format')
    note = offset + 16
    publish(path, image, note)
    if session:
        layout = Layout(model, image, output, note)
        session.layout = layout if layout.ready else None
