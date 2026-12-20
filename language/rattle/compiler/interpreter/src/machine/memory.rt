// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Memory is a set of blocks. A pointer can access only the block that its provenance names. See
//! `Memory.antt`.

ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::choices::Choices;
use crate::language::bytes::{Byte, Range};
use crate::language::value::{BlockId, Pointer};
use crate::machine::lazy_statics::{FIRST_STATIC, LazyStatics, SPACING, start_of};
use crate::outcome::{Fault, require};
use base::ItemId;
use std::collections::{BTreeMap, HashMap};

pub(crate) const PAGE_SIZE: u64 = 4096;

#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) enum BlockKind {
    Stack,
    Pages,
    Static,
    ThreadLocal,
}

/// Some of a block's bytes.
#[derive(Clone, Copy, PartialEq)]
#[total]
pub(crate) struct Location {
    pub(crate) block: BlockId,
    pub(crate) addresses: Range,
}

impl Location {
    pub(crate) fn new(pointer: Pointer, size: u64) -> Result<Location, Fault> {
        Ok(Location {
            block: pointer.block()?,
            addresses: Range {
                start: pointer.address,
                size,
            },
        })
    }

    pub(crate) fn pointer(self) -> Pointer {
        Pointer::into_block(self.block, self.addresses.start)
    }
}

#[derive(Drop)]
pub(crate) struct Block {
    kind: BlockKind,
    addresses: Range,
    /// The bytes up to the last one that was written. The rest take no room.
    written: Vec<Byte>,
    /// The parts of a mapping that have been unmapped.
    holes: Vec<Range>,
    is_exposed: bool,
    is_writable: bool,
    ghost ends: { addresses.start + addresses.size < 2 ^ 64 - 1 },
}

impl Block {
    fn initial_byte(&self) -> Byte {
        match self.kind {
            BlockKind::Stack | BlockKind::Static => Byte::Uninit,
            BlockKind::Pages | BlockKind::ThreadLocal => Byte::new(0),
        }
    }

    fn has_address(&self, address: u64) -> bool {
        self.offsets(Range {
            start: address,
            size: 1,
        })
        .is_ok()
    }

    /// Where in the block these addresses are.
    fn offsets(&self, addresses: Range) -> Result<Range, Fault>
        ensures { IfOk result λ it. (it.size ≡ addresses.size) × (it.start + it.size < 2 ^ 64) }
    {
        require(addresses.is_inside(self.addresses), Fault::OutOfBounds)?;
        require(
            !self.holes.iter().any(|hole| hole.overlaps(addresses)),
            Fault::UseAfterFree,
        )?;
        Ok(Range {
            start: addresses.start - self.addresses.start,
            size: addresses.size,
        })
    }

    fn read(&self, addresses: Range) -> Result<Vec<Byte>, Fault>
        ensures { IfOk result λ it. length it ≡ addresses.size }
    {
        let offsets = self.offsets(addresses)?;
        let initial = self.initial_byte();

        let mut bytes = Vec::with_capacity(offsets.size as usize);
        for offset in offsets.start..offsets.start + offsets.size {
            bytes.push(
                self.written
                    .get(offset as usize)
                    .copied()
                    .unwrap_or(initial),
            );
        }
        Ok(bytes)
    }

    fn write(&mut self, start: u64, new: &[Byte]) -> Result<(), Fault> {
        let offsets = self.offsets(Range {
            start,
            size: new.len() as u64,
        })?;
        require(self.is_writable, Fault::ReadOnly)?;

        let offset = offsets.start as usize;
        let length = self.written.len().max(offset);
        let initial = self.initial_byte();
        self.written.resize(length, initial);

        let overlap = new.len().min(length - offset);
        self.written[offset..offset + overlap].copy_from_slice(&new[..overlap]);
        self.written.extend_from_slice(&new[overlap..]);
        Ok(())
    }

    /// Any run of a mapping's pages can be unmapped, and its last page may be short. Gives whether
    /// that was the whole block.
    fn unmap(&mut self, hole: Range) -> Result<bool, Fault> {
        self.offsets(hole)?;
        let ends_a_page = hole.size.is_multiple_of(PAGE_SIZE) || hole.end() == self.addresses.end();
        let is_pages = self.kind == BlockKind::Pages
            && hole.start.is_multiple_of(PAGE_SIZE)
            && ends_a_page;
        require(is_pages, Fault::InvalidFree)?;

        self.holes.push(hole);
        Ok(hole == self.addresses)
    }
}

#[derive(Drop)]
pub(crate) struct Memory {
    /// The live blocks.
    blocks: HashMap<BlockId, Block>,
    /// Those that aren't empty, by their first address.
    by_address: BTreeMap<u64, BlockId>,
    next_id: BlockId,
    last_freed: u64,
    max_block_bytes: u64,
    has_refused: bool,
    pub(crate) lazy: LazyStatics,
}

fn check_alignment(pointer: Pointer, align: u64) -> Result<(), Fault> {
    require(pointer.address.is_multiple_of(align), Fault::Misaligned)
}

impl Memory {
    pub(crate) fn new(max_block_bytes: u64) -> Self {
        Memory {
            blocks: HashMap::new(),
            by_address: BTreeMap::new(),
            next_id: 0,
            last_freed: 0,
            max_block_bytes,
            has_refused: false,
            lazy: LazyStatics::new(),
        }
    }

    /// Whether a block was ever too large.
    pub(crate) fn has_refused(&self) -> bool {
        self.has_refused
    }

    /// The last block that has any of these addresses.
    fn overlapping(&self, addresses: Range) -> Option<BlockId> {
        let (_, id) = self.by_address.range(..addresses.end()).next_back()?;
        if self.blocks.get(id)?.addresses.overlaps(addresses) {
            Some(*id)
        } else {
            None
        }
    }

    /// A block may go anywhere that is aligned, not null and clear of the live blocks. Chance would
    /// never reuse an address, so this often tries the one that was freed last.
    fn choose_addresses(&self, size: u64, align: u64, choices: &mut Choices) -> Option<Range>
        ensures { IfSome result λ it. it.start + it.size < 2 ^ 64 - 1 }
    {
        for _ in 0..limits::MAX_PLACEMENT_ATTEMPTS {
            let near = if choices.one_in(2) {
                self.last_freed
            } else {
                choices.bits()
            };
            let start = near.checked_next_multiple_of(align).unwrap_or(0);
            let addresses = Range { start, size };
            if start > 0 && addresses.end() < u64::MAX && self.overlapping(addresses).is_none() {
                return Some(addresses);
            }
        }
        None
    }

    /// Whether a block can have this size. A refusal is remembered.
    pub(crate) fn admits(&mut self, size: u64) -> bool {
        let is_too_large = size > self.max_block_bytes;
        self.has_refused |= is_too_large;
        !is_too_large
    }

    fn find(&self, id: BlockId) -> Option<&Block> {
        match self.blocks.get(&id) {
            Some(block) => Some(block),
            None => self.lazy.kept.get(&id),
        }
    }

    /// The lazy static that a pointer is into, if it has no bytes yet.
    pub(crate) fn unread_static(&self, pointer: Pointer) -> Option<(ItemId, BlockId)> {
        let block = pointer.block().ok()?;
        let id = self.lazy.id_of(block)?;
        match self.find(block) {
            Some(_) => None,
            None => Some((id, block)),
        }
    }

    /// Gives a lazy static its bytes, or gives `None` if there is no room.
    pub(crate) fn fill_static(
        &mut self,
        id: BlockId,
        bytes: Vec<Byte>,
        has_cell: bool,
    ) -> Option<()> {
        let addresses = Range {
            start: start_of(id),
            size: bytes.len() as u64,
        };
        if addresses.size > SPACING || addresses.end() == u64::MAX {
            return None;
        }

        // A pointer to a function or a table means nothing in another run, and another run may be
        // barred from reading a cell.
        let has_symbol = bytes.iter().any(|it| it.is_of_symbol());
        let block = Block {
            kind: BlockKind::Static,
            addresses,
            written: bytes,
            holes: Vec::new(),
            is_exposed: false,
            is_writable: false,
        };
        if has_symbol || has_cell {
            self.blocks.insert(id, block);
        } else {
            self.lazy.kept.insert(id, block);
        }
        Some(())
    }

    /// Gives `None` if there is no room.
    pub(crate) fn allocate(
        &mut self,
        kind: BlockKind,
        size: u64,
        align: u64,
        choices: &mut Choices,
    ) -> Option<Location> {
        if !self.admits(size) || self.next_id >= FIRST_STATIC {
            return None;
        }

        let addresses = self.choose_addresses(size, align, choices)?;
        let id = self.next_id;
        self.next_id = id.checked_add(1)?;

        let block = Block {
            kind,
            addresses,
            written: Vec::new(),
            holes: Vec::new(),
            is_exposed: false,
            is_writable: true,
        };
        self.blocks.insert(id, block);
        if size > 0 {
            self.by_address.insert(addresses.start, id);
        }
        Some(Location {
            block: id,
            addresses,
        })
    }

    /// Only a whole block can be freed, and only in the way that it was allocated.
    pub(crate) fn deallocate(
        &mut self,
        kind: BlockKind,
        pointer: Pointer,
        size: u64,
    ) -> Result<(), Fault> {
        let block = self
            .blocks
            .remove(&pointer.block()?)
            .ok_or(Fault::UseAfterFree)?;
        let addresses = Range {
            start: pointer.address,
            size,
        };
        require(
            block.kind == kind && block.addresses == addresses,
            Fault::InvalidFree,
        )?;

        if size > 0 {
            self.by_address.remove(&pointer.address);
        }
        self.last_freed = pointer.address;
        Ok(())
    }

    pub(crate) fn unmap(&mut self, pointer: Pointer, size: u64) -> Result<(), Fault> {
        let block = self
            .blocks
            .get_mut(&pointer.block()?)
            .ok_or(Fault::UseAfterFree)?;
        if block.unmap(Range {
            start: pointer.address,
            size,
        })? {
            self.deallocate(BlockKind::Pages, pointer, size)?;
        }
        Ok(())
    }

    /// An access of no bytes only has to be aligned.
    pub(crate) fn load(&self, pointer: Pointer, size: u64, align: u64) -> Result<Vec<Byte>, Fault>
        ensures { IfOk result λ it. length it ≡ size }
    {
        check_alignment(pointer, align)?;
        if size == 0 {
            return Ok(Vec::new());
        }

        let block = self.find(pointer.block()?).ok_or(Fault::UseAfterFree)?;
        block.read(Range {
            start: pointer.address,
            size,
        })
    }

    pub(crate) fn store(
        &mut self,
        pointer: Pointer,
        align: u64,
        bytes: &[Byte],
    ) -> Result<(), Fault> {
        check_alignment(pointer, align)?;
        if bytes.is_empty() {
            return Ok(());
        }

        let id = pointer.block()?;
        match self.blocks.get_mut(&id) {
            Some(block) => block.write(pointer.address, bytes),
            None if id >= FIRST_STATIC => Err(Fault::ReadOnly),
            None => Err(Fault::UseAfterFree),
        }
    }

    pub(crate) fn make_read_only(&mut self, id: BlockId) {
        if let Some(block) = self.blocks.get_mut(&id) {
            block.is_writable = false;
        }
    }

    pub(crate) fn expose(&mut self, pointer: Pointer) {
        if let Ok(id) = pointer.block()
            && let Some(block) = self.blocks.get_mut(&id)
        {
            block.is_exposed = true;
        }
    }

    /// A cast from an address gets the provenance of the exposed block that it is inside, or none.
    pub(crate) fn find_exposed(&self, address: u64) -> Pointer {
        if let Some(id) = self.overlapping(Range {
            start: address,
            size: 1,
        })
            && let Some(block) = self.blocks.get(&id)
            && block.is_exposed
            && block.has_address(address)
        {
            return Pointer::into_block(id, address);
        }
        Pointer::without_provenance(address)
    }
}
