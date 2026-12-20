// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Acquire and release: which accesses each thread has seen, and which writes it may still read.
//! See `History.antt`.
//!
//! The semantics remembers every access. This forgets the ones that can't change whether a later
//! access races, so it finds exactly the same races.

ghost { from RattleLemmas.Options use IfSome };

use crate::language::bytes::{Byte, Range};
use crate::language::value::BlockId;
use crate::machine::memory::Location;
use crate::machine::view::{AccessId, ThreadId, View};
use crate::outcome::{Fault, require};
use std::collections::HashMap;
use std::mem;

/// History is kept by lines of this many bytes, so that an access is compared only with those near
/// it. An atomic is aligned to its size, so it lies in one line.
const LINE_SIZE: u64 = 256;

type LineId = (BlockId, u64);

impl Location {
    fn first_line(self) -> u64 {
        self.addresses.start / LINE_SIZE
    }

    fn end_line(self) -> u64 {
        self.addresses.end().div_ceil(LINE_SIZE)
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Access {
    pub(crate) location: Location,
    pub(crate) writes: bool,
    pub(crate) is_atomic: bool,
}

impl Access {
    fn is_same_atomic(self, other: Access) -> bool {
        self.is_atomic && other.is_atomic && self.location == other.location
    }

    /// Overlapping accesses to a block conflict if one writes, unless both are atomics on the same
    /// bytes.
    fn conflicts(self, other: Access) -> bool {
        self.location.addresses.overlaps(other.location.addresses)
            && (self.writes || other.writes)
            && !self.is_same_atomic(other)
    }

    /// Whether whatever conflicts with `other` also conflicts with this.
    fn covers(self, other: Access) -> bool {
        other.location.addresses.is_inside(self.location.addresses)
            && (self.writes || !other.writes)
            && (!self.is_atomic || self.is_same_atomic(other))
    }
}

/// An atomic write.
#[derive(Drop)]
pub(crate) struct Message {
    pub(crate) access: AccessId,
    pub(crate) bytes: Vec<Byte>,
    /// What a reader acquires.
    pub(crate) view: View,
    /// Whether it read the message before it, so that nothing can come between.
    pub(crate) is_update: bool,
}

#[derive(Drop)]
struct Atomic {
    addresses: Range,
    /// The latest comes first.
    messages: Vec<Message>,
    ghost has_message: { 0 < length messages },
}

#[derive(Default, Drop)]
struct Line {
    accesses: Vec<(AccessId, Access)>,
    atomics: Vec<Atomic>,
}

impl Line {
    fn record(&mut self, id: AccessId, new: Access, view: &View) -> Result<(), Fault> {
        for &(old_id, old) in self.accesses.iter() {
            require(
                !old.conflicts(new) || view.contains(old_id),
                Fault::DataRace,
            )?;
        }

        // A thread that hasn't seen one of these hasn't seen the new one either.
        self.accesses
            .retain(|old| !(view.contains(old.0) && new.covers(old.1)));
        self.accesses.push((id, new));

        if new.writes {
            self.atomics.retain(|atomic| !atomic.addresses.overlaps(new.location.addresses));
        }
        Ok(())
    }

    fn take_messages(&mut self, addresses: Range) -> Option<Vec<Message>>
        ensures { IfSome result (λ messages. 0 < length messages) }
    {
        let index = self
            .atomics
            .iter()
            .position(|atomic| atomic.addresses == addresses)?;
        let Atomic {
            addresses: _,
            messages,
        } = self.atomics.swap_remove(index);
        Some(messages)
    }
}

#[derive(Drop)]
pub(crate) struct History {
    /// What the running thread has seen.
    view: View,
    /// Every thread sees all that happened before the first spawn, so none of that is recorded.
    has_spawned: bool,
    lines: HashMap<LineId, Line>,
    /// The global view: what any thread had seen at a fence or a `SeqCst` write.
    fenced: View,
    /// What any thread had seen when it woke the futex at an address.
    woken: HashMap<u64, View>,
}

impl History {
    pub(crate) fn new() -> Self {
        History {
            view: View::default(),
            has_spawned: false,
            lines: HashMap::new(),
            fenced: View::default(),
            woken: HashMap::new(),
        }
    }

    /// A thread lends its view at the start of its turn, and takes it back at the end.
    pub(crate) fn swap_view(&mut self, view: &mut View) {
        mem::swap(&mut self.view, view);
    }

    pub(crate) fn view(&self) -> View {
        self.view.clone()
    }

    pub(crate) fn fenced(&self) -> View {
        self.fenced.clone()
    }

    pub(crate) fn woken(&self, address: u64) -> View {
        match self.woken.get(&address) {
            Some(view) => view.clone(),
            None => View::default(),
        }
    }

    /// The new thread has seen all that its parent has.
    pub(crate) fn add_thread(&mut self) -> View {
        self.has_spawned = true;
        self.view()
    }

    pub(crate) fn learn(&mut self, view: &View) {
        self.view.join(view);
    }

    /// Adds what the running thread has seen to the global view.
    pub(crate) fn publish(&mut self) {
        self.fenced.join(&self.view);
    }

    pub(crate) fn after_fence(&mut self) {
        self.publish();
        self.view.join(&self.fenced);
    }

    pub(crate) fn after_wake(&mut self, address: u64) {
        let mut view = self.view();
        view.join(&self.woken(address));
        self.woken.insert(address, view);
    }

    /// An access races unless its thread has seen every earlier one that it conflicts with. A write
    /// replaces the messages that it overlaps.
    pub(crate) fn record_access(&mut self, me: ThreadId, new: Access) -> Result<AccessId, Fault> {
        let id = self.view.advance(me);
        if !self.has_spawned {
            return Ok(id);
        }

        for line in new.location.first_line()..new.location.end_line() {
            self.lines
                .entry((new.location.block, line))
                .or_default()
                .record(id, new, &self.view)?;
        }
        Ok(id)
    }

    /// A new block's history starts with a write to all of it.
    pub(crate) fn add_block(&mut self, me: ThreadId, location: Location) {
        let id = self.view.advance(me);
        if !self.has_spawned {
            return;
        }

        let write = Access {
            location,
            writes: true,
            is_atomic: false,
        };
        for number in location.first_line()..location.end_line() {
            let line = Line {
                accesses: vec![(id, write)],
                atomics: Vec::new(),
            };
            self.lines.insert((location.block, number), line);
        }
    }

    /// Any access to freed memory faults, so its history can go.
    pub(crate) fn forget(&mut self, freed: Location) {
        if self.has_spawned {
            for line in freed.first_line()..freed.end_line() {
                self.lines.remove(&(freed.block, line));
            }
        }
    }

    /// Removes a location's messages, latest first. If it has none, one holds what is there now.
    pub(crate) fn take_messages(&mut self, location: Location, current: &[Byte]) -> Vec<Message>
        ensures { 0 < length result }
    {
        let line = (location.block, location.first_line());
        if let Some(line) = self.lines.get_mut(&line)
            && let Some(messages) = line.take_messages(location.addresses)
        {
            return messages;
        }

        // Nothing passes over the oldest message, so its access doesn't matter.
        vec![Message {
            access: AccessId::default(),
            bytes: current.to_vec(),
            view: View::default(),
            is_update: false
        }]
    }

    /// Puts back what `take_messages` took.
    pub(crate) fn restore_messages(&mut self, location: Location, mut messages: Vec<Message>)
        requires { 0 < length messages }
    {
        if self.has_spawned {
            messages.truncate(limits::MAX_ATOMIC_MESSAGES);
            let atomic = Atomic {
                addresses: location.addresses,
                messages,
            };
            self.lines
                .entry((location.block, location.first_line()))
                .or_default()
                .atomics
                .push(atomic);
        }
    }
}
