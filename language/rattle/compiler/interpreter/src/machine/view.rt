// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The accesses that a thread has seen. See `View` in `History.antt`.

/// A thread's position. `main` runs in thread 0.
pub(crate) type ThreadId = usize;

/// An access is named by its thread and its number among that thread's, counting from 1.
#[derive(Clone, Copy, Default)]
#[total]
pub(crate) struct AccessId {
    thread: ThreadId,
    count: u64,
}

/// A set of accesses. A view that has an access has the earlier ones of the same thread, so it is
/// kept as a vector clock.
#[derive(Clone, Default, Drop)]
pub(crate) struct View {
    counts: Vec<u64>,
}

impl View {
    fn count(&self, thread: ThreadId) -> u64 {
        self.counts.get(thread).copied().unwrap_or(0)
    }

    pub(crate) fn contains(&self, access: AccessId) -> bool {
        access.count <= self.count(access.thread)
    }

    fn insert(&mut self, access: AccessId) {
        if access.thread >= self.counts.len() {
            self.counts.resize(access.thread, 0);
            self.counts.push(access.count);
        } else if self.counts[access.thread] < access.count {
            self.counts[access.thread] = access.count;
        }
    }

    /// Adds the next access of the thread whose view this is.
    pub(crate) fn advance(&mut self, thread: ThreadId) -> AccessId {
        let access = AccessId {
            thread,
            count: self.count(thread).saturating_add(1),
        };
        self.insert(access);
        access
    }

    pub(crate) fn join(&mut self, other: &View) {
        for (thread, count) in other.counts.iter().enumerate() {
            self.insert(AccessId {
                thread,
                count: *count,
            });
        }
    }
}
