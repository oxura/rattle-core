// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Locks and channels as the dialect has them. A lock gives a `Result`, but none is ever poisoned, since a panic aborts.

mod condvar;
mod errors;
pub mod mpsc;
mod mutex;
mod rw_lock;

pub use condvar::{Condvar, WaitTimeoutResult};
pub use crate::sync::*;
pub use errors::{LockResult, PoisonError, TryLockError, TryLockResult};
pub use mutex::{Mutex, MutexGuard, MutexGuardDyn, RefMutex};
pub use rw_lock::{RefRwLock, RwLock};
