// Modified by Anthropic, 2026-12-14

mod object;

pub use object::RefRwLock;

use crate::fmt::{self, Absent, Debug, Formatter};
use crate::sync::{self, RwLockReadGuard, RwLockWriteGuard};
use super::{LockResult, TryLockError, TryLockResult};

#[derive(Drop)]
#[tail_ref_form(RefRwLock)]
pub struct RwLock<T>(sync::RwLock<T>);

impl<T> RwLock<T> {
    pub const fn new(value: T) -> RwLock<T> {
        RwLock(sync::RwLock::new(value))
    }

    #[partial]
    pub fn into_inner(self) -> LockResult<T> {
        Ok(self.0.into_inner())
    }

    pub fn is_poisoned(&self) -> bool {
        false
    }

    pub fn clear_poison(&self) {}
}

impl<T: Drop> RwLock<T> {
    #[partial]
    pub fn read(&self) -> LockResult<RwLockReadGuard<'_, T>> {
        Ok(self.0.read())
    }

    #[partial]
    pub fn try_read(&self) -> TryLockResult<RwLockReadGuard<'_, T>> {
        self.0.try_read().map_err(|_| TryLockError::WouldBlock)
    }

    #[partial]
    pub fn write(&self) -> LockResult<RwLockWriteGuard<'_, T>> {
        Ok(self.0.write())
    }

    #[partial]
    pub fn try_write(&self) -> TryLockResult<RwLockWriteGuard<'_, T>> {
        self.0.try_write().map_err(|_| TryLockError::WouldBlock)
    }

    #[partial]
    pub fn get_mut(&mut self) -> LockResult<&mut T> {
        Ok(self.0.get_mut())
    }
}

impl<T: Default> Default for RwLock<T> {
    fn default() -> RwLock<T> {
        RwLock::new(T::default())
    }
}

impl<T> From<T> for RwLock<T> {
    fn from(value: T) -> RwLock<T> {
        RwLock::new(value)
    }
}

impl<T: Debug + Drop> Debug for RwLock<T> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let mut fields = f.debug_struct("RwLock");
        match self.0.try_read() {
            Ok(value) => fields.field("data", &value),
            Err(_) => fields.field("data", &Absent("<locked>")),
        };
        fields.field("poisoned", &false).finish_non_exhaustive()
    }
}
