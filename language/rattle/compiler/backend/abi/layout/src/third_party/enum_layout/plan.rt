// Modified by Anthropic, 2026-12-14

//! The three ways to tell an enum's variants apart. Adapted from rustc's layout of enums.

ghost { from Rattle.layout.specs.Errors use to_maybe };
ghost { from Rattle.layout.specs.Internal.Bounds use CanNumber, CanStart, CanStartAfter };
ghost {
  from Rattle.layout.specs.Internal.Variants use
    IsPrepared, as_case, bytes_by, start_beside, start_by, tag_by, untagged_by
};
ghost { from Rattle.layout.specs.Shape use bytes_of };
ghost { from Rattle.layout.types use third_party-enum_layout-plan-Tagging as Tagging_variants_ };

use crate::fields::round_up;
use crate::layout::Niche;
use crate::shape::Tag;
use crate::tags::{modulus, narrow, tag_number, wrap};
use crate::variant::Variant;

#[derive(Clone, Copy)]
pub(crate) struct Plan {
    pub(crate) size: u64,
    pub(crate) align: u64,
    pub(crate) niche: Niche,
    pub(crate) tagging: Tagging,
}

#[derive(Clone, Copy)]
pub(crate) enum Tagging {
    /// At most this one variant is present.
    Absent(Option<u32>),
    /// The tag comes before the fields.
    InFront(Tag),
    InNiche(NicheTags),
}

/// The tag is in the niche of one variant, the host. Every other goes before or after that niche.
#[derive(Clone, Copy)]
pub(crate) struct NicheTags {
    pub(crate) host: u32,
    /// The range of variants that get tags.
    pub(crate) lowest: u32,
    pub(crate) count: u64,
    pub(crate) tag: Tag,
    /// The lowest one's tag, before it wraps around.
    pub(crate) first: u128,
}

impl Tagging {
    #[inline]
    pub(crate) fn tag(&self) -> Tag
        ensures { bytes_of result ≡ bytes_by self.now }
    {
        match *self {
            Tagging::Absent(_) => Tag::new(0, 0),
            Tagging::InFront(tag) => tag,
            Tagging::InNiche(tags) => tags.tag,
        }
    }

    #[inline]
    pub(crate) fn untagged(&self) -> Option<u32>
        ensures { to_maybe result ≡ untagged_by self.now }
    {
        match *self {
            Tagging::Absent(sole) => sole,
            Tagging::InFront(_) => None,
            Tagging::InNiche(tags) => Some(tags.host),
        }
    }

    /// Where a variant's fields begin.
    #[inline]
    pub(crate) fn start(&self, variant: &Variant) -> u64
        requires { CanStart self.now (as_case variant.now) }
        ensures { result ≡ start_by self.now (as_case variant.now) }
    {
        match *self {
            Tagging::Absent(_) => 0,
            Tagging::InFront(tag) => tag.size(),
            Tagging::InNiche(tags) => start_beside(tags.host, tags.tag, variant),
        }
    }

    #[inline]
    pub(crate) fn tag_of(&self, variant: &Variant) -> Option<u64>
        requires prepared { IsPrepared variant.now }
        requires numbers { CanNumber self.now }
        ensures { to_maybe result ≡ tag_by self.now (as_case variant.now) }
    {
        match *self {
            Tagging::Absent(_) => None,
            Tagging::InFront(tag) => {
                if variant.layout.inhabited {
                    Some(tag_number(variant.discriminant, tag.size()))
                } else {
                    None
                }
            }
            Tagging::InNiche(tags) => tags.tag_of(variant),
        }
    }
}

impl NicheTags {
    #[inline]
    fn tag_of(self, variant: &Variant) -> Option<u64>
        requires { CanNumber (Tagging_variants_.InNiche self) }
        ensures { to_maybe result ≡ tag_by (Tagging_variants_.InNiche self) (as_case variant.now) }
    {
        let index = variant.index;
        if index == self.host || index < self.lowest || (index - self.lowest) as u64 >= self.count {
            return None;
        }
        let number = self.first + (index - self.lowest) as u128;
        Some(narrow(wrap(number, modulus(self.tag.size()))))
    }
}

#[inline]
pub(crate) fn start_beside(host: u32, tag: Tag, variant: &Variant) -> u64
    requires { CanStartAfter (bytes_of tag) (as_case variant.now) }
    ensures { result ≡ start_beside host (bytes_of tag) (as_case variant.now) }
{
    if variant.index == host || variant.layout.size <= tag.offset() {
        return 0;
    }
    round_up(tag.offset() + tag.size(), variant.layout.align).unwrap()
}
