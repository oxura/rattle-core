// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Natural numbers of any size.
use std::cmp::Ordering;

/// S below 2^64; else L, with the lowest digit first and a highest digit that is not 0.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Big { S(u64), L(Vec<u64>) }
use Big::*;
impl Default for Big { fn default() -> Big { S(0) } }

/// 10^19, the highest power of ten in one digit.
const TEN: u64 = 10_000_000_000_000_000_000;

fn trim(mut a: &[u64]) -> &[u64] { while let [r @ .., 0] = a { a = r } a }
/// a += b; the carry out of a is returned. a is at least as long as b.
fn add_to(a: &mut [u64], b: &[u64]) -> bool {
    let (low, high) = a.split_at_mut(b.len());
    let mut c = false;
    for (x, &y) in low.iter_mut().zip(b) { let (s, p) = x.overflowing_add(y); let (s, q) = s.overflowing_add(c as u64); *x = s; c = p | q }
    for x in high { if !c { break } (*x, c) = x.overflowing_add(1) }
    c
}
/// a -= b, for a >= b.
fn sub_from(a: &mut [u64], b: &[u64]) {
    let (low, high) = a.split_at_mut(b.len());
    let mut c = false;
    for (x, &y) in low.iter_mut().zip(b) { let (s, p) = x.overflowing_sub(y); let (s, q) = s.overflowing_sub(c as u64); *x = s; c = p | q }
    for x in high { if !c { break } (*x, c) = x.overflowing_sub(1) }
}
fn sum(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut r = Vec::with_capacity(a.len() + 1);
    r.extend_from_slice(a);
    if add_to(&mut r, b) { r.push(1) }
    r
}
/// a.len() + b.len() digits; by Karatsuba's method where both are long.
fn product(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut r = vec![0; a.len() + b.len()];
    if b.len() < 40 {
        for (i, &y) in b.iter().enumerate() {
            let mut c = 0;
            for (z, &x) in r[i..].iter_mut().zip(a) { let t = x as u128 * y as u128 + *z as u128 + c as u128; *z = t as u64; c = (t >> 64) as u64 }
            r[i + a.len()] = c;
        }
    } else if a.len() >= 2 * b.len() {
        for (i, part) in a.chunks(b.len()).enumerate() { add_to(&mut r[i * b.len()..], &product(part, b)); }
    } else {
        let h = a.len() / 2;
        let ((a0, a1), (b0, b1)) = (a.split_at(h), b.split_at(h));
        let (low, high, mut mid) = (product(a0, b0), product(a1, b1), product(&sum(a0, a1), &sum(b0, b1)));
        sub_from(&mut mid, trim(&low));
        sub_from(&mut mid, trim(&high));
        r[..2 * h].copy_from_slice(&low);
        r[2 * h..].copy_from_slice(&high);
        add_to(&mut r[h..], trim(&mid));
    }
    r
}
/// a /= d; the remainder is returned.
fn short_div(a: &mut [u64], d: u64) -> u64 {
    let mut r = 0;
    for x in a.iter_mut().rev() {
        let t = (r as u128) << 64 | *x as u128;
        *x = (t / d as u128) as u64;
        r = (t as u64).wrapping_sub(x.wrapping_mul(d));
    }
    r
}
/// a * 2^n, with one digit to spare at the top.
fn shifted(a: &[u64], n: usize) -> Vec<u64> {
    let (mut r, s, mut c) = (Vec::with_capacity(n / 64 + a.len() + 1), n % 64, 0);
    r.resize(n / 64, 0);
    for &x in a { r.push(x << s | c); c = x >> 1 >> (63 - s) }
    r.push(c);
    r
}
/// Long division (Knuth's algorithm D), for a >= b and b of two digits or more.
fn long_div(a: &[u64], b: &[u64]) -> (Big, Big) {
    let (n, s) = (b.len(), b[b.len() - 1].leading_zeros());
    let (mut u, v) = (shifted(a, s as usize), shifted(b, s as usize));
    let (v, v1, v2) = (&v[..n], v[n - 1] as u128, v[n - 2] as u128);
    let mut q = vec![0; a.len() - n + 1];
    for j in (0..q.len()).rev() {
        let w = &mut u[j..=j + n];
        let top = (w[n] as u128) << 64 | w[n - 1] as u128;
        let mut g = (top / v1).min(u64::MAX as u128);
        let mut rest = top - g * v1;
        while rest >> 64 == 0 && g * v2 > (rest << 64 | w[n - 2] as u128) { g -= 1; rest += v1 }
        let mut c = 0;
        for (x, &y) in w.iter_mut().zip(v) {
            let t = g * y as u128 + c as u128;
            let (d, under) = x.overflowing_sub(t as u64);
            *x = d;
            c = (t >> 64) as u64 + under as u64;
        }
        // The guess is right or one too high.
        if w[n] < c { g -= 1; add_to(&mut w[..n], v); }
        w[n] = 0;
        q[j] = g as u64;
    }
    (Big::make(q), Big::make(u).shr(s))
}

impl Big {
    fn make(mut v: Vec<u64>) -> Big {
        v.truncate(trim(&v).len());
        if v.len() > 1 { L(v) } else { S(v.first().copied().unwrap_or(0)) }
    }
    #[inline] fn wide(x: u128) -> Big { if x >> 64 == 0 { S(x as u64) } else { L(vec![x as u64, (x >> 64) as u64]) } }
    #[inline] fn digits(&self) -> &[u64] { match self { S(0) => &[], S(x) => std::slice::from_ref(x), L(v) => v } }
    #[inline] pub fn of(n: u32) -> Big { S(n as u64) }
    /// From digits of 32 bits, the lowest first.
    pub fn of_words(ws: &[u32]) -> Big { Big::make(ws.chunks(2).map(|w| w[0] as u64 | (w.get(1).copied().unwrap_or(0) as u64) << 32).collect()) }
    #[inline] pub fn is_zero(&self) -> bool { matches!(self, S(0)) }
    #[inline] pub fn small(&self) -> Option<u32> { self.small64()?.try_into().ok() }
    #[inline] pub fn small64(&self) -> Option<u64> { if let S(x) = self { Some(*x) } else { None } }
    /// Infinity where the number is too large.
    pub fn approx(&self) -> f64 {
        match self.digits() {
            [] => 0.0,
            [x] => *x as f64,
            [low @ .., x, y] => ((*y as u128) << 64 | *x as u128) as f64 * 2f64.powi(64 * low.len().min(17) as i32),
        }
    }
    #[inline]
    pub fn le(&self, o: &Big) -> bool {
        match (self, o) {
            (S(a), S(b)) => a <= b,
            (S(_), L(_)) => true,
            (L(_), S(_)) => false,
            (L(a), L(b)) => a.len().cmp(&b.len()).then_with(|| a.iter().rev().cmp(b.iter().rev())) != Ordering::Greater,
        }
    }
    pub fn add(&self, o: &Big) -> Big {
        if let (S(a), S(b)) = (self, o) { Big::wide(*a as u128 + *b as u128) } else { L(sum(self.digits(), o.digits())) }
    }
    /// 0 if o is the larger.
    pub fn sub(&self, o: &Big) -> Big {
        if let (S(a), S(b)) = (self, o) { return S(a.saturating_sub(*b)) }
        if self.le(o) { return S(0) }
        let mut r = self.digits().to_vec();
        sub_from(&mut r, o.digits());
        Big::make(r)
    }
    pub fn mul(&self, o: &Big) -> Big {
        if let (S(a), S(b)) = (self, o) { Big::wide(*a as u128 * *b as u128) } else { Big::make(product(self.digits(), o.digits())) }
    }
    pub fn pred(&self) -> Option<Big> { (!self.is_zero()).then(|| self.sub(&S(1))) }
    /// By 0: 0 and the dividend.
    pub fn divmod(&self, o: &Big) -> (Big, Big) {
        match (self, o) {
            (_, S(0)) => (S(0), self.clone()),
            (S(a), S(b)) => (S(a / b), S(a % b)),
            (L(a), S(b)) => { let mut q = a.clone(); let r = short_div(&mut q, *b); (Big::make(q), S(r)) }
            _ if !o.le(self) => (S(0), self.clone()),
            _ => long_div(self.digits(), o.digits()),
        }
    }
    pub fn gcd(&self, o: &Big) -> Big {
        let (mut a, mut b) = (self.clone(), o.clone());
        while !b.is_zero() { let r = a.divmod(&b).1; a = std::mem::replace(&mut b, r) }
        a
    }
    pub fn pow(&self, n: u32) -> Big {
        if self.is_zero() { return S((n == 0) as u64) }
        // Factors of two are shifted in at the end.
        let d = self.digits();
        let z = d.iter().take_while(|&&x| x == 0).count();
        let twos = z * 64 + d[z].trailing_zeros() as usize;
        let (odd, mut r) = (self.down(twos), S(1));
        for i in (0..32 - n.leading_zeros()).rev() {
            r = r.mul(&r);
            if n >> i & 1 == 1 { r = r.mul(&odd) }
        }
        r.up(twos * n as usize)
    }
    fn up(&self, n: usize) -> Big {
        match self { S(0) => S(0), S(a) if n < 64 => Big::wide((*a as u128) << n), _ => Big::make(shifted(self.digits(), n)) }
    }
    fn down(&self, n: usize) -> Big {
        if let S(a) = self { return S(if n < 64 { a >> n } else { 0 }) }
        let (d, s) = (self.digits().get(n / 64..).unwrap_or(&[]), n % 64);
        Big::make((0..d.len()).map(|i| d[i] >> s | d.get(i + 1).map_or(0, |x| x << 1 << (63 - s))).collect())
    }
    pub fn shl(&self, n: u32) -> Big { self.up(n as usize) }
    pub fn shr(&self, n: u32) -> Big { self.down(n as usize) }
    /// f on each pair of 32-bit digits, the shorter number filled with zeros. f(0, 0) must be 0.
    pub fn zip(&self, o: &Big, mut f: impl FnMut(u32, u32) -> u32) -> Big {
        let mut g = |x: u64, y: u64| f(x as u32, y as u32) as u64 | (f((x >> 32) as u32, (y >> 32) as u32) as u64) << 32;
        if let (S(a), S(b)) = (self, o) { return S(g(*a, *b)) }
        let (a, b) = (self.digits(), o.digits());
        Big::make((0..a.len().max(b.len())).map(|i| g(a.get(i).copied().unwrap_or(0), b.get(i).copied().unwrap_or(0))).collect())
    }
    pub fn decimal(&self) -> String {
        /// Writes x, which is below 10^(19 * 2^tens.len()); pad fills that width with zeros.
        fn put(x: &Big, tens: &[Big], pad: bool, s: &mut String) {
            let Some((t, tens)) = tens.split_last() else {
                let x = x.small64().unwrap();
                return s.push_str(&if pad { format!("{x:019}") } else { x.to_string() });
            };
            let (q, r) = x.divmod(t);
            let high = pad || !q.is_zero();
            if high { put(&q, tens, pad, s) }
            put(&r, tens, high, s)
        }
        if let S(x) = self { return x.to_string() }
        let (mut tens, mut t, mut s) = (vec![], S(TEN), String::new());
        while t.le(self) { let next = t.mul(&t); tens.push(std::mem::replace(&mut t, next)) }
        put(self, &tens, false, &mut s);
        s
    }
}
impl std::fmt::Display for Big {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str(&self.decimal()) }
}
