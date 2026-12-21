//! Pure functional binary construction/deconstruction, bit paths, bit reversal,
//! and leaf-to-root parity choices. Zero verification annotations.

/// Compute `2^n`.
pub fn pow2(n: usize) -> usize {
    1usize << n
}

/// One deconstruction step: `k -> (k / 2, k % 2)`.
pub fn decomp(k: usize) -> (usize, usize) {
    (k / 2, k % 2)
}

/// One construction step: `(q, r) -> 2 * q + r`.
pub fn recomp(q: usize, r: usize) -> usize {
    2 * q + r
}

/// Length-`n` LSB-first binary path of `k`.
pub fn bits(n: usize, k: usize) -> Vec<usize> {
    let mut out = Vec::with_capacity(n);
    let mut cur = k;
    for _ in 0..n {
        let (q, r) = decomp(cur);
        out.push(r);
        cur = q;
    }
    out
}

/// Rebuild a natural number from an LSB-first bit path.
pub fn of_bits(bs: &[usize]) -> usize {
    bs.iter().rev().fold(0, |acc, &r| recomp(acc, r))
}

/// Bit reversal of the low `n` bits of `k`: LSB first in, MSB first out.
pub fn bitrev(n: usize, k: usize) -> usize {
    if n == 0 {
        0
    } else {
        (k % 2) * pow2(n - 1) + bitrev(n - 1, k / 2)
    }
}

/// Which half survives a single DIF decomposition step (`r = 0` keeps left, `r = 1` keeps right).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HalfChoice {
    Left,
    Right,
}

pub fn half_choice_of_remainder(r: usize) -> HalfChoice {
    if r == 0 {
        HalfChoice::Left
    } else {
        HalfChoice::Right
    }
}

pub fn remainder_of_half_choice(c: HalfChoice) -> usize {
    match c {
        HalfChoice::Left => 0,
        HalfChoice::Right => 1,
    }
}

/// Recorded LSB-first leaf-to-root parity choices for `k` over `n` stages.
pub fn peel_choices(n: usize, k: usize) -> Vec<HalfChoice> {
    bits(n, k)
        .into_iter()
        .map(half_choice_of_remainder)
        .collect()
}

/// Reconstruct `k % 2^n` from leaf-to-root parity choices.
pub fn rebuild_from_choices(choices: &[HalfChoice]) -> usize {
    choices
        .iter()
        .rev()
        .fold(0, |acc, &c| remainder_of_half_choice(c) + 2 * acc)
}
