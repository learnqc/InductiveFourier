//! Formally verified binary construction/deconstruction, bit paths, bit reversal,
//! and leaf-to-root parity choices in Verus.
//!
//! Run from `verus_fourier/` with: `../../verus/verus proofs/binary_verified.rs`

use vstd::prelude::*;

verus! {

/// `2^n` as a mathematical natural number.
pub open spec fn spec_pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        2 * spec_pow2((n - 1) as nat)
    }
}

pub proof fn lemma_pow2_pos(n: nat)
    ensures
        spec_pow2(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_pow2_pos((n - 1) as nat);
    }
}

/// One deconstruction step: `k -> (k / 2, k % 2)`.
pub open spec fn spec_decomp(k: nat) -> (nat, nat) {
    (k / 2, k % 2)
}

/// One construction step: `(q, r) -> 2 * q + r`.
pub open spec fn spec_recomp(q: nat, r: nat) -> nat {
    2 * q + r
}

pub proof fn lemma_recomp_decomp(k: nat)
    ensures
        spec_recomp(spec_decomp(k).0, spec_decomp(k).1) == k,
{
}

pub proof fn lemma_decomp_recomp(q: nat, r: nat)
    requires
        r < 2,
    ensures
        spec_decomp(spec_recomp(q, r)) == (q, r),
{
}

/// Length-`n` LSB-first binary path of `k`.
pub open spec fn spec_bits(n: nat, k: nat) -> Seq<nat>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        seq![k % 2].add(spec_bits((n - 1) as nat, k / 2))
    }
}

/// Rebuild a natural number from an LSB-first bit path.
pub open spec fn spec_of_bits(bs: Seq<nat>) -> nat
    decreases bs.len(),
{
    if bs.len() == 0 {
        0
    } else {
        spec_recomp(spec_of_bits(bs.skip(1)), bs[0])
    }
}

pub proof fn lemma_bits_length(n: nat, k: nat)
    ensures
        spec_bits(n, k).len() == n,
    decreases n,
{
    if n > 0 {
        lemma_bits_length((n - 1) as nat, k / 2);
    }
}

pub proof fn lemma_of_bits_bits(n: nat, k: nat)
    requires
        k < spec_pow2(n),
    ensures
        spec_of_bits(spec_bits(n, k)) == k,
    decreases n,
{
    if n == 0 {
        assert(k == 0);
    } else {
        let bs = spec_bits(n, k);
        assert(bs.len() > 0);
        assert(bs[0] == k % 2);
        assert(bs.skip(1) =~= spec_bits((n - 1) as nat, k / 2));
        lemma_of_bits_bits((n - 1) as nat, k / 2);
    }
}

/// Bit reversal of the low `n` bits of `k`: LSB first in, MSB first out.
pub open spec fn spec_bitrev(n: nat, k: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        (k % 2) * spec_pow2((n - 1) as nat) + spec_bitrev((n - 1) as nat, k / 2)
    }
}

pub proof fn lemma_bitrev_lt(n: nat, k: nat)
    ensures
        spec_bitrev(n, k) < spec_pow2(n),
    decreases n,
{
    if n > 0 {
        let p = spec_pow2((n - 1) as nat);
        lemma_bitrev_lt((n - 1) as nat, k / 2);
        if k % 2 == 0 {
            assert((k % 2) * p == 0);
        } else {
            assert(k % 2 == 1);
            assert((k % 2) * p == p);
        }
    }
}

pub proof fn lemma_bitrev_even(n: nat, q: nat)
    ensures
        spec_bitrev(n + 1, 2 * q) == spec_bitrev(n, q),
{
    assert((2 * q) % 2 == 0);
    assert((2 * q) / 2 == q);
}

pub proof fn lemma_bitrev_odd(n: nat, q: nat)
    ensures
        spec_bitrev(n + 1, 2 * q + 1) == spec_pow2(n) + spec_bitrev(n, q),
{
    assert((2 * q + 1) % 2 == 1);
    assert((2 * q + 1) / 2 == q);
}

pub proof fn lemma_bitrev_injective(n: nat, k: nat, k2: nat)
    requires
        k < spec_pow2(n),
        k2 < spec_pow2(n),
        spec_bitrev(n, k) == spec_bitrev(n, k2),
    ensures
        k == k2,
    decreases n,
{
    if n > 0 {
        lemma_bitrev_lt((n - 1) as nat, k / 2);
        lemma_bitrev_lt((n - 1) as nat, k2 / 2);
        assert(k % 2 == 0 || k % 2 == 1);
        assert(k2 % 2 == 0 || k2 % 2 == 1);
        assert(k % 2 == k2 % 2);
        assert(spec_bitrev((n - 1) as nat, k / 2) == spec_bitrev((n - 1) as nat, k2 / 2));
        lemma_bitrev_injective((n - 1) as nat, k / 2, k2 / 2);
    }
}

/// Which half survives a single DIF decomposition step.
#[derive(PartialEq, Eq, Copy, Clone)]
pub enum HalfChoice {
    Left,
    Right,
}

pub open spec fn spec_choice_of_rem(r: nat) -> HalfChoice {
    if r == 0 { HalfChoice::Left } else { HalfChoice::Right }
}

pub open spec fn spec_rem_of_choice(c: HalfChoice) -> nat {
    match c {
        HalfChoice::Left => 0,
        HalfChoice::Right => 1,
    }
}

pub open spec fn spec_peel_choices(n: nat, k: nat) -> Seq<HalfChoice>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        seq![spec_choice_of_rem(k % 2)].add(spec_peel_choices((n - 1) as nat, k / 2))
    }
}

pub open spec fn spec_rebuild_choices(cs: Seq<HalfChoice>) -> nat
    decreases cs.len(),
{
    if cs.len() == 0 {
        0
    } else {
        spec_rem_of_choice(cs[0]) + 2 * spec_rebuild_choices(cs.skip(1))
    }
}

pub proof fn lemma_rebuild_peel_choices(n: nat, k: nat)
    ensures
        spec_rebuild_choices(spec_peel_choices(n, k)) == k % spec_pow2(n),
    decreases n,
{
    if n == 0 {
        assert(k % 1 == 0);
    } else {
        let m = (n - 1) as nat;
        let cs = spec_peel_choices(n, k);
        assert(cs[0] == spec_choice_of_rem(k % 2));
        assert(cs.skip(1) =~= spec_peel_choices(m, k / 2));
        lemma_rebuild_peel_choices(m, k / 2);
        lemma_pow2_pos(m);
        let d = spec_pow2(m);
        let r = k % 2;
        let q = k / 2;
        let rem = r + 2 * (q % d);
        assert(rem < 2 * d);
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod(q as int, d as int);
        assert(k == 2 * q + r);
        assert(k as int == (2 * d as int) * (q / d) as int + rem as int) by (nonlinear_arith)
            requires
                k == 2 * q + r,
                q as int == (d as int) * (q / d) as int + (q % d) as int,
                rem == r + 2 * (q % d);
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish((q / d) as int, rem as int, (2 * d) as int);
        vstd::arithmetic::div_mod::lemma_small_mod(rem, 2 * d);
        assert(((2 * d as int) * (q / d) as int + rem as int) == ((q / d) as int * (2 * d as int) + rem as int)) by (nonlinear_arith);
        assert(k % (2 * d) == rem);
    }
}

// --- Verified executable Rust functions (overflow-free, exact specs) ---

pub fn exec_pow2(n: u32) -> (res: u64)
    requires
        n < 63,
    ensures
        res as nat == spec_pow2(n as nat),
    decreases n,
{
    if n == 0 {
        1
    } else {
        let half = exec_pow2(n - 1);
        proof {
            lemma_pow2_bound((n - 1) as nat);
        }
        2 * half
    }
}

proof fn lemma_pow2_bound(n: nat)
    requires
        n < 63,
    ensures
        spec_pow2(n) < 0x8000_0000_0000_0000,
    decreases n,
{
    if n > 0 {
        lemma_pow2_bound((n - 1) as nat);
        // Inductive bound: spec_pow2(k) <= 2^62 for k <= 62.
        if n <= 62 {
            lemma_pow2_mono(n, 62);
            assert(spec_pow2(62) == 0x4000_0000_0000_0000) by (compute);
        }
    }
}

proof fn lemma_pow2_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        spec_pow2(a) <= spec_pow2(b),
    decreases b,
{
    if a < b {
        lemma_pow2_mono(a, (b - 1) as nat);
    }
}

pub fn exec_decomp(k: u64) -> (res: (u64, u64))
    ensures
        (res.0 as nat, res.1 as nat) == spec_decomp(k as nat),
        res.1 < 2,
{
    (k / 2, k % 2)
}

pub fn exec_recomp(q: u64, r: u64) -> (res: u64)
    requires
        q < 0x4000_0000_0000_0000,
        r < 2,
    ensures
        res as nat == spec_recomp(q as nat, r as nat),
{
    2 * q + r
}

pub fn exec_bitrev(n: u32, k: u64) -> (res: u64)
    requires
        n < 63,
    ensures
        res as nat == spec_bitrev(n as nat, k as nat),
        (res as nat) < spec_pow2(n as nat),
    decreases n,
{
    if n == 0 {
        0
    } else {
        let sub = exec_bitrev(n - 1, k / 2);
        let p = exec_pow2(n - 1);
        proof {
            lemma_bitrev_lt((n - 1) as nat, (k / 2) as nat);
            lemma_pow2_bound((n - 1) as nat);
        }
        if k % 2 == 1 {
            proof {
                assert(((k as nat) % 2) == 1);
                assert(((k as nat) % 2) * (p as nat) == p as nat) by (nonlinear_arith)
                    requires ((k as nat) % 2) == 1;
            }
            p + sub
        } else {
            proof {
                assert(((k as nat) % 2) == 0);
                assert(((k as nat) % 2) * (p as nat) == 0) by (nonlinear_arith)
                    requires ((k as nat) % 2) == 0;
            }
            sub
        }
    }
}

} // verus!

fn main() {}
