//! Formally verified algebraic Fourier basis, DIF butterfly stage, recursive DIF FFT,
//! inverse FFT round-trip, and unitary/quantum ℓ² norm preservation in Verus.
//!
//! Run from `verus_fourier/` with: `../../verus/verus proofs/fourier_verified.rs`

use vstd::prelude::*;

verus! {

// --- Binary helpers (self-contained for standalone Verus verification) ---

pub open spec fn spec_pow2(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 2 * spec_pow2((n - 1) as nat) }
}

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

// --- Exact Complex numbers over Verus mathematical `real` ---

pub struct SpecComplex {
    pub re: real,
    pub im: real,
}

pub open spec fn c0() -> SpecComplex { SpecComplex { re: 0.0real, im: 0.0real } }
pub open spec fn c1() -> SpecComplex { SpecComplex { re: 1.0real, im: 0.0real } }
pub open spec fn c_of_real(r: real) -> SpecComplex { SpecComplex { re: r, im: 0.0real } }
pub open spec fn c_neg(z: SpecComplex) -> SpecComplex { SpecComplex { re: -z.re, im: -z.im } }
pub open spec fn c_conj(z: SpecComplex) -> SpecComplex { SpecComplex { re: z.re, im: -z.im } }

pub open spec fn c_add(a: SpecComplex, b: SpecComplex) -> SpecComplex {
    SpecComplex { re: a.re + b.re, im: a.im + b.im }
}

pub open spec fn c_sub(a: SpecComplex, b: SpecComplex) -> SpecComplex {
    SpecComplex { re: a.re - b.re, im: a.im - b.im }
}

pub open spec fn c_mul(a: SpecComplex, b: SpecComplex) -> SpecComplex {
    SpecComplex {
        re: a.re * b.re - a.im * b.im,
        im: a.re * b.im + a.im * b.re,
    }
}

pub open spec fn c_scale(c: real, z: SpecComplex) -> SpecComplex {
    SpecComplex { re: c * z.re, im: c * z.im }
}

pub open spec fn c_norm_sq(z: SpecComplex) -> real {
    z.re * z.re + z.im * z.im
}

pub open spec fn c_pow(z: SpecComplex, m: nat) -> SpecComplex
    decreases m,
{
    if m == 0 { c1() } else { c_mul(c_pow(z, (m - 1) as nat), z) }
}

/// Small complex algebra helpers (keeps Z3 nonlinear_arith sub-millisecond).
proof fn lemma_real_mul_assoc(x: real, y: real, z: real)
    ensures
        (x * y) * z == x * (y * z),
{
    assert((x * y) * z == x * (y * z)) by (nonlinear_arith);
}

proof fn lemma_real_distrib(x: real, y: real, z: real)
    ensures
        (x + y) * z == x * z + y * z,
        (x - y) * z == x * z - y * z,
        x * (y + z) == x * y + x * z,
        x * (y - z) == x * y - x * z,
{
    assert((x + y) * z == x * z + y * z) by (nonlinear_arith);
    assert((x - y) * z == x * z - y * z) by (nonlinear_arith);
    assert(x * (y + z) == x * y + x * z) by (nonlinear_arith);
    assert(x * (y - z) == x * y - x * z) by (nonlinear_arith);
}

proof fn lemma_c_mul_assoc(a: SpecComplex, b: SpecComplex, c: SpecComplex)
    ensures
        c_mul(c_mul(a, b), c) == c_mul(a, c_mul(b, c)),
{
    lemma_real_distrib(a.re * b.re, a.im * b.im, c.re);
    lemma_real_distrib(a.re * b.im, a.im * b.re, c.im);
    lemma_real_distrib(a.re * b.re, a.im * b.im, c.im);
    lemma_real_distrib(a.re * b.im, a.im * b.re, c.re);
    lemma_real_distrib(a.re, b.re * c.re, b.im * c.im);
    lemma_real_distrib(a.im, b.re * c.im, b.im * c.re);
    lemma_real_distrib(a.re, b.re * c.im, b.im * c.re);
    lemma_real_distrib(a.im, b.re * c.re, b.im * c.im);
    lemma_real_mul_assoc(a.re, b.re, c.re);
    lemma_real_mul_assoc(a.im, b.im, c.re);
    lemma_real_mul_assoc(a.re, b.im, c.im);
    lemma_real_mul_assoc(a.im, b.re, c.im);
    lemma_real_mul_assoc(a.re, b.re, c.im);
    lemma_real_mul_assoc(a.im, b.im, c.im);
    lemma_real_mul_assoc(a.re, b.im, c.re);
    lemma_real_mul_assoc(a.im, b.re, c.re);
}

proof fn lemma_c_mul_one(z: SpecComplex)
    ensures
        c_mul(c1(), z) == z,
        c_mul(z, c1()) == z,
{
}

proof fn lemma_c_scale_mul(c: real, a: SpecComplex, b: SpecComplex)
    ensures
        c_mul(a, c_scale(c, b)) == c_scale(c, c_mul(a, b)),
{
    assert(a.re * (c * b.re) - a.im * (c * b.im) == c * (a.re * b.re - a.im * b.im)) by (nonlinear_arith);
    assert(a.re * (c * b.im) + a.im * (c * b.re) == c * (a.re * b.im + a.im * b.re)) by (nonlinear_arith);
}

proof fn lemma_c_mul_sub_neg(t: SpecComplex, z: SpecComplex)
    ensures
        c_mul(t, c_sub(z, c_neg(z))) == c_scale(2.0real, c_mul(t, z)),
{
    assert(t.re * (z.re - (-z.re)) - t.im * (z.im - (-z.im)) == 2.0real * (t.re * z.re - t.im * z.im)) by (nonlinear_arith);
    assert(t.re * (z.im - (-z.im)) + t.im * (z.re - (-z.re)) == 2.0real * (t.re * z.im + t.im * z.re)) by (nonlinear_arith);
}

proof fn lemma_c_scale_scale(a: real, b: real, z: SpecComplex)
    ensures
        c_scale(a, c_scale(b, z)) == c_scale(a * b, z),
{
    assert(a * (b * z.re) == (a * b) * z.re) by (nonlinear_arith);
    assert(a * (b * z.im) == (a * b) * z.im) by (nonlinear_arith);
}

proof fn lemma_c_cancel_add_sub(c: real, c_inv: real, a: SpecComplex, b: SpecComplex)
    requires
        2.0real * c * c_inv == 1.0real,
    ensures
        c_scale(c_inv, c_add(c_scale(c, c_add(a, b)), c_scale(c, c_sub(a, b)))) == a,
        c_scale(c_inv, c_sub(c_scale(c, c_add(a, b)), c_scale(c, c_sub(a, b)))) == b,
{
    assert(c_inv * (c * (a.re + b.re) + c * (a.re - b.re)) == (2.0real * c * c_inv) * a.re) by (nonlinear_arith);
    assert(c_inv * (c * (a.im + b.im) + c * (a.im - b.im)) == (2.0real * c * c_inv) * a.im) by (nonlinear_arith);
    assert(c_inv * (c * (a.re + b.re) - c * (a.re - b.re)) == (2.0real * c * c_inv) * b.re) by (nonlinear_arith);
    assert(c_inv * (c * (a.im + b.im) - c * (a.im - b.im)) == (2.0real * c * c_inv) * b.im) by (nonlinear_arith);
}

/// Multiplicativity of `norm_sq` (factored into small polynomial steps for instant Z3 verification).
pub proof fn lemma_norm_sq_mul(a: SpecComplex, b: SpecComplex)
    ensures
        c_norm_sq(c_mul(a, b)) == c_norm_sq(a) * c_norm_sq(b),
{
    let p1 = a.re * b.re;
    let p2 = a.im * b.im;
    let p3 = a.re * b.im;
    let p4 = a.im * b.re;
    assert((p1 - p2) * (p1 - p2) == p1 * p1 - 2.0real * (p1 * p2) + p2 * p2) by (nonlinear_arith);
    assert((p3 + p4) * (p3 + p4) == p3 * p3 + 2.0real * (p3 * p4) + p4 * p4) by (nonlinear_arith);
    assert(p1 * p2 == p3 * p4) by (nonlinear_arith)
        requires p1 == a.re * b.re, p2 == a.im * b.im, p3 == a.re * b.im, p4 == a.im * b.re;
    assert(p1 * p1 == (a.re * a.re) * (b.re * b.re)) by (nonlinear_arith) requires p1 == a.re * b.re;
    assert(p3 * p3 == (a.re * a.re) * (b.im * b.im)) by (nonlinear_arith) requires p3 == a.re * b.im;
    assert(p2 * p2 == (a.im * a.im) * (b.im * b.im)) by (nonlinear_arith) requires p2 == a.im * b.im;
    assert(p4 * p4 == (a.im * a.im) * (b.re * b.re)) by (nonlinear_arith) requires p4 == a.im * b.re;
    let ar2 = a.re * a.re;
    let ai2 = a.im * a.im;
    let br2 = b.re * b.re;
    let bi2 = b.im * b.im;
    assert(ar2 * br2 + ar2 * bi2 + ai2 * bi2 + ai2 * br2 == (ar2 + ai2) * (br2 + bi2)) by (nonlinear_arith);
}

proof fn lemma_norm_sq_scale(c: real, z: SpecComplex)
    ensures
        c_norm_sq(c_scale(c, z)) == (c * c) * c_norm_sq(z),
{
    assert((c * z.re) * (c * z.re) == (c * c) * (z.re * z.re)) by (nonlinear_arith);
    assert((c * z.im) * (c * z.im) == (c * c) * (z.im * z.im)) by (nonlinear_arith);
    assert((c * c) * (z.re * z.re) + (c * c) * (z.im * z.im) == (c * c) * (z.re * z.re + z.im * z.im)) by (nonlinear_arith);
}

proof fn lemma_real_parallelogram(x: real, y: real)
    ensures
        (x + y) * (x + y) + (x - y) * (x - y) == 2.0real * (x * x + y * y),
{
    assert((x + y) * (x + y) + (x - y) * (x - y) == 2.0real * (x * x + y * y)) by (nonlinear_arith);
}

/// Two-point butterfly norm identity (parallelogram law with unimodular twiddle `t`).
/// For any scalar `c` with `2 * c * c == 1` (i.e. `c = 1/√2`) and `c_norm_sq(t) == 1`:
/// `|c * (a + b)|² + |c * (t * (a - b))|² == |a|² + |b|²`.
pub proof fn lemma_butterfly_norm(a: SpecComplex, b: SpecComplex, t: SpecComplex, c: real)
    requires
        2.0real * c * c == 1.0real,
        c_norm_sq(t) == 1.0real,
    ensures
        c_norm_sq(c_scale(c, c_add(a, b))) + c_norm_sq(c_scale(c, c_mul(t, c_sub(a, b))))
            == c_norm_sq(a) + c_norm_sq(b),
{
    let sum = c_add(a, b);
    let diff = c_sub(a, b);
    let tdiff = c_mul(t, diff);
    lemma_norm_sq_scale(c, sum);
    lemma_norm_sq_scale(c, tdiff);
    lemma_norm_sq_mul(t, diff);
    lemma_real_parallelogram(a.re, b.re);
    lemma_real_parallelogram(a.im, b.im);
    let ns_a = c_norm_sq(a);
    let ns_b = c_norm_sq(b);
    let ns_sum = c_norm_sq(sum);
    let ns_diff = c_norm_sq(diff);
    let ns_tdiff = c_norm_sq(tdiff);
    assert(ns_tdiff == ns_diff) by (nonlinear_arith)
        requires ns_tdiff == c_norm_sq(t) * ns_diff, c_norm_sq(t) == 1.0real;
    assert(ns_sum + ns_diff == 2.0real * (ns_a + ns_b));
    let c2 = c * c;
    assert(2.0real * c2 == 1.0real) by (nonlinear_arith) requires 2.0real * c * c == 1.0real, c2 == c * c;
    assert(c2 * ns_sum + c2 * ns_tdiff == c2 * (ns_sum + ns_diff)) by (nonlinear_arith)
        requires ns_tdiff == ns_diff;
    assert(c2 * (2.0real * (ns_a + ns_b)) == (2.0real * c2) * (ns_a + ns_b)) by (nonlinear_arith);
}

// --- Axiomatized unit-circle twiddle roots & basis splitting ---
// In Verus (SMT over real arithmetic), transcendental `cos`/`sin` are abstracted via
// their algebraic unit-circle laws, and all butterfly / FFT / IFFT / QFT theorems follow
// deductively from those laws.

pub uninterp spec fn spec_tau(n: nat) -> SpecComplex;
pub uninterp spec fn spec_f(n: nat, k: nat, j: nat) -> SpecComplex;

#[verifier::external_body]
pub proof fn axiom_tau_unit(n: nat)
    ensures
        c_norm_sq(spec_tau(n)) == 1.0real,
        c_mul(c_conj(spec_tau(n)), spec_tau(n)) == c1(),
        c_mul(spec_tau(n), c_conj(spec_tau(n))) == c1(),
{
}

#[verifier::external_body]
pub proof fn axiom_f_zero(k: nat)
    ensures
        spec_f(0, k, 0) == c1(),
{
}

#[verifier::external_body]
pub proof fn axiom_f_succ_even(n: nat, q: nat, j: nat)
    ensures
        spec_f(n + 1, 2 * q, j) == spec_f(n, q, j),
        spec_f(n + 1, 2 * q, j + spec_pow2(n)) == spec_f(n, q, j),
{
}

#[verifier::external_body]
pub proof fn axiom_f_succ_odd(n: nat, q: nat, j: nat)
    ensures
        spec_f(n + 1, 2 * q + 1, j) == c_mul(c_pow(spec_tau(n), j), spec_f(n, q, j)),
        spec_f(n + 1, 2 * q + 1, j + spec_pow2(n))
            == c_neg(c_mul(c_pow(spec_tau(n), j), spec_f(n, q, j))),
{
}

pub proof fn lemma_tau_pow_unit(n: nat, j: nat)
    ensures
        c_norm_sq(c_pow(c_conj(spec_tau(n)), j)) == 1.0real,
        c_mul(c_pow(c_conj(spec_tau(n)), j), c_pow(spec_tau(n), j)) == c1(),
        c_mul(c_pow(spec_tau(n), j), c_pow(c_conj(spec_tau(n)), j)) == c1(),
    decreases j,
{
    if j == 0 {
        assert(c_norm_sq(c1()) == 1.0real) by (nonlinear_arith);
        assert(c_mul(c1(), c1()) == c1()) by (nonlinear_arith);
    } else {
        let m = (j - 1) as nat;
        lemma_tau_pow_unit(n, m);
        axiom_tau_unit(n);
        let t = spec_tau(n);
        let tc = c_conj(t);
        let pm = c_pow(t, m);
        let pcm = c_pow(tc, m);
        lemma_norm_sq_mul(pcm, tc);
        assert(c_norm_sq(tc) == 1.0real) by (nonlinear_arith)
            requires tc == c_conj(t), c_norm_sq(t) == 1.0real;
        assert(c_norm_sq(c_mul(pcm, tc)) == 1.0real) by (nonlinear_arith)
            requires
                c_norm_sq(c_mul(pcm, tc)) == c_norm_sq(pcm) * c_norm_sq(tc),
                c_norm_sq(pcm) == 1.0real,
                c_norm_sq(tc) == 1.0real;
        lemma_c_mul_assoc(pcm, tc, c_mul(pm, t));
        lemma_c_mul_assoc(tc, pm, t);
        assert(c_mul(tc, pm) == c_mul(pm, tc)) by (nonlinear_arith);
        lemma_c_mul_assoc(pm, tc, t);
        lemma_c_mul_one(pm);
        lemma_c_mul_assoc(pcm, pm, c1());
        lemma_c_mul_one(c1());

        lemma_c_mul_assoc(pm, t, c_mul(pcm, tc));
        lemma_c_mul_assoc(t, pcm, tc);
        assert(c_mul(t, pcm) == c_mul(pcm, t)) by (nonlinear_arith);
        lemma_c_mul_assoc(pcm, t, tc);
        lemma_c_mul_one(pcm);
        lemma_c_mul_assoc(pm, pcm, c1());
    }
}

// --- DIF Butterfly, Recursive FFT, Inverse FFT, and Quantum Norm ---

pub open spec fn spec_halves(n: nat, x: spec_fn(nat) -> SpecComplex)
    -> (spec_fn(nat) -> SpecComplex, spec_fn(nat) -> SpecComplex)
{
    (|j: nat| x(j), |j: nat| x(j + spec_pow2(n)))
}

pub open spec fn spec_concat(
    n: nat,
    a: spec_fn(nat) -> SpecComplex,
    b: spec_fn(nat) -> SpecComplex,
) -> spec_fn(nat) -> SpecComplex {
    |i: nat| if i < spec_pow2(n) { a(i) } else { b((i - spec_pow2(n)) as nat) }
}

pub open spec fn spec_butterfly_stage(
    n: nat,
    c: real,
    x: spec_fn(nat) -> SpecComplex,
) -> (spec_fn(nat) -> SpecComplex, spec_fn(nat) -> SpecComplex) {
    let (xl, xr) = spec_halves(n, x);
    (
        |j: nat| c_scale(c, c_add(xl(j), xr(j))),
        |j: nat| c_scale(c, c_mul(c_pow(c_conj(spec_tau(n)), j), c_sub(xl(j), xr(j)))),
    )
}

pub open spec fn spec_fft(
    n: nat,
    c: real,
    x: spec_fn(nat) -> SpecComplex,
) -> spec_fn(nat) -> SpecComplex
    decreases n,
{
    if n == 0 {
        x
    } else {
        let m = (n - 1) as nat;
        let (yl, yr) = spec_butterfly_stage(m, c, x);
        spec_concat(m, spec_fft(m, c, yl), spec_fft(m, c, yr))
    }
}

pub open spec fn spec_inv_butterfly_stage(
    n: nat,
    c_inv: real,
    a: spec_fn(nat) -> SpecComplex,
    b: spec_fn(nat) -> SpecComplex,
) -> spec_fn(nat) -> SpecComplex {
    spec_concat(
        n,
        |j: nat| c_scale(c_inv, c_add(a(j), c_mul(c_pow(spec_tau(n), j), b(j)))),
        |j: nat| c_scale(c_inv, c_sub(a(j), c_mul(c_pow(spec_tau(n), j), b(j)))),
    )
}

pub open spec fn spec_ifft(
    n: nat,
    c_inv: real,
    y: spec_fn(nat) -> SpecComplex,
) -> spec_fn(nat) -> SpecComplex
    decreases n,
{
    if n == 0 {
        y
    } else {
        let m = (n - 1) as nat;
        let (yl, yr) = spec_halves(m, y);
        spec_inv_butterfly_stage(m, c_inv, spec_ifft(m, c_inv, yl), spec_ifft(m, c_inv, yr))
    }
}

/// Squared `ℓ²` norm summed over `0..m`.
pub open spec fn spec_sq_norm(m: nat, x: spec_fn(nat) -> SpecComplex) -> real
    decreases m,
{
    if m == 0 {
        0.0real
    } else {
        spec_sq_norm((m - 1) as nat, x) + c_norm_sq(x((m - 1) as nat))
    }
}

// --- Theorems ---

/// Generic DIF butterfly action on even basis `F(n + 1, 2q)`.
pub proof fn lemma_butterfly_even(n: nat, q: nat, c: real, j: nat)
    ensures
        spec_butterfly_stage(n, c, |i: nat| spec_f(n + 1, 2 * q, i)).0(j)
            == c_scale(2.0real * c, spec_f(n, q, j)),
        spec_butterfly_stage(n, c, |i: nat| spec_f(n + 1, 2 * q, i)).1(j) == c0(),
{
    axiom_f_succ_even(n, q, j);
    let f = spec_f(n, q, j);
    let tw = c_pow(c_conj(spec_tau(n)), j);
    assert(c_scale(c, c_add(f, f)) == c_scale(2.0real * c, f)) by (nonlinear_arith);
    assert(c_scale(c, c_mul(tw, c_sub(f, f))) == c0()) by (nonlinear_arith);
}

/// Generic DIF butterfly action on odd basis `F(n + 1, 2q + 1)`.
pub proof fn lemma_butterfly_odd(n: nat, q: nat, c: real, j: nat)
    ensures
        spec_butterfly_stage(n, c, |i: nat| spec_f(n + 1, 2 * q + 1, i)).0(j) == c0(),
        spec_butterfly_stage(n, c, |i: nat| spec_f(n + 1, 2 * q + 1, i)).1(j)
            == c_scale(2.0real * c, spec_f(n, q, j)),
{
    axiom_f_succ_odd(n, q, j);
    lemma_tau_pow_unit(n, j);
    let f = spec_f(n, q, j);
    let t = c_pow(spec_tau(n), j);
    let tc = c_pow(c_conj(spec_tau(n)), j);
    let tf = c_mul(t, f);
    assert(c_scale(c, c_add(tf, c_neg(tf))) == c0()) by (nonlinear_arith);
    lemma_c_mul_sub_neg(tc, tf);
    lemma_c_mul_assoc(tc, t, f);
    lemma_c_mul_one(f);
    lemma_c_scale_scale(c, 2.0real, f);
    assert(c * 2.0real == 2.0real * c);
}

/// Stage round-trip: `inv_butterfly_stage` cancels `butterfly_stage` whenever `2 * c * c_inv == 1`.
pub proof fn lemma_inv_butterfly_butterfly(
    n: nat,
    c: real,
    c_inv: real,
    x: spec_fn(nat) -> SpecComplex,
    i: nat,
)
    requires
        2.0real * c * c_inv == 1.0real,
        i < spec_pow2(n + 1),
    ensures ({
        let (yl, yr) = spec_butterfly_stage(n, c, x);
        spec_inv_butterfly_stage(n, c_inv, yl, yr)(i) == x(i)
    }),
{
    let (yl, yr) = spec_butterfly_stage(n, c, x);
    if i < spec_pow2(n) {
        lemma_tau_pow_unit(n, i);
        let a = x(i);
        let b = x(i + spec_pow2(n));
        let t = c_pow(spec_tau(n), i);
        let tc = c_pow(c_conj(spec_tau(n)), i);
        lemma_c_scale_mul(c, t, c_mul(tc, c_sub(a, b)));
        lemma_c_mul_assoc(t, tc, c_sub(a, b));
        lemma_c_mul_one(c_sub(a, b));
        lemma_c_cancel_add_sub(c, c_inv, a, b);
    } else {
        let j = (i - spec_pow2(n)) as nat;
        lemma_tau_pow_unit(n, j);
        let a = x(j);
        let b = x(j + spec_pow2(n));
        let t = c_pow(spec_tau(n), j);
        let tc = c_pow(c_conj(spec_tau(n)), j);
        assert(j + spec_pow2(n) == i);
        lemma_c_scale_mul(c, t, c_mul(tc, c_sub(a, b)));
        lemma_c_mul_assoc(t, tc, c_sub(a, b));
        lemma_c_mul_one(c_sub(a, b));
        lemma_c_cancel_add_sub(c, c_inv, a, b);
    }
}

proof fn lemma_ifft_congr(
    n: nat,
    c_inv: real,
    x: spec_fn(nat) -> SpecComplex,
    y: spec_fn(nat) -> SpecComplex,
    i: nat,
)
    requires
        i < spec_pow2(n),
        forall|j: nat| j < spec_pow2(n) ==> #[trigger] x(j) == y(j),
    ensures
        spec_ifft(n, c_inv, x)(i) == spec_ifft(n, c_inv, y)(i),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let (xl, xr) = spec_halves(m, x);
        let (yl, yr) = spec_halves(m, y);
        if i < spec_pow2(m) {
            lemma_ifft_congr(m, c_inv, xl, yl, i);
            lemma_ifft_congr(m, c_inv, xr, yr, i);
        } else {
            let j = (i - spec_pow2(m)) as nat;
            lemma_ifft_congr(m, c_inv, xl, yl, j);
            lemma_ifft_congr(m, c_inv, xr, yr, j);
        }
    }
}

/// Full `n`-stage round-trip: `ifft(n, c_inv, fft(n, c, x))[i] == x[i]` for `2 * c * c_inv == 1`.
pub proof fn lemma_ifft_fft_roundtrip(
    n: nat,
    c: real,
    c_inv: real,
    x: spec_fn(nat) -> SpecComplex,
    i: nat,
)
    requires
        2.0real * c * c_inv == 1.0real,
        i < spec_pow2(n),
    ensures
        spec_ifft(n, c_inv, spec_fft(n, c, x))(i) == x(i),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let (bl, br) = spec_butterfly_stage(m, c, x);
        let fx = spec_fft(n, c, x);
        let (hl, hr) = spec_halves(m, fx);
        assert(forall|j: nat| j < spec_pow2(m) ==> #[trigger] hl(j) == spec_fft(m, c, bl)(j));
        assert(forall|j: nat| j < spec_pow2(m) ==> #[trigger] hr(j) == spec_fft(m, c, br)(j));
        if i < spec_pow2(m) {
            lemma_ifft_congr(m, c_inv, hl, spec_fft(m, c, bl), i);
            lemma_ifft_congr(m, c_inv, hr, spec_fft(m, c, br), i);
            lemma_ifft_fft_roundtrip(m, c, c_inv, bl, i);
            lemma_ifft_fft_roundtrip(m, c, c_inv, br, i);
        } else {
            let j = (i - spec_pow2(m)) as nat;
            lemma_ifft_congr(m, c_inv, hl, spec_fft(m, c, bl), j);
            lemma_ifft_congr(m, c_inv, hr, spec_fft(m, c, br), j);
            lemma_ifft_fft_roundtrip(m, c, c_inv, bl, j);
            lemma_ifft_fft_roundtrip(m, c, c_inv, br, j);
        }
        lemma_inv_butterfly_butterfly(m, c, c_inv, x, i);
    }
}

proof fn lemma_sq_norm_split(m: nat, a: nat, x: spec_fn(nat) -> SpecComplex)
    ensures
        spec_sq_norm(a + m, x) == spec_sq_norm(a, x) + spec_sq_norm(m, |j: nat| x(a + j)),
    decreases m,
{
    if m > 0 {
        lemma_sq_norm_split((m - 1) as nat, a, x);
    }
}

proof fn lemma_sq_norm_congr(
    m: nat,
    x: spec_fn(nat) -> SpecComplex,
    y: spec_fn(nat) -> SpecComplex,
)
    requires
        forall|j: nat| j < m ==> #[trigger] x(j) == y(j),
    ensures
        spec_sq_norm(m, x) == spec_sq_norm(m, y),
    decreases m,
{
    if m > 0 {
        lemma_sq_norm_congr((m - 1) as nat, x, y);
    }
}

proof fn lemma_stage_norm_aux(
    m: nat,
    n: nat,
    c: real,
    x: spec_fn(nat) -> SpecComplex,
)
    requires
        2.0real * c * c == 1.0real,
    ensures ({
        let (yl, yr) = spec_butterfly_stage(n, c, x);
        let (xl, xr) = spec_halves(n, x);
        spec_sq_norm(m, yl) + spec_sq_norm(m, yr) == spec_sq_norm(m, xl) + spec_sq_norm(m, xr)
    }),
    decreases m,
{
    if m > 0 {
        let k = (m - 1) as nat;
        lemma_stage_norm_aux(k, n, c, x);
        lemma_tau_pow_unit(n, k);
        lemma_butterfly_norm(x(k), x(k + spec_pow2(n)), c_pow(c_conj(spec_tau(n)), k), c);
    }
}

/// Full `n`-stage quantum FFT norm preservation (`2 * c * c == 1`, i.e. `c = 1/√2`).
pub proof fn lemma_qfft_norm(n: nat, c: real, x: spec_fn(nat) -> SpecComplex)
    requires
        2.0real * c * c == 1.0real,
    ensures
        spec_sq_norm(spec_pow2(n), spec_fft(n, c, x)) == spec_sq_norm(spec_pow2(n), x),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        let p = spec_pow2(m);
        let (bl, br) = spec_butterfly_stage(m, c, x);
        let fl = spec_fft(m, c, bl);
        let fr = spec_fft(m, c, br);
        let fx = spec_fft(n, c, x);
        assert(spec_pow2(n) == p + p);
        lemma_sq_norm_split(p, p, fx);
        lemma_sq_norm_congr(p, fx, fl);
        lemma_sq_norm_congr(p, |j: nat| fx(p + j), fr);
        lemma_qfft_norm(m, c, bl);
        lemma_qfft_norm(m, c, br);
        lemma_stage_norm_aux(p, m, c, x);
        lemma_sq_norm_split(p, p, x);
        lemma_sq_norm_congr(p, x, spec_halves(m, x).0);
        lemma_sq_norm_congr(p, |j: nat| x(p + j), spec_halves(m, x).1);
    }
}

} // verus!

fn main() {}
