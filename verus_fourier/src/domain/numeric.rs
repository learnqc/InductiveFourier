//! Pure functional IEEE-754 complex arithmetic, inductive DIF FFT, inverse FFT,
//! unitary QFT, discrete sinc (`dsinc` / `dsinc_prod`), and DFT inner product.
//! Zero verification annotations.

use std::f64::consts::{FRAC_1_SQRT_2, PI};
use std::ops::{Add, Mul, Neg, Sub};

use crate::domain::binary::pow2;

/// Double-precision complex number.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct C64 {
    pub re: f64,
    pub im: f64,
}

impl C64 {
    pub const ZERO: C64 = C64 { re: 0.0, im: 0.0 };
    pub const ONE: C64 = C64 { re: 1.0, im: 0.0 };
    pub const I: C64 = C64 { re: 0.0, im: 1.0 };

    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    pub fn of_real(r: f64) -> Self {
        Self { re: r, im: 0.0 }
    }

    pub fn conj(self) -> Self {
        Self { re: self.re, im: -self.im }
    }

    pub fn scale(self, c: f64) -> Self {
        Self { re: c * self.re, im: c * self.im }
    }

    pub fn norm_sq(self) -> f64 {
        self.re * self.re + self.im * self.im
    }

    pub fn abs(self) -> f64 {
        self.norm_sq().sqrt()
    }

    pub fn dist(self, other: Self) -> f64 {
        (self - other).abs()
    }

    pub fn pow(self, exp: usize) -> Self {
        let mut acc = Self::ONE;
        for _ in 0..exp {
            acc = acc * self;
        }
        acc
    }
}

impl Add for C64 {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        Self { re: self.re + rhs.re, im: self.im + rhs.im }
    }
}

impl Sub for C64 {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        Self { re: self.re - rhs.re, im: self.im - rhs.im }
    }
}

impl Mul for C64 {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        Self {
            re: self.re * rhs.re - self.im * rhs.im,
            im: self.re * rhs.im + self.im * rhs.re,
        }
    }
}

impl Neg for C64 {
    type Output = Self;
    fn neg(self) -> Self {
        Self { re: -self.re, im: -self.im }
    }
}

/// Unit-circle point `cos θ + i sin θ`.
pub fn cis(theta: f64) -> C64 {
    C64::new(theta.cos(), theta.sin())
}

/// Covering `k * L` in `N = 2^n` equal steps.
pub fn step(n: usize, k: usize, l: f64) -> f64 {
    (k as f64) / (pow2(n) as f64) * l
}

/// The `k`-th of the `2^n` equal steps around the unit circle.
pub fn w(n: usize, k: usize) -> C64 {
    cis(step(n, k, 2.0 * PI))
}

/// Base twiddle `τ_n = cis(π / 2^n)`.
pub fn tau(n: usize) -> C64 {
    cis(PI / (pow2(n) as f64))
}

/// Integer Fourier basis sequence `F(n, k)` of length `2^n`.
pub fn basis_f(n: usize, k: usize) -> Vec<C64> {
    let wn = w(n, k);
    (0..pow2(n)).map(|j| wn.pow(j)).collect()
}

/// Real-frequency basis sequence `FReal(n, κ)` of length `2^n`.
pub fn basis_f_real(n: usize, kappa: f64) -> Vec<C64> {
    let len = pow2(n);
    (0..len)
        .map(|j| cis((2.0 * PI * kappa / (len as f64)) * (j as f64)))
        .collect()
}

/// Normalized quantum basis `Fhat(n, k) = (1 / √2)^n * F(n, k)`.
pub fn basis_fhat(n: usize, k: usize) -> Vec<C64> {
    let s = FRAC_1_SQRT_2.powi(n as i32);
    basis_f(n, k).into_iter().map(|z| z.scale(s)).collect()
}

/// Split a length-`2^(n+1)` slice into its left and right halves of length `2^n`.
pub fn halves<T: Copy>(x: &[T]) -> (Vec<T>, Vec<T>) {
    let half = x.len() / 2;
    (x[..half].to_vec(), x[half..].to_vec())
}

/// Concatenate two halves.
pub fn concat<T: Copy>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    out.extend_from_slice(a);
    out.extend_from_slice(b);
    out
}

/// Single DIF butterfly stage scaled by `c`.
pub fn butterfly_stage(n: usize, c: f64, x: &[C64]) -> (Vec<C64>, Vec<C64>) {
    let (xl, xr) = halves(x);
    let tau_inv = tau(n).conj();
    let len = pow2(n);
    let mut out_l = Vec::with_capacity(len);
    let mut out_r = Vec::with_capacity(len);
    for j in 0..len {
        out_l.push((xl[j] + xr[j]).scale(c));
        out_r.push((tau_inv.pow(j) * (xl[j] - xr[j])).scale(c));
    }
    (out_l, out_r)
}

/// Recursive full DIF FFT.
pub fn fft(n: usize, c: f64, x: &[C64]) -> Vec<C64> {
    if n == 0 {
        return x.to_vec();
    }
    let (yl, yr) = butterfly_stage(n - 1, c, x);
    let fl = fft(n - 1, c, &yl);
    let fr = fft(n - 1, c, &yr);
    concat(&fl, &fr)
}

/// Inverse pre-twiddled butterfly stage scaled by `c'`.
pub fn inv_butterfly_stage(n: usize, c_inv: f64, a: &[C64], b: &[C64]) -> Vec<C64> {
    let t = tau(n);
    let len = pow2(n);
    let mut out_l = Vec::with_capacity(len);
    let mut out_r = Vec::with_capacity(len);
    for j in 0..len {
        let tb = t.pow(j) * b[j];
        out_l.push((a[j] + tb).scale(c_inv));
        out_r.push((a[j] - tb).scale(c_inv));
    }
    concat(&out_l, &out_r)
}

/// Recursive inverse FFT.
pub fn ifft(n: usize, c_inv: f64, y: &[C64]) -> Vec<C64> {
    if n == 0 {
        return y.to_vec();
    }
    let (yl, yr) = halves(y);
    let a = ifft(n - 1, c_inv, &yl);
    let b = ifft(n - 1, c_inv, &yr);
    inv_butterfly_stage(n - 1, c_inv, &a, &b)
}

/// Quantum FFT (`c = 1 / √2`).
pub fn qfft(n: usize, x: &[C64]) -> Vec<C64> {
    fft(n, FRAC_1_SQRT_2, x)
}

/// Squared `ℓ²` norm.
pub fn sq_norm(x: &[C64]) -> f64 {
    x.iter().map(|z| z.norm_sq()).sum()
}

/// Unnormalized DFT inner product `∑ j, conj(F(n, m)[j]) * x[j]`.
pub fn dft_inner(n: usize, m: usize, x: &[C64]) -> C64 {
    let f = basis_f(n, m);
    f.iter()
        .zip(x.iter())
        .fold(C64::ZERO, |acc, (&fj, &xj)| acc + fj.conj() * xj)
}

/// Normalized discrete sinc (`1 / 2^n`-averaged DFT of `FReal(n, κ)` at bin `m`).
pub fn dsinc(n: usize, kappa: f64, m: usize) -> C64 {
    let len = pow2(n);
    let s = (0..len).fold(C64::ZERO, |acc, j| {
        acc + cis((2.0 * PI * (kappa - m as f64) / (len as f64)) * (j as f64))
    });
    s.scale(1.0 / (len as f64))
}

/// `m`-stage product form of `dsinc` along the LSB-first binary path of `k`.
pub fn dsinc_prod(m: usize, v: f64, k: usize) -> C64 {
    if m == 0 {
        C64::ONE
    } else if k % 2 == 0 {
        cis(PI * v / 2.0).scale((PI * v / 2.0).cos()) * dsinc_prod(m - 1, v / 2.0, k / 2)
    } else {
        cis(PI * (v - 1.0) / 2.0).scale((PI * v / 2.0).sin())
            * dsinc_prod(m - 1, (v - 1.0) / 2.0, k / 2)
    }
}
