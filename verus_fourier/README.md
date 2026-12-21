# verus_fourier

A **Rust + Verus** formalization of the inductive binary construction and Decimation-in-Frequency (DIF / Gentleman–Sande) FFT / IFFT / QFT for lengths $N = 2^n$, organized with a strict 3-layer separation of concerns (**Domain**, **Tests**, **Proofs**).

## Project Structure

```text
verus_fourier/
├── Cargo.toml
├── src/
│   ├── lib.rs
│   └── domain/                  # Pure idiomatic Rust (zero Verus / proof code)
│       ├── mod.rs
│       ├── binary.rs            # pow2, decomp, recomp, bits, of_bits, bitrev, HalfChoice, peel_choices
│       └── numeric.rs           # C64 (f64 complex), cis, w, tau, basis_f, butterfly_stage, fft, ifft, qfft, sq_norm, dft_inner, dsinc, dsinc_prod
├── tests/
│   └── domain_tests.rs          # Standard `cargo test` unit test suite (6 tests)
└── proofs/                      # Standalone Verus specifications, proofs & verified exec functions
    ├── binary_verified.rs       # 28 verified items: binary/bitrev/peel proofs + overflow-free exec_* functions
    └── fourier_verified.rs      # 69 verified items: SpecComplex, butterfly, FFT, IFFT round trip, QFT norm preservation
```

### What Is Verified in `proofs/`

| File | Verified Specifications & Theorems |
| :--- | :--- |
| `proofs/binary_verified.rs` | `lemma_pow2_pos`, `lemma_recomp_decomp`, `lemma_decomp_recomp`, `lemma_bits_length`, `lemma_of_bits_bits`, `lemma_bitrev_lt`, `lemma_bitrev_even`, `lemma_bitrev_odd`, `lemma_bitrev_injective`, `lemma_rebuild_peel_choices`, plus overflow-free verified executable Rust functions `exec_pow2`, `exec_decomp`, `exec_recomp`, and `exec_bitrev` (`n < 63`). |
| `proofs/fourier_verified.rs` | `SpecComplex` over Verus mathematical `real`, `lemma_norm_sq_mul`, two-point parallelogram identity `lemma_butterfly_norm`, `lemma_butterfly_even` / `lemma_butterfly_odd`, stage and full $n$-stage inverse round trips `lemma_inv_butterfly_butterfly` / `lemma_ifft_fft_roundtrip` ($2 c c' = 1$), and full $n$-stage quantum FFT norm preservation `lemma_qfft_norm` ($2 c^2 = 1$). |

> **Note on transcendental functions:** Because Z3 SMT over `real` does not natively include transcendental `cos`/`sin`, `proofs/fourier_verified.rs` isolates the unit-circle twiddle and half-period splitting properties in four explicit `#[verifier::external_body]` axioms (`axiom_tau_unit`, `axiom_f_zero`, `axiom_f_succ_even`, `axiom_f_succ_odd`). All algebraic, butterfly, round-trip, and norm-preservation theorems are machine-checked deductively from them.

## Prerequisites

- **Rust** (`cargo` / `rustup`) for the pure Rust domain and unit tests.
- **Verus** prebuilt `arm64-macos` binary installed at `../../verus/verus` (sibling `verus/` directory beside this repository; version `0.2026.12.20.7c69201`, using the `1.100.1-aarch64-apple-darwin` rustup toolchain), or `verus` on your `PATH`.

## How to Run

All commands below assume your working directory is `verus_fourier/`:

```bash
cd verus_fourier
```

### 1. Run Pure Rust Unit Tests

```bash
cargo test
```

Expected output: `6 passed; 0 failed` (testing binary round trips & `bitrev`, DIF `fft` basis concentration, `ifft ∘ fft` recovery, `qfft` squared $\ell^2$ norm preservation & `basis_fhat` unit norm, `dsinc` Kronecker delta & `dsinc_prod` agreement, and the `dft_inner` bridge).

### 2. Run Verus Formal Verification

```bash
../../verus/verus proofs/binary_verified.rs
../../verus/verus proofs/fourier_verified.rs
```

Expected output:
- `proofs/binary_verified.rs`: `verification results:: 28 verified, 0 errors`
- `proofs/fourier_verified.rs`: `verification results:: 69 verified, 0 errors` (~1.5 s)

To inspect per-function verification timing:

```bash
../../verus/verus --time proofs/fourier_verified.rs
```
