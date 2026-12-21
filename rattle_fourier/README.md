# rattle_fourier

An **AnTT** (Rattle's cubical proof assistant) formalization of the inductive binary construction and Decimation-in-Frequency (DIF / Gentleman–Sande) FFT / IFFT / QFT for lengths $N = 2^n$, completely verified with **zero axioms** and **zero holes**, organized with a strict 3-layer separation of concerns (**Domain**, **Tests**, **Proofs**).

## Project Structure

```text
rattle_fourier/
├── antt-project.json            # Library `inductive_fourier` mounting `std`, `native`, `reals` (nat extension, no axioms)
└── src/
    ├── Lib.antt                 # Root module re-exporting Domain, Tests, Proofs
    ├── Domain.antt
    ├── Domain/                  # Pure functional definitions (zero proof declarations)
    │   ├── Binary.antt          # pow2, decomp, recomp, bits, ofBits, bitrev
    │   ├── Complex.antt         # ℂ over Dedekind ℝ, arithmetic, conj, normSq, cpow, cis
    │   └── Fourier.antt         # halfPow, step, w, F, τ, halves, concat, butterflyStage, isqrt2, Fhat, fft, invButterflyStage, ifft, qfft, sqNorm
    ├── Tests.antt
    ├── Tests/                   # Kernel-reduced computational unit tests (`refl`)
    │   └── BinaryTests.antt     # 10 unit tests (including exhaustive `all_below 16` checks)
    ├── Proofs.antt
    └── Proofs/                  # Formal proofs strictly separated from Domain
        ├── Binary.antt          # pow2_pos, recomp_decomp, decomp_recomp, bits_length, ofBits_bits, bitrev_*
        ├── Complex.antt         # ℂ_ext, ring laws, normSq_mul, normSq_parallelogram, cpow_*, cis_*
        ├── Angles.antt          # whole_add, whole_two_mul, whole_pow2_mul_halfPow, step_succ
        ├── FourierBase.antt     # twiddle_step/even/odd, w_succ_pow_half, half_period, F_succ_even_*, F_succ_odd_*
        ├── Butterfly.antt       # conj_tau_pow_mul, butterfly_even_*, butterfly_odd_*, averaged specializations
        ├── FFT.antt             # butterfly_zero_*, fft_zero, fft_F (basis concentrates at bitrev n k)
        ├── InverseFFT.antt      # invButterfly_butterfly, ifft_congr, ifft_fft_roundtrip (2cc' = 1), ifft_fft_avg
        └── Unitarity.antt       # isqrt2_sq ((1/√2)² = 1/2), butterfly_norm, stage_norm, qfft_norm
```

## Design Highlights

- **Constructive & axiom-free**: Built directly on AnTT's `reals` library (located Dedekind cuts with constructive `sin`, `cos`, `π`, `sqrt`, `inv_sqrt`, and `Field.Sum.sum`). No `lem`, no `ac`, and no custom axioms.
- **Division-free dyadic scaling**: Uses `halfPow n = (1/2)^n` in `Domain/Fourier.antt`, so all step and twiddle identities reduce to pure ring equations verified by AnTT's reflection solver (`reals.Solver.Ring.ring`).
- **Controlled unfolding**: Domain definitions are marked `abbrev pub` or `unfoldable pub`, keeping proof checking fast and predictable (~1.2 s for all 16 modules + 120 dependency modules).

## Prerequisites

- **AnTT** built from `anthropics/rattle` at `../../rattle/antt/target/release/antt` (sibling `rattle/` directory beside this repository; built with Rust `nightly-2026-08-15` via `cargo build --release -p antt`), or `antt` on your `PATH`.
- The library mounts in `antt-project.json` use relative paths (`../../rattle/antt/lib{,/native,/reals}`). Update those three paths if your `rattle` checkout lives elsewhere.

*(Note: While Rattle's full `.rt` x86-64 compiler targets Linux, the AnTT proof assistant builds and runs natively on macOS.)*

## How to Run

All commands below assume your working directory is `rattle_fourier/`:

```bash
cd rattle_fourier
```

### Check the entire project (Domain + Tests + Proofs)

```bash
../../rattle/antt/target/release/antt check src
```

Expected output (`EXIT=0`):
- **16 modules, 145 declarations admitted, 0 rejected, 0 holes, 0 warnings** (~1.2 s).

### Useful AnTT commands
```bash
# Check a single module while editing (allowing ?holes)
../../rattle/antt/target/release/antt check --allow-holes src/Proofs/FFT.antt

# Inspect the type of a definition or theorem
../../rattle/antt/target/release/antt type src/Proofs/Unitarity.antt qfft_norm

# Evaluate a closed term to normal form
../../rattle/antt/target/release/antt nf src/Tests/BinaryTests.antt test_bitrev_4_13
```
