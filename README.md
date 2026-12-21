# InductiveFourier

A Lean 4 + Mathlib formalization of the inductive construction and deconstruction of natural numbers (binary) and Fourier bases (Decimation-in-Frequency FFT / QFT) for lengths $N = 2^n$, completely verified with zero `sorry`s.

## Unifying Idea

Every index $k < 2^n$ is built and peeled one bit at a time via $k = 2q + r$ ($r \in \{0, 1\}$). Covering a total length $k \cdot L$ in $N = 2^n$ equal steps refines by the exact same recursion:

$$s(n + 1,\, 2q + r,\, L) = s(n,\, q,\, L) + \frac{r \cdot L}{2^{n+1}}.$$

On the unit circle ($L = 2\pi$), this induces the Decimation-in-Frequency (DIF / Gentleman–Sande) butterfly stage: splitting a length-$2^{n+1}$ signal into its first and second halves isolates even frequencies $2q$ in the sum branch and odd frequencies $2q + 1$ in the $\tau_n^{-j}$-twiddled difference branch, reducing both to length-$2^n$ problems indexed by $q$. Repeating the stage $n$ times mirrors successive division by $2$, concentrating $F(n, k)$ at the bit-reversed index of $k$.

## Project Structure

All modules live under `InductiveFourier/` and are re-exported by `InductiveFourier.lean`:

| Module | Contents & Key Theorems |
| :--- | :--- |
| `Binary.lean` | Binary deconstruction/reconstruction (`decomp`, `recomp`), round-trip proofs (`recomp_decomp`, `decomp_recomp`), and length-$n$ LSB-first bit paths (`bits`, `ofBits`, `ofBits_bits`). |
| `Angles.lean` | Linear step function `step n k L` and inductive refinement `step_succ`. |
| `FourierBase.lean` | `cis`, unit-circle roots `w n k`, basis sequences `F n k`, base twiddle `τ n = cis(π / 2^n)`, `twiddle_step`, `half_period`, and half-splitting lemmas `F_succ_even` / `F_succ_odd`. |
| `Butterfly.lean` | Generic DIF `butterflyStage n c` parameterized by scale $c \in \mathbb{R}$, `butterfly_even` / `butterfly_odd`, and specializations for unnormalized ($c = 1$), averaged ($c = 1/2$), and quantum/unitary ($c = 1/\sqrt{2}$ on `Fhat`). |
| `FFT.lean` | Recursive DIF `fft`, `bitrev` (with `bitrev_lt`, `bitrev_injective`), `fft_F` (averaged FFT concentrates `F n k` at `bitrev n k`), and disjoint-support orthogonality `fft_F_orthogonal`. |
| `InverseFFT.lean` | Pre-twiddled inverse stage `invButterflyStage`, recursive `ifft`, general stage and full round-trip theorems (`ifft_fft_roundtrip`, `fft_ifft_roundtrip`) whenever $2 c c' = 1$, plus `qftStage` / `qftDaggerStage` with conjugated twiddles. |
| `Unitarity.lean` | Squared $\ell^2$ norm `sqNorm`, two-point butterfly parallelogram identity `butterfly_norm`, stage-level norm preservation `stage_norm`, unit-norm basis `sqNorm_Fhat`, and full quantum FFT norm preservation `qfft_norm`. |
| `Peel.lean` | Explicit leaf-to-root peeling (`HalfChoice`, `peelStep`, `peelChoices`, `rebuildFromChoices`), unified parity lemma `peelStep_zeroes_opposite_and_passes_up`, `peelStep_avg`, and `rebuild_peelChoices`. |
| `RealFreq.lean` | Extension to arbitrary real frequencies `FReal n κ`, half-angle identities (`one_add_cis_pi_mul`, `one_sub_cis_pi_mul`), and `butterfly_real_stage` showing the $\cos(\pi\kappa/2)$ and $-i\sin(\pi\kappa/2)$ quadrature envelopes. |
| `Dsinc.lean` | Normalized discrete sinc (Dirichlet kernel) `dsinc`, inductive even/odd recurrences (`dsinc_succ_even`, `dsinc_succ_odd`), and the integer-bin Kronecker-delta theorem (`dsinc_nat_diag`, `dsinc_nat_off_diag`, `dsinc_nat_eq_ite`). |
| `Orthogonality.lean` | Averaged discrete $L^2$ inner product `innerL2`, `F_eq_cis`, basis orthonormality `F_orthonormal_innerL2`, and the unnormalized Gram identity `sum_conj_F_mul_F`. |
| `DFTBridge.lean` | Unnormalized DFT inner product `dftInner`, single-stage factorization `dftInner_butterflyStage`, and full $n$-stage identity `dftInner_eq_fft` connecting `dftInner m x` to `fft n c x` at slot `bitrev n m`. |
| `LineFrame.lean` | Unwrapped real line frame (`SignDir`, `StageParity`, `LineFrame`, `stepPos`, `refineFrame`, `peelLineStep`) and decoupled real stage weights (`cosWeight`, `sinWeight`, `weight_sq_inv_dir`). |

## Conventions

- **Forward FFT (`fft`)**: Decimation-in-Frequency (DIF / Gentleman–Sande) — natural-order input, post-difference twiddle $\tau_n^{-j}$, bit-reversed frequency output.
- **Inverse FFT (`ifft`)**: Reversed stage order with pre-twiddle $\tau_n^{j}$, acting as the exact stage-by-stage inverse of `fft` without an intermediate bit-reversal pass.
- **Normalizations**:
  - *Unnormalized*: $c = 1$ (stage gain $2$).
  - *Averaged*: forward $c = 1/2$, inverse $c' = 1$.
  - *Quantum / Unitary*: $c = c' = 1/\sqrt{2}$ with basis `Fhat n k j = (1/√2)^n * F n k j` and conjugated twiddles.

## Building

Requires [elan](https://github.com/leanprover/elan) (Lean `v4.35.0`, Mathlib `v4.35.0`):

```bash
lake exe cache get
lake build
```

A Lean 4 + Mathlib formalization of the inductive construction and deconstruction of natural numbers (binary) and Fourier bases (Decimation-in-Frequency FFT / QFT) for lengths $N = 2^n$, completely verified with zero `sorry`s.

## Unifying Idea

Every index $k < 2^n$ is built and peeled one bit at a time via $k = 2q + r$ ($r \in \{0, 1\}$). Covering a total length $k \cdot L$ in $N = 2^n$ equal steps refines by the exact same recursion:

$$s(n + 1,\, 2q + r,\, L) = s(n,\, q,\, L) + \frac{r \cdot L}{2^{n+1}}.$$

On the unit circle ($L = 2\pi$), this induces the Decimation-in-Frequency (DIF / Gentleman–Sande) butterfly stage: splitting a length-$2^{n+1}$ signal into its first and second halves isolates even frequencies $2q$ in the sum branch and odd frequencies $2q + 1$ in the $\tau_n^{-j}$-twiddled difference branch, reducing both to length-$2^n$ problems indexed by $q$. Repeating the stage $n$ times mirrors successive division by $2$, concentrating $F(n, k)$ at the bit-reversed index of $k$.

## Project Structure

All modules live under `InductiveFourier/` and are re-exported by `InductiveFourier.lean`:

| Module | Contents & Key Theorems |
| :--- | :--- |
| `Binary.lean` | Binary deconstruction/reconstruction (`decomp`, `recomp`), round-trip proofs (`recomp_decomp`, `decomp_recomp`), and length-$n$ LSB-first bit paths (`bits`, `ofBits`, `ofBits_bits`). |
| `Angles.lean` | Linear step function `step n k L` and inductive refinement `step_succ`. |
| `FourierBase.lean` | `cis`, unit-circle roots `w n k`, basis sequences `F n k`, base twiddle `τ n = cis(π / 2^n)`, `twiddle_step`, `half_period`, and half-splitting lemmas `F_succ_even` / `F_succ_odd`. |
| `Butterfly.lean` | Generic DIF `butterflyStage n c` parameterized by scale $c \in \mathbb{R}$, `butterfly_even` / `butterfly_odd`, and specializations for unnormalized ($c = 1$), averaged ($c = 1/2$), and quantum/unitary ($c = 1/\sqrt{2}$ on `Fhat`). |
| `FFT.lean` | Recursive DIF `fft`, `bitrev` (with `bitrev_lt`, `bitrev_injective`), `fft_F` (averaged FFT concentrates `F n k` at `bitrev n k`), and disjoint-support orthogonality `fft_F_orthogonal`. |
| `InverseFFT.lean` | Pre-twiddled inverse stage `invButterflyStage`, recursive `ifft`, general stage and full round-trip theorems (`ifft_fft_roundtrip`, `fft_ifft_roundtrip`) whenever $2 c c' = 1$, plus `qftStage` / `qftDaggerStage` with conjugated twiddles. |
| `Unitarity.lean` | Squared $\ell^2$ norm `sqNorm`, two-point butterfly parallelogram identity `butterfly_norm`, stage-level norm preservation `stage_norm`, unit-norm basis `sqNorm_Fhat`, and full quantum FFT norm preservation `qfft_norm`. |
| `Peel.lean` | Explicit leaf-to-root peeling (`HalfChoice`, `peelStep`, `peelChoices`, `rebuildFromChoices`), unified parity lemma `peelStep_zeroes_opposite_and_passes_up`, `peelStep_avg`, and `rebuild_peelChoices`. |
| `RealFreq.lean` | Extension to arbitrary real frequencies `FReal n κ`, half-angle identities (`one_add_cis_pi_mul`, `one_sub_cis_pi_mul`), and `butterfly_real_stage` showing the $\cos(\pi\kappa/2)$ and $-i\sin(\pi\kappa/2)$ quadrature envelopes. |
| `Dsinc.lean` | Normalized discrete sinc (Dirichlet kernel) `dsinc`, inductive even/odd recurrences (`dsinc_succ_even`, `dsinc_succ_odd`), and the integer-bin Kronecker-delta theorem (`dsinc_nat_diag`, `dsinc_nat_off_diag`, `dsinc_nat_eq_ite`). |
| `Orthogonality.lean` | Averaged discrete $L^2$ inner product `innerL2`, `F_eq_cis`, basis orthonormality `F_orthonormal_innerL2`, and the unnormalized Gram identity `sum_conj_F_mul_F`. |
| `DFTBridge.lean` | Unnormalized DFT inner product `dftInner`, single-stage factorization `dftInner_butterflyStage`, and full $n$-stage identity `dftInner_eq_fft` connecting `dftInner m x` to `fft n c x` at slot `bitrev n m`. |
| `LineFrame.lean` | Unwrapped real line frame (`SignDir`, `StageParity`, `LineFrame`, `stepPos`, `refineFrame`, `peelLineStep`) and decoupled real stage weights (`cosWeight`, `sinWeight`, `weight_sq_inv_dir`). |

## Conventions

- **Forward FFT (`fft`)**: Decimation-in-Frequency (DIF / Gentleman–Sande) — natural-order input, post-difference twiddle $\tau_n^{-j}$, bit-reversed frequency output.
- **Inverse FFT (`ifft`)**: Reversed stage order with pre-twiddle $\tau_n^{j}$, acting as the exact stage-by-stage inverse of `fft` without an intermediate bit-reversal pass.
- **Normalizations**:
  - *Unnormalized*: $c = 1$ (stage gain $2$).
  - *Averaged*: forward $c = 1/2$, inverse $c' = 1$.
  - *Quantum / Unitary*: $c = c' = 1/\sqrt{2}$ with basis `Fhat n k j = (1/√2)^n * F n k j` and conjugated twiddles.

## Building

Requires [elan](https://github.com/leanprover/elan) (Lean `v4.35.0`, Mathlib `v4.35.0`):

```bash
lake exe cache get
lake build
```
