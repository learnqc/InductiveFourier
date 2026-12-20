Create a new Lean 4 project (with Mathlib) called `InductiveFourier` that formalizes the inductive construction and deconstruction of natural numbers (binary) and Fourier bases (FFT / QFT butterfly stages) for lengths `N = 2^n`.

### Project Structure
- `InductiveFourier/Binary.lean` — Binary construction/deconstruction of `Nat` (`k = 2q + r`).
- `InductiveFourier/Angles.lean` — Linear step function `s(n, k, L)` and inductive step lemmas.
- `InductiveFourier/FourierBase.lean` — `cis`, roots `w(n, k)`, Fourier basis sequences `F(n, k)`, half-period symmetry, and inductive construction from `n` to `n + 1`.
- `InductiveFourier/Butterfly.lean` — Single-stage FFT butterfly (both unnormalized, `1/2`-normalized, and `1/sqrt(2)` unitary/quantum versions) and proof of action on `F(n+1, 2q)` and `F(n+1, 2q+1)`.
- `InductiveFourier/FFT.lean` — Recursive full FFT as repeated stage application (mirroring successive division by 2) and round-trip/orthogonality theorems.

### Exact Mathematical Specification

1. **Binary (`Binary.lean`)**
   - Define `decomp (k : Nat) : Nat × Fin 2 := (k / 2, ⟨k % 2, Nat.mod_lt _ (by omega)⟩)` and `recomp (q : Nat) (r : Fin 2) : Nat := 2 * q + r.val`.
   - Prove `recomp_decomp` and `decomp_recomp` (bijection / round-trip).
   - Define bounded recursion on `n` representing the length-`n` LSB-first binary path for `k < 2^n`.

2. **Angles (`Angles.lean`)**
   - Define `step (n k : Nat) (L : Real) : Real := (k : Real) / (2 ^ n : Real) * L`.
   - Prove `step_succ`: for any `n q : Nat`, `r : Fin 2`, `L : Real`,
     `step (n + 1) (2 * q + r.val) L = step n q L + (r.val : Real) * L / (2 ^ (n + 1) : Real)`.

3. **Fourier Bases (`FourierBase.lean`)**
   - Define `cis (θ : Real) : Complex := Complex.cos θ + Complex.sin θ * Complex.I` and prove `cis_zero`, `cis_add`, `cis_mul`, `cis_pi`, `cis_pow`, and `cis_neg`.
   - Define `w (n k : Nat) (L : Real := 2 * Real.pi) : Complex := cis (step n k L)`.
   - Define the base sequence `F (n k : Nat) : Fin (2 ^ n) → Complex := fun j => (w n k) ^ j.val`.
   - Prove `twiddle_step`: `w (n + 1) (2 * q + r.val) = w n q * cis ((r.val : Real) * Real.pi / (2 ^ n : Real))`.
     (Note: `2 * π / 2^(n+1) = π / 2^n`.)
   - Define the base twiddle `τ (n : Nat) : Complex := cis (Real.pi / (2 ^ n : Real))`.
   - Prove `half_period` (for `n ≥ 1` and `j : Nat` with `j + 2^(n-1) < 2^n`):
     `(w n k) ^ (j + 2^(n-1)) = (-1 : Complex) ^ k * (w n k) ^ j`.
   - Prove `F_succ_even`: splitting `F (n + 1) (2 * q)` into its left and right halves of length `2^n` yields `(F n q, F n q)`.
   - Prove `F_succ_odd`: splitting `F (n + 1) (2 * q + 1)` into its left and right halves yields `(fun j => τ n ^ j.val * F n q j, fun j => -(τ n ^ j.val * F n q j))`.

4. **Butterfly Stage (`Butterfly.lean`)**
   - Parameterize a generic butterfly stage by a real scalar `c : Real`:
     ```lean
     def split {N : Nat} (x : Fin (2 * N) → Complex) :
         (Fin N → Complex) × (Fin N → Complex) :=
       (fun j => x ⟨j.val, by omega⟩, fun j => x ⟨j.val + N, by omega⟩)

     def butterflyStage (n : Nat) (c : Real) (x : Fin (2 ^ (n + 1)) → Complex) :
         (Fin (2 ^ n) → Complex) × (Fin (2 ^ n) → Complex) :=
       let (xL, xR) := split (by rw [← Nat.mul_two, ← Nat.pow_succ]; exact x)
       (fun j => c * (xL j + xR j),
        fun j => c * ((τ n)⁻¹ ^ j.val * (xL j - xR j)))
     ```
   - Prove the generic stage theorems:
     - `butterfly_even`: `butterflyStage n c (F (n + 1) (2 * q)) = (fun j => (2 * c) * F n q j, 0)`.
     - `butterfly_odd`: `butterflyStage n c (F (n + 1) (2 * q + 1)) = (0, fun j => (2 * c) * F n q j)`.
   - Specialize to the three standard normalizations:
     - **Unnormalized** (`c = 1`): factor `2`.
     - **Averaged** (`c = 1/2`): exact `(F n q, 0)` and `(0, F n q)`.
     - **Quantum / Unitary** (`c = (Real.sqrt 2)⁻¹`): define `Fhat (n k : Nat) (j : Fin (2 ^ n)) : Complex := ((Real.sqrt 2)⁻¹) ^ n * F n k j` and prove `butterflyStage n (Real.sqrt 2)⁻¹` maps `Fhat (n + 1) (2 * q)` to `(Fhat n q, 0)` and `Fhat (n + 1) (2 * q + 1)` to `(0, Fhat n q)`.

5. **Full FFT (`FFT.lean`)**
   - Define `fft (n : Nat) (c : Real) : (Fin (2 ^ n) → Complex) → (Fin (2 ^ n) → Complex)` inductively on `n` by applying `butterflyStage` and recursing on both halves.
   - Prove that applying `fft n (1/2)` to `F n k` concentrates all weight at the bit-reversed index of `k`.
   - Ensure `lake build` succeeds with zero errors and no `sorry`s.

### Engineering Constraints
- Use Lean 4 + current Mathlib conventions (`Real`, `Complex`, `Fin`, `omega`, `ring`, `field_simp`).
- Keep proofs modular and avoid heavy automation where a 3-line rewrite works.
- Add brief docstrings connecting each Lean definition to the unifying "covering `k * L` in `N = 2^n` steps" intuition.

### Additional Modules to Add

6. **Inverse FFT & Adjoint Stages (`InverseFFT.lean`)**
   - Define the conjugate-twiddle inverse butterfly stage `invButterflyStage (n : Nat) (c : Real)` using `τ n` (forward rotation instead of `(τ n)⁻¹`) and pairing sum/difference with the appropriate scaling:
     - **Averaged round-trip:** pair forward `fft n (1 / 2)` with `ifft n 1` (or symmetric `c = 1 / Real.sqrt 2` on both sides with conjugation for exact self-adjoint/unitary inversion).
     - **Quantum / QFT† convention:** define `qftStage (n : Nat)` and `qftDaggerStage (n : Nat)` with scaling `(Real.sqrt 2)⁻¹` and complex conjugation on the twiddle factors so that `qftDaggerStage` is the exact inverse of `qftStage`.
   - Prove `invButterfly_even` and `invButterfly_odd` on `(F n q, 0)` and `(0, F n q)`.
   - Prove `ifft_fft_roundtrip`: for any `x : Fin (2 ^ n) → Complex`, applying the forward stage/transform and its inverse recovers `x` (up to `Finset.sum` / `Fin` index re-indexing).

7. **Quantum Norm Preservation & Unitarity (`Unitarity.lean`)**
   - Define squared $\ell^2$ norm on `Fin M → Complex`:
     ```lean
     def sqNorm {M : Nat} (x : Fin M → Complex) : Real :=
       ∑ j : Fin M, Complex.normSq (x j)
     ```
   - Prove the **2-point / butterfly norm identity** for any `a b : Complex` and unimodular `t : Complex` (`Complex.normSq t = 1`):
     `Complex.normSq ((a + b) / Real.sqrt 2) + Complex.normSq (t * (a - b) / Real.sqrt 2) = Complex.normSq a + Complex.normSq b`.
   - Lift to **stage-level norm preservation**:
     `sqNorm (stageL) + sqNorm (stageR) = sqNorm xL + sqNorm xR` when `c = (Real.sqrt 2)⁻¹` and the twiddle factor has `normSq = 1`.
   - Prove **basis normalization**: `sqNorm (Fhat n k) = 1` (matching the quantum $\frac{1}{\sqrt{N}}$ convention where $N = 2^n$).
   - Lift by induction on `n` to **full quantum FFT norm preservation** (`sqNorm (qfft n x) = sqNorm x`).