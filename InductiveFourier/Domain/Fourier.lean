import Mathlib
import InductiveFourier.Domain.Binary
import InductiveFourier.Domain.Signal

/-!
# Exact Mathematical Domain (`ℝ` / `ℂ`)

Pure functional definitions over Mathlib's `Real` and `Complex` for all Fourier,
butterfly, FFT, inverse FFT, QFT, peeling, discrete sinc, inner-product, and
unwrapped line-frame concepts. Contains **no theorems, lemmas, or proof code**.
-/

namespace InductiveFourier

noncomputable section

/-! ### Angles & Unit Circle -/

/-- Covering `k * L` in `N = 2^n` steps: the `k`-th grid point `k / 2^n * L`. -/
def step (n k : Nat) (L : Real) : Real :=
  (k : Real) / (2 ^ n : Real) * L

/-- The point at angle `θ` on the unit circle. -/
def cis (θ : Real) : Complex :=
  Complex.cos θ + Complex.sin θ * Complex.I

/-- The `k`-th of the `2^n` equal steps around a circle of length `L` (default `2π`). -/
def w (n k : Nat) (L : Real := 2 * Real.pi) : Complex :=
  cis (step n k L)

/-- Base twiddle: one fine half-step `π / 2^n`. -/
def τ (n : Nat) : Complex :=
  cis (Real.pi / (2 ^ n : Real))

/-- Half-step twiddle factor `τ_n(j) = cis (2 * π * j / 2^(n+1))`. -/
def twiddle (n j : Nat) : Complex :=
  cis ((2 * Real.pi * (j : Real)) / (2 ^ (n + 1) : Real))

/-! ### Fourier Bases -/

/-- Integer Fourier basis sequence of length `2^n`: `j ↦ (w n k)^j`. -/
def F (n k : Nat) : Fin (2 ^ n) → Complex :=
  fun j => (w n k) ^ j.val

/-- Normalized quantum basis vector `F n k / √(2^n)`. -/
def Fhat (n k : Nat) (j : Fin (2 ^ n)) : Complex :=
  (((Real.sqrt 2)⁻¹ : Real) : Complex) ^ n * F n k j

/-- Real-frequency basis of length `2^n`: `FReal n κ j = cis ((2 * π * κ / 2^n) * j)`. -/
def FReal (n : Nat) (κ : Real) : Fin (2 ^ n) → Complex :=
  fun j => cis ((2 * Real.pi * κ / (2 ^ n : Real)) * (j.val : Real))

/-! ### DIF Butterfly, FFT, Inverse FFT, QFT -/

/-- DIF butterfly stage scaled by `c`: sum of halves, and `τ⁻¹`-twiddled difference. -/
def butterflyStage (n : Nat) (c : Real) (x : Fin (2 ^ (n + 1)) → Complex) :
    (Fin (2 ^ n) → Complex) × (Fin (2 ^ n) → Complex) :=
  (fun j => c * ((halves x).1 j + (halves x).2 j),
   fun j => c * ((τ n)⁻¹ ^ j.val * ((halves x).1 j - (halves x).2 j)))

/-- Full DIF FFT: one butterfly stage, then recurse on both halves. -/
def fft : (n : Nat) → Real → (Fin (2 ^ n) → Complex) → (Fin (2 ^ n) → Complex)
  | 0, _, x => x
  | n + 1, c, x =>
    concat (fft n c (butterflyStage n c x).1) (fft n c (butterflyStage n c x).2)

/-- Inverse pre-twiddled butterfly stage: forward `τ n`, sum/difference, scale `c`. -/
def invButterflyStage (n : Nat) (c : Real) (a b : Fin (2 ^ n) → Complex) :
    Fin (2 ^ (n + 1)) → Complex :=
  concat (fun j => c * (a j + τ n ^ j.val * b j)) (fun j => c * (a j - τ n ^ j.val * b j))

/-- Inverse FFT: recurse on both halves, then one inverse stage. -/
def ifft : (n : Nat) → Real → (Fin (2 ^ n) → Complex) → (Fin (2 ^ n) → Complex)
  | 0, _, y => y
  | n + 1, c, y => invButterflyStage n c (ifft n c (halves y).1) (ifft n c (halves y).2)

/-- QFT stage (unitary scale `1/√2`, twiddle `τ⁻¹`). -/
def qftStage (n : Nat) (x : Fin (2 ^ (n + 1)) → Complex) :=
  butterflyStage n (Real.sqrt 2)⁻¹ x

/-- QFT† stage: same scale, conjugated twiddles `conj (τ⁻¹) = τ`. -/
def qftDaggerStage (n : Nat) (a b : Fin (2 ^ n) → Complex) : Fin (2 ^ (n + 1)) → Complex :=
  concat (fun j => ((Real.sqrt 2)⁻¹ : Real) * (a j + starRingEnd ℂ (τ n)⁻¹ ^ j.val * b j))
    (fun j => ((Real.sqrt 2)⁻¹ : Real) * (a j - starRingEnd ℂ (τ n)⁻¹ ^ j.val * b j))

/-- Quantum FFT: all stages at the unitary scale `1/√2`. -/
def qfft (n : Nat) (x : Fin (2 ^ n) → Complex) : Fin (2 ^ n) → Complex :=
  fft n (Real.sqrt 2)⁻¹ x

/-! ### Norms, Inner Products, Peeling & Discrete Sinc -/

/-- Squared `ℓ²` norm. -/
def sqNorm {M : Nat} (x : Fin M → Complex) : Real :=
  ∑ j : Fin M, Complex.normSq (x j)

/-- `1 / 2^n`-averaged discrete `L²` inner product on `Fin (2^n) → Complex`. -/
def innerL2 {n : Nat} (u v : Fin (2 ^ n) → Complex) : Complex :=
  (((2 ^ n : Real)⁻¹ : Real) : Complex) * ∑ j : Fin (2 ^ n), starRingEnd Complex (u j) * v j

/-- Unnormalized DFT inner product `∑ j, conj (F n m j) * x j`. -/
def dftInner {n : Nat} (m : Nat) (x : Fin (2 ^ n) → Complex) : Complex :=
  ∑ j : Fin (2 ^ n), starRingEnd Complex (F n m j) * x j

/-- One step of leaf-to-root peeling: returns `(quotient, choice)` and the zero-filled halves. -/
def peelStep (n k : Nat) (c : Real) :
    Nat × HalfChoice × ((Fin (2 ^ n) → Complex) × (Fin (2 ^ n) → Complex)) :=
  let q := k / 2
  let r : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  let choice := halfChoiceOfRemainder r
  let (outL, outR) := butterflyStage n c (F (n + 1) k)
  let masked :=
    match choice with
    | HalfChoice.left  => (outL, fun _ => (0 : Complex))
    | HalfChoice.right => (fun _ => (0 : Complex), outR)
  (q, choice, masked)

/-- Normalized discrete sinc (`1 / 2^n`-averaged DFT of `FReal n κ` at bin `m`). -/
def dsinc (n : Nat) (κ : Real) (m : Nat) : Complex :=
  (((2 ^ n : Real)⁻¹ : Real) : Complex) *
    ∑ j : Fin (2 ^ n),
      cis ((2 * Real.pi * (κ - (m : Real)) / (2 ^ n : Real)) * (j.val : Real))

/-- Recursive `m`-stage product of `cos`/`sin` envelopes and uniform `cis` phases
along the LSB-first binary path of `k`. -/
def dsincProd : Nat → Real → Nat → Complex
  | 0, _, _ => 1
  | m + 1, v, k =>
    if k % 2 = 0 then
      ((Real.cos (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * v / 2) *
        dsincProd m (v / 2) (k / 2)
    else
      ((Real.sin (Real.pi * v / 2) : Real) : Complex) *
        cis (Real.pi * (v - 1) / 2) *
        dsincProd m ((v - 1) / 2) (k / 2)

/-! ### Unwrapped Line Frame -/

/-- Traversal orientation along the unwrapped ruler (`+1` forward, `-1` reversed). -/
inductive SignDir where
  | pos
  | neg
  deriving DecidableEq, Repr

def SignDir.toReal : SignDir → ℝ
  | .pos => 1
  | .neg => -1

def SignDir.flip : SignDir → SignDir
  | .pos => .neg
  | .neg => .pos

/-- Local parity/branch tag at one dyadic split (even/cos-branch vs odd/sin-branch). -/
inductive StageParity where
  | even
  | odd
  deriving DecidableEq, Repr

def StageParity.bit : StageParity → Nat
  | .even => 0
  | .odd  => 1

def StageParity.toBool : StageParity → Bool
  | .even => false
  | .odd  => true

/-- Convert a stage-parity path (LSB-first) into its bit-reversed integer offset `k_b`. -/
def parityOffset : List StageParity → Nat
  | []      => 0
  | p :: ps => p.bit + 2 * parityOffset ps

/-- Extract the `m`-step LSB-first parity path of a natural number `k`. -/
def parityPath : Nat → Nat → List StageParity
  | 0,     _ => []
  | m + 1, k => (if k % 2 = 0 then .even else .odd) :: parityPath m (k / 2)

/-- Unwrapped line state at stage `n`. -/
structure LineFrame (n : Nat) where
  pos    : ℝ
  dir    : SignDir := .pos
  parity : Fin (2 ^ n) → StageParity

/-- Purely real/line dyadic step: halves the stride scale and shifts by the chosen parity bit. -/
def stepPos (v : ℝ) (parityBit : Nat) : ℝ :=
  (v - (parityBit : ℝ)) / 2

/-- Inductive refinement of a frame from `n` to `n + 1`. -/
def refineFrame {n : Nat}
    (f : LineFrame n)
    (nextPos : ℝ)
    (nextDir : SignDir)
    (branch : StageParity) : LineFrame (n + 1) where
  pos    := nextPos
  dir    := nextDir
  parity := fun idx =>
    if h : idx.val < 2 ^ n then f.parity ⟨idx.val, h⟩ else branch

/-- Peeling/deconstruction step on the unwrapped line. -/
def peelLineStep (v : ℝ) (b : StageParity) : ℝ × StageParity :=
  (stepPos v b.bit, b)

/-- Real-valued cosine stage weight decoupled from complex `cis` bookkeeping. -/
def cosWeight (v : ℝ) (stage : Nat) : ℝ :=
  Real.cos (Real.pi * v / (2 ^ (stage + 1 : Nat)))

/-- Real-valued sine stage weight decoupled from complex `cis` bookkeeping. -/
def sinWeight (v : ℝ) (stage : Nat) : ℝ :=
  Real.sin (Real.pi * v / (2 ^ (stage + 1 : Nat)))

/-! ### DIF Stage Turn Tracking -/

/-- One DIF stage step:
    - `b = false` (top / even branch): `u ↦ u / 2`
    - `b = true`  (bottom / odd, twiddled branch): `u ↦ (u - 1) / 2` -/
def difStep (u : ℝ) (b : Bool) : ℝ :=
  if b then (u - 1) / 2 else u / 2

/-- Apply `m` consecutive DIF stage choices to initial turn count `v`. -/
def difTurns (v : ℝ) : List Bool → ℝ
  | []      => v
  | b :: bs => difTurns (difStep v b) bs

/-- One DIF stage step on the unwrapped line using `StageParity`. -/
def stepPosParity (u : ℝ) (p : StageParity) : ℝ :=
  stepPos u p.bit

/-- Apply `m` consecutive `StageParity` DIF stage choices to initial turn count `v`. -/
def difTurnsParity (v : ℝ) : List StageParity → ℝ
  | []      => v
  | p :: ps => difTurnsParity (stepPosParity v p) ps

/-- Path-tracked unwrapped line state after `m` DIF stages:
    - `pos`: current turn value on the line `(v - k_b) / 2^m`
    - `dir`: traversal sign along the line
    - `path`: accumulated `StageParity` choices (LSB-first) -/
structure PathFrame (m : Nat) where
  pos  : ℝ
  dir  : SignDir := .pos
  path : List StageParity
  hlen : path.length = m

/-- Initial `PathFrame` at stage `0` for a signal with `v` turns. -/
def initFrame (v : ℝ) (d : SignDir := .pos) : PathFrame 0 where
  pos  := v
  dir  := d
  path := []
  hlen := rfl

/-- Single DIF peeling step advancing a `PathFrame` from stage `m` to stage `m + 1`. -/
def peelFrame {m : Nat} (f : PathFrame m) (p : StageParity) : PathFrame (m + 1) where
  pos  := stepPosParity f.pos p
  dir  := f.dir
  path := f.path ++ [p]
  hlen := by simp [f.hlen]

/-- Local amplitude weight at a single DIF stage given the entering turn value `u`:
    - `.even` (sum / top branch):    `cos(π * u / 2)`
    - `.odd`  (difference / bottom): `sin(π * u / 2)` -/
def stageWeight (u : ℝ) : StageParity → ℝ
  | .even => Real.cos (Real.pi * u / 2)
  | .odd  => Real.sin (Real.pi * u / 2)

/-- Recursive product of `stageWeight` factors along an LSB-first parity path `ps`,
    starting from turn value `v`. -/
def weightProd (v : ℝ) : List StageParity → ℝ
  | []      => 1
  | p :: ps => stageWeight v p * weightProd (stepPosParity v p) ps

/-- `PathFrame` with accumulated real `cos`/`sin` amplitude envelope. -/
structure WeightedPathFrame (m : Nat) extends PathFrame m where
  amp : ℝ := 1

/-- Initialize a `WeightedPathFrame` at stage `0` with unit amplitude `1`. -/
def initWeightedFrame (v : ℝ) (d : SignDir := .pos) : WeightedPathFrame 0 where
  toPathFrame := initFrame v d
  amp         := 1

/-- Advance a `WeightedPathFrame` by one DIF peeling step `p`, updating both
    `pos` via `stepPosParity` and `amp` via `stageWeight`. -/
def peelWeightedFrame {m : Nat}
    (wf : WeightedPathFrame m) (p : StageParity) : WeightedPathFrame (m + 1) where
  toPathFrame := peelFrame wf.toPathFrame p
  amp         := wf.amp * stageWeight wf.pos p

/-! ### General Even-Length (`N = 2 * half`) Unitary DIF Butterfly -/

/-- Sample `k` of a `v`-turn signal over `N` steps: `cis (2 * π * v * k / N)`. -/
def signalSample (N : ℕ) (v : ℝ) (k : ℕ) : ℂ :=
  cis (2 * Real.pi * v * (k : ℝ) / (N : ℝ))

/-- Unitary (`1 / √2`) DIF sum butterfly on `(x[k], x[k + N/2])`. -/
def difButterflyEven (xk xkHalf : ℂ) : ℂ :=
  (xk + xkHalf) / Real.sqrt 2

/-- Unitary (`1 / √2`) DIF difference butterfly with twiddle `cis (-2π k / N)`. -/
def difButterflyOdd (N : ℕ) (k : ℕ) (xk xkHalf : ℂ) : ℂ :=
  ((xk - xkHalf) * cis (-2 * Real.pi * (k : ℝ) / (N : ℝ))) / Real.sqrt 2

/-- Scaled `(v / 2)` even sub-window branch over `N / 2` steps. -/
def scaledEvenBranch (N : ℕ) (v : ℝ) (k : ℕ) : ℂ :=
  (Real.sqrt 2 : ℂ) * (Real.cos (Real.pi * v / 2) : ℂ) * cis (Real.pi * v / 2) *
    signalSample (N / 2) (v / 2) k

/-- Scaled `((v - 1) / 2)` odd sub-window branch over `N / 2` steps. -/
def scaledOddBranch (N : ℕ) (v : ℝ) (k : ℕ) : ℂ :=
  (Real.sqrt 2 : ℂ) * (Real.sin (Real.pi * v / 2) : ℂ) * (-Complex.I) * cis (Real.pi * v / 2) *
    signalSample (N / 2) ((v - 1) / 2) k

/-! ### Parameter-Level Geometric Phasor (`GeomSignal`) -/

/-- Parameter-level geometric phasor `geom(N, v, s, mag, phase)`:
    - `N`: window length (number of steps)
    - `v`: frequency in full turns across the `N`-step window
    - `s`: orientation/step sign (`+1` or `-1`, matching `SignDir`)
    - `mag`: real amplitude/envelope factor
    - `phase`: accumulated global phase offset (in radians) -/
structure GeomSignal where
  N     : ℕ
  v     : ℝ
  s     : ℝ
  mag   : ℝ
  phase : ℝ := 0

/-- Evaluate `GeomSignal` at sample index `k`. -/
def GeomSignal.sample (g : GeomSignal) (k : ℕ) : ℂ :=
  (g.mag : ℂ) * cis (g.phase + g.s * (2 * Real.pi * g.v * (k : ℝ) / (g.N : ℝ)))

/-- One DIF butterfly stage on a `GeomSignal`, returning `(evenBranch, oddBranch)`
    with real magnitudes (`√2 * cos` / `√2 * sin`) and explicit global phases. -/
def difStage (g : GeomSignal) : GeomSignal × GeomSignal :=
  let halfAngle : ℝ := Real.pi * g.v / 2
  let evenSig : GeomSignal :=
    { N     := g.N / 2
      v     := g.v / 2
      s     := g.s
      mag   := g.mag * Real.sqrt 2 * Real.cos halfAngle
      phase := g.phase + g.s * halfAngle }
  let oddSig : GeomSignal :=
    { N     := g.N / 2
      v     := (g.v - 1) / 2
      s     := g.s
      mag   := g.mag * Real.sqrt 2 * Real.sin halfAngle
      phase := g.phase - g.s * (Real.pi / 2) + g.s * halfAngle }
  (evenSig, oddSig)

/-- Select a single DIF branch from `difStage`. -/
def difGeomStep (p : StageParity) (g : GeomSignal) : GeomSignal :=
  match p with
  | .even => (difStage g).1
  | .odd  => (difStage g).2

/-- Fold `difGeomStep` across a list of stage parities (first element is stage 0). -/
def difCascade : List StageParity → GeomSignal → GeomSignal
  | [],      g => g
  | p :: ps, g => difCascade ps (difGeomStep p g)

/-- All parity paths of length `m`, ordered from the all-even path to the all-odd path. -/
def parityPaths : ℕ → List (List StageParity)
  | 0     => [[]]
  | m + 1 => (parityPaths m).flatMap fun p => [p ++ [.even], p ++ [.odd]]

/-- Sum of squared magnitudes across a list of parity paths. -/
def cascadeMagSqSum (paths : List (List StageParity)) (g : GeomSignal) : ℝ :=
  (paths.map fun path => (difCascade path g).mag ^ 2).sum

/-- Sum of the branch bits (`popcount`) along an LSB-first parity path. -/
def bitSum : List StageParity → Nat
  | []      => 0
  | p :: ps => p.bit + bitSum ps

/-- Single-stage phase update extracted directly from `difStage`:
    - `.even` (`bit = 0`): `phase + s * (π * v / 2)`
    - `.odd`  (`bit = 1`): `phase - s * (π / 2) + s * (π * v / 2)` -/
def stepPhase (s phase v : ℝ) (p : StageParity) : ℝ :=
  phase + s * (Real.pi / 2) * (v - (p.bit : ℝ))

/-- Apply `m` consecutive DIF stage phase updates along an LSB-first path `ps`. -/
def difPhase (s phase v : ℝ) : List StageParity → ℝ
  | []      => phase
  | p :: ps => difPhase s (stepPhase s phase v p) (stepPosParity v p) ps

/-! ### Line-Lattice Signal (`LatticeSignal`) -/

/-- A discrete line-lattice signal of length `N`, represented as a function
    mapping each sample index `k` to `(pos, weight)` on the real line. -/
structure LatticeSignal where
  N       : ℕ
  samples : ℕ → ℝ × ℝ

namespace LatticeSignal

/-- Position `t_k` at index `k`. -/
def pos (s : LatticeSignal) (k : ℕ) : ℝ :=
  (s.samples k).1

/-- Weight `w_k` (amplitude/envelope) at index `k`. -/
def weight (s : LatticeSignal) (k : ℕ) : ℝ :=
  (s.samples k).2

/-- Shift all lattice positions rigidly by `Δ` (origin/phase translation on the line). -/
def shiftPos (s : LatticeSignal) (Δ : ℝ) : LatticeSignal where
  N       := s.N
  samples := fun k => (s.pos k + Δ, s.weight k)

/-- Rescale all lattice positions by `α` (zooming the ruler without changing weights). -/
def scalePos (s : LatticeSignal) (α : ℝ) : LatticeSignal where
  N       := s.N
  samples := fun k => (α * s.pos k, s.weight k)

/-- Scale all weights by `c` (envelope/leakage factor). -/
def scaleWeight (s : LatticeSignal) (c : ℝ) : LatticeSignal where
  N       := s.N
  samples := fun k => (s.pos k, c * s.weight k)

/-- Project a `GeomSignal` onto the real line lattice `t_k = phase + s * (2π v k / N)`
    with real magnitude `mag` as the weight. -/
def fromGeom (g : GeomSignal) : LatticeSignal where
  N       := g.N
  samples := fun k =>
    (g.phase + g.s * (2 * Real.pi * g.v * (k : ℝ) / (g.N : ℝ)), g.mag)

/-- One DIF-style lattice step: halve the window length, peel `v` to `v / 2` or
    `(v - 1) / 2` on the positions (via `stepPosParity`), and apply the `cos`/`sin`
    envelope weight from `stageWeight`. -/
def difLatticeStage (v : ℝ) (s : LatticeSignal) :
    LatticeSignal × LatticeSignal :=
  let evenSig : LatticeSignal :=
    { N       := s.N / 2
      samples := fun k =>
        (stepPosParity (s.pos k) .even, s.weight k * stageWeight v .even) }
  let oddSig : LatticeSignal :=
    { N       := s.N / 2
      samples := fun k =>
        (stepPosParity (s.pos k) .odd, s.weight k * stageWeight v .odd) }
  (evenSig, oddSig)

end LatticeSignal

end

end InductiveFourier
