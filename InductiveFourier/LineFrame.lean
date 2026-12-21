import InductiveFourier.Binary

/-!
# Unwrapped line frame and decoupled real stage weights

Separates the purely real dyadic line state (`pos`, `dir : SignDir`, and `parity : StageParity`)
and its real-valued cosine/sine stage weights from complex `cis` phase bookkeeping.
-/

namespace InductiveFourier

noncomputable section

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

/-- Unwrapped line state at stage `n`:
    - `pos`: normalized/centered coordinate on the line (e.g., `v - k` or dyadic remainder)
    - `dir`: traversal sign along the line
    - `parity`: accumulated dyadic branch parity across stages -/
structure LineFrame (n : Nat) where
  pos    : ℝ
  dir    : SignDir := .pos
  parity : Fin (2 ^ n) → StageParity

/-- Purely real/line dyadic step: halves the stride scale and shifts by the chosen parity bit. -/
def stepPos (v : ℝ) (parityBit : Nat) : ℝ :=
  (v - (parityBit : ℝ)) / 2

/-- Inductive refinement of a frame from `n` to `n + 1` (DIT/construction direction). -/
def refineFrame {n : Nat}
    (f : LineFrame n)
    (nextPos : ℝ)
    (nextDir : SignDir)
    (branch : StageParity) : LineFrame (n + 1) where
  pos    := nextPos
  dir    := nextDir
  parity := fun idx =>
    if h : idx.val < 2 ^ n then f.parity ⟨idx.val, h⟩ else branch

/-- Peeling/deconstruction step (DIF/adjoint direction): extracts one parity bit and
    advances the line position without touching `dir` unless explicitly reversed. -/
def peelLineStep (v : ℝ) (b : StageParity) : ℝ × StageParity :=
  (stepPos v b.bit, b)

/-- Real-valued cosine stage weight decoupled from complex `cis` bookkeeping. -/
def cosWeight (v : ℝ) (stage : Nat) : ℝ :=
  Real.cos (Real.pi * v / (2 ^ (stage + 1 : Nat)))

/-- Real-valued sine stage weight decoupled from complex `cis` bookkeeping. -/
def sinWeight (v : ℝ) (stage : Nat) : ℝ :=
  Real.sin (Real.pi * v / (2 ^ (stage + 1 : Nat)))

/-- Magnitude squared depends only on `pos` and the parity schedule, independent of `SignDir`. -/
theorem weight_sq_inv_dir (v : ℝ) (stage : Nat) :
    (cosWeight v stage) ^ 2 + (sinWeight v stage) ^ 2 = 1 := by
  simpa [cosWeight, sinWeight] using Real.cos_sq_add_sin_sq (Real.pi * v / (2 ^ (stage + 1 : Nat)))

end

end InductiveFourier
