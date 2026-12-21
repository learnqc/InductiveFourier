import InductiveFourier.Butterfly

/-!
# Full FFT as repeated butterfly stages

Each stage peels off the least-significant bit of the frequency `k = 2q + r`
(successive division by 2) and routes it to the most-significant position of
the output, so `F n k` ends up concentrated at the bit-reversed index of `k`.
-/

namespace InductiveFourier

noncomputable section

/-- Bit reversal of the low `n` bits of `k`: LSB first in, MSB first out. -/
def bitrev : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => k % 2 * 2 ^ n + bitrev n (k / 2)

lemma bitrev_lt (n k : Nat) : bitrev n k < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [bitrev]
  | succ n ih =>
    rw [bitrev, pow_succ]
    have := ih (k / 2)
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> omega

lemma bitrev_injective (n : Nat) {k k' : Nat} (hk : k < 2 ^ n) (hk' : k' < 2 ^ n)
    (h : bitrev n k = bitrev n k') : k = k' := by
  induction n generalizing k k' with
  | zero => simp at hk hk'; omega
  | succ n ih =>
    rw [pow_succ] at hk hk'
    simp only [bitrev] at h
    have h1 := bitrev_lt n (k / 2)
    have h2 := bitrev_lt n (k' / 2)
    have hr : k % 2 = k' % 2 := by
      rcases Nat.mod_two_eq_zero_or_one k with a | a <;>
        rcases Nat.mod_two_eq_zero_or_one k' with b | b <;> rw [a, b] at h <;> omega
    have hq : k / 2 = k' / 2 := ih (by omega) (by omega) (by rw [hr] at h; omega)
    omega

/-- Full FFT: one butterfly stage, then recurse on both halves. -/
def fft : (n : Nat) → Real → (Fin (2 ^ n) → Complex) → (Fin (2 ^ n) → Complex)
  | 0, _, x => x
  | n + 1, c, x =>
    concat (fft n c (butterflyStage n c x).1) (fft n c (butterflyStage n c x).2)

lemma butterflyStage_zero (n : Nat) (c : Real) : butterflyStage n c 0 = (0, 0) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp [butterflyStage, halves]

theorem fft_zero : ∀ (n : Nat) (c : Real), fft n c 0 = 0
  | 0, _ => rfl
  | n + 1, c => by
    simp only [fft, butterflyStage_zero, fft_zero n c]
    funext i; unfold concat; split <;> rfl

/-- The averaged FFT sends `F n k` to the indicator of `bitrev n k`. -/
theorem fft_F : ∀ (n k : Nat) (j : Fin (2 ^ n)),
    fft n (1 / 2) (F n k) j = if j.val = bitrev n k then 1 else 0
  | 0, k, j => by
    have h : j.val = 0 := by have := j.isLt; have : 2 ^ 0 = 1 := rfl; omega
    simp [fft, F, bitrev]
  | n + 1, k, j => by
    have hlt := bitrev_lt n (k / 2)
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hb : bitrev (n + 1) (2 * q) = bitrev n q := by
        simp only [bitrev]
        rw [show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]; simp
      have hq : 2 * q / 2 = q := by omega
      rw [hq] at hlt
      simp only [fft, butterfly_even_avg, fft_zero, hb]
      unfold concat
      split
      · rw [fft_F n q]
      · rw [ite_eq_right (by omega)]; rfl
    · have hb : bitrev (n + 1) (2 * q + 1) = 2 ^ n + bitrev n q := by
        simp only [bitrev]
        rw [show (2 * q + 1) % 2 = 1 by omega, show (2 * q + 1) / 2 = q by omega]; simp
      have hq : (2 * q + 1) / 2 = q := by omega
      rw [hq] at hlt
      simp only [fft, butterfly_odd_avg, fft_zero, hb]
      unfold concat
      split
      · rw [ite_eq_right (by omega)]; rfl
      · rw [fft_F n q]
        by_cases hj : j.val - 2 ^ n = bitrev n q
        · rw [ite_eq_left hj, ite_eq_left (by omega)]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]

/-- Orthogonality: distinct frequencies `k ≠ k' < 2^n` have disjoint FFT supports. -/
theorem fft_F_orthogonal (n k k' : Nat) (hk : k < 2 ^ n) (hk' : k' < 2 ^ n) (hne : k ≠ k')
    (j : Fin (2 ^ n)) : fft n (1 / 2) (F n k) j * fft n (1 / 2) (F n k') j = 0 := by
  rw [fft_F, fft_F]
  by_cases h1 : j.val = bitrev n k
  · have : j.val ≠ bitrev n k' := fun h2 =>
      hne (bitrev_injective n hk hk' (h1 ▸ h2))
    simp [this]
  · simp [h1]

end

end InductiveFourier
