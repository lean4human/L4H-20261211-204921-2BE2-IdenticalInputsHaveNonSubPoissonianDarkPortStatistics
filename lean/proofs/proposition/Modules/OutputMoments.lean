import ProbabilityReduction

open scoped ENNReal BigOperators

namespace TwoBE2

noncomputable section

/-- The sum of the squared amplitudes, averaged over the two independent copies. -/
def averagedOutputNormSq (weight : ℕ → ℝ) (amplitude : (ℕ × ℕ) → ℕ → ℕ → ℂ) : ℝ≥0∞ :=
  ∑' copies : ℕ × ℕ, ∑' light : ℕ, ∑' dark : ℕ,
    ENNReal.ofReal (weight copies.1 * weight copies.2 * ‖amplitude copies light dark‖ ^ 2)

private theorem sum_dark_probability_by_copies (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ)
    (multiplier : ℕ → ℝ≥0∞) :
    (∑' dark : ℕ, multiplier dark * darkProbability weight state dark) =
      ∑' copies : ℕ × ℕ, ∑' light : ℕ, ∑' dark : ℕ,
        multiplier dark * rawMass weight state copies light dark := by
  simp only [darkProbability, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro copies
  exact ENNReal.tsum_comm

private theorem ofReal_weighted_scaled_norm_sq (w r : ℝ) (z : ℂ) (hr : 0 ≤ r) :
    ENNReal.ofReal (w * ‖(r : ℂ) * z‖ ^ 2) =
      ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (w * ‖z‖ ^ 2) := by
  rw [norm_mul, Complex.norm_of_nonneg hr, mul_pow, ← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  ring

private theorem mean_factor (d : ℕ) :
    ENNReal.ofReal ((Real.sqrt (d + 1 : ℝ)) ^ 2) = ((d + 1 : ℕ) : ℝ≥0∞) := by
  rw [Real.sq_sqrt (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast]

private theorem factorial_factor (d : ℕ) :
    ENNReal.ofReal ((Real.sqrt (d + 1 : ℝ) * Real.sqrt ((d + 1 : ℕ) + 1 : ℝ)) ^ 2) =
      ((d + 1 + 1 : ℕ) : ℝ≥0∞) * ((d + 1 : ℕ) : ℝ≥0∞) := by
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity), mul_comm, ← Nat.cast_add_one,
    ENNReal.ofReal_natCast, ← Nat.cast_add_one, ENNReal.ofReal_natCast]

/-- The dark mean is the averaged square of the once-lowered output. -/
theorem darkMean_eq_outputNormSq (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) :
    darkMean weight state =
      averagedOutputNormSq weight (fun copies light dark =>
        (Real.sqrt (dark + 1 : ℝ) : ℂ) *
          outputAmplitude (state copies.1) (state copies.2) light (dark + 1)) := by
  rw [darkMean, sum_dark_probability_by_copies]
  unfold averagedOutputNormSq
  apply tsum_congr
  intro copies
  apply tsum_congr
  intro light
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  apply tsum_congr
  intro dark
  rw [ofReal_weighted_scaled_norm_sq _ _ _ (Real.sqrt_nonneg _), mean_factor]
  rfl

/-- The second dark factorial moment is the averaged square of the twice-lowered output. -/
theorem darkFactorialMoment_eq_outputNormSq (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) :
    darkFactorialMoment weight state =
      averagedOutputNormSq weight (fun copies light dark =>
        (Real.sqrt (dark + 1 : ℝ) : ℂ) * (Real.sqrt ((dark + 1 : ℕ) + 1 : ℝ) : ℂ) *
          outputAmplitude (state copies.1) (state copies.2) light (dark + 1 + 1)) := by
  rw [darkFactorialMoment, sum_dark_probability_by_copies]
  unfold averagedOutputNormSq
  apply tsum_congr
  intro copies
  apply tsum_congr
  intro light
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [zero_add, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul]
  apply tsum_congr
  intro dark
  rw [← Complex.ofReal_mul, ofReal_weighted_scaled_norm_sq _ _ _ (by positivity),
    factorial_factor, Nat.add_sub_cancel]
  rfl

theorem darkMean_eq_centeredOutputNormSq (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) (α : ℂ) :
    darkMean weight state =
      averagedOutputNormSq weight (fun copies light dark =>
        (outputAmplitude (centeredAnnihilate α (state copies.1)) (state copies.2) light dark -
          outputAmplitude (state copies.1) (centeredAnnihilate α (state copies.2)) light dark) /
          (Real.sqrt 2 : ℂ)) := by
  rw [darkMean_eq_outputNormSq]
  simp only [outputAmplitude_dark_centered α]

theorem darkFactorialMoment_eq_centeredOutputNormSq (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ)
    (α : ℂ) :
    darkFactorialMoment weight state =
      averagedOutputNormSq weight (fun copies light dark =>
        (outputAmplitude (centeredAnnihilate α (centeredAnnihilate α (state copies.1)))
          (state copies.2) light dark -
          2 * outputAmplitude (centeredAnnihilate α (state copies.1))
            (centeredAnnihilate α (state copies.2)) light dark +
          outputAmplitude (state copies.1)
            (centeredAnnihilate α (centeredAnnihilate α (state copies.2))) light dark) / 2) := by
  rw [darkFactorialMoment_eq_outputNormSq]
  simp only [outputAmplitude_dark_centered_twice α]

end

end TwoBE2
