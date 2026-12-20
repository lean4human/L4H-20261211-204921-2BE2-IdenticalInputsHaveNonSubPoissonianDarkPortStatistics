import FilteredInput

open scoped ENNReal BigOperators

namespace TwoBE2

noncomputable section

theorem rawMass_scaleWeight (m : ℝ) (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ)
    (p : ℕ × ℕ) (light dark : ℕ) :
    rawMass (fun i => m * w i) u p light dark =
      ENNReal.ofReal (m^2) * rawMass w u p light dark := by
  unfold rawMass
  rw [← ENNReal.ofReal_mul (sq_nonneg m)]
  congr 1
  ring

theorem darkProbability_scaleWeight (m : ℝ)
    (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ) (dark : ℕ) :
    darkProbability (fun i => m * w i) u dark =
      ENNReal.ofReal (m^2) * darkProbability w u dark := by
  simp only [darkProbability, rawMass_scaleWeight m, ENNReal.tsum_mul_left]

theorem darkMean_scaleWeight (m : ℝ) (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ) :
    darkMean (fun i => m * w i) u = ENNReal.ofReal (m^2) * darkMean w u := by
  unfold darkMean
  simp_rw [darkProbability_scaleWeight m, mul_left_comm (_ : ℝ≥0∞) (ENNReal.ofReal (m^2))]
  exact ENNReal.tsum_mul_left

theorem darkFactorialMoment_scaleWeight (m : ℝ)
    (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ) :
    darkFactorialMoment (fun i => m * w i) u =
      ENNReal.ofReal (m^2) * darkFactorialMoment w u := by
  unfold darkFactorialMoment
  simp_rw [darkProbability_scaleWeight m, mul_left_comm (_ : ℝ≥0∞) (ENNReal.ofReal (m^2))]
  exact ENNReal.tsum_mul_left

theorem dark_moments_scale_weight_down (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ)
    (h : darkMean w u ^ 2 ≤ darkFactorialMoment w u) :
    darkMean (fun i => m * w i) u ^ 2 ≤ darkFactorialMoment (fun i => m * w i) u := by
  rw [darkMean_scaleWeight m, darkFactorialMoment_scaleWeight m, mul_pow]
  have h₁ : ENNReal.ofReal (m^2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hm hm')
  have h₂ : ENNReal.ofReal (m^2) ^ 2 ≤ ENNReal.ofReal (m^2) := by
    rw [pow_two]
    exact (mul_le_mul_of_nonneg_left h₁ zero_le).trans_eq (mul_one _)
  exact mul_le_mul h₂ h zero_le zero_le

theorem dark_moments_of_normalized_weight (m : ℝ) (hm : 0 < m) (hm' : m ≤ 1)
    (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ)
    (h : darkMean (fun i => w i / m) u ^ 2 ≤ darkFactorialMoment (fun i => w i / m) u) :
    darkMean w u ^ 2 ≤ darkFactorialMoment w u := by
  have w_identity : (fun i => m * (w i / m)) = w := by
    funext i
    field_simp
  simpa only [w_identity] using dark_moments_scale_weight_down m hm.le hm' (fun i => w i / m) u h

end

end TwoBE2
