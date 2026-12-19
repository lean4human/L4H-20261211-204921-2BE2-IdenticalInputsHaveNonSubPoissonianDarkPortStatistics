import Mathlib

open Filter
open scoped ENNReal Topology BigOperators

namespace TwoBE2

private theorem square_tendsto {α : Type*} {l : Filter α} {f : α → ℝ≥0∞} {a : ℝ≥0∞}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun k => f k ^ 2) l (𝓝 (a ^ 2)) := by
  have h : a ≠ 0 ∨ a ≠ ∞ := by
    by_cases hz : a = 0
    · simp [hz]
    · exact Or.inl hz
  simpa only [pow_two] using ENNReal.Tendsto.mul hf h hf h

/-- If a bound holds for the full weighted sums of the approximants, it passes to their
pointwise limit in the extended nonnegative reals. -/
theorem square_tsum_le_of_pointwise_limit {I : Type*} (a : I → ℝ≥0∞)
    (approximation : ℕ → I → ℝ≥0∞) (B : ℝ≥0∞)
    (hlim : ∀ i, Tendsto (fun k => approximation k i) atTop (𝓝 (a i)))
    (hbound : ∀ k, (∑' i, approximation k i)^2 ≤ B) :
    (∑' i, a i)^2 ≤ B := by
  classical
  have finite_bound (s : Finset I) : (∑ i ∈ s, a i)^2 ≤ B := by
    have sum_limit : Tendsto (fun k => ∑ i ∈ s, approximation k i) atTop
        (𝓝 (∑ i ∈ s, a i)) := tendsto_finsetSum s (fun i _ => hlim i)
    apply le_of_tendsto' (square_tendsto sum_limit)
    intro k
    exact (pow_le_pow_left' (ENNReal.sum_le_tsum s) 2).trans (hbound k)
  apply le_of_tendsto' (square_tendsto ENNReal.summable.hasSum)
  exact finite_bound

/-- Radial attenuation with an arbitrary mode-number map. Both sums may be infinite. -/
theorem remove_radial_attenuation {I : Type*} (meanTerm factTerm : I → ℝ≥0∞)
    (degree : I → ℕ) (s : ℕ → ℝ) (hs : ∀ k, 0 ≤ s k ∧ s k ≤ 1)
    (hlim : Tendsto s atTop (𝓝 1))
    (hfinite : ∀ k,
      (∑' i, ENNReal.ofReal (s k ^ (2 * degree i)) * meanTerm i)^2 ≤
        ∑' i, ENNReal.ofReal (s k ^ (2 * degree i)) * factTerm i) :
    (∑' i, meanTerm i)^2 ≤ ∑' i, factTerm i := by
  refine square_tsum_le_of_pointwise_limit meanTerm
    (fun k i => ENNReal.ofReal (s k ^ (2 * degree i)) * meanTerm i)
    (∑' i, factTerm i) (fun i => ?_) (fun k => ?_)
  · have limit_pow : Tendsto (fun k => s k ^ (2 * degree i)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [one_pow] using hlim.pow (2 * degree i)
    have limit_ofReal : Tendsto (fun k => ENNReal.ofReal (s k ^ (2 * degree i))) atTop
        (𝓝 1) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal limit_pow
    simpa only [one_mul] using ENNReal.Tendsto.mul limit_ofReal (by simp)
      (tendsto_const_nhds (x := meanTerm i)) (by simp)
  · apply (hfinite k).trans
    apply ENNReal.tsum_le_tsum
    intro i
    have h₁ : s k ^ (2 * degree i) ≤ 1 :=
      pow_le_one₀ (hs k).1 (hs k).2
    calc
      _ ≤ (ENNReal.ofReal (1 : ℝ)) * factTerm i :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h₁) zero_le
      _ = _ := by simp

/-- The frozen probabilities sum over the two copies and the light occupation. -/
theorem weighted_sum_dark_probability (mass : (ℕ × ℕ) → ℕ → ℕ → ℝ≥0∞)
    (weightDark : ℕ → ℝ≥0∞) :
    (∑' dark : ℕ, weightDark dark * ∑' copies : ℕ × ℕ, ∑' light : ℕ,
      mass copies light dark) =
    ∑' x : ℕ × (ℕ × ℕ) × ℕ, weightDark x.1 * mass x.2.1 x.2.2 x.1 := by
  rw [ENNReal.tsum_prod' (f := fun x : ℕ × (ℕ × ℕ) × ℕ =>
    weightDark x.1 * mass x.2.1 x.2.2 x.1)]
  apply tsum_congr
  intro dark
  rw [ENNReal.tsum_prod' (f := fun x : (ℕ × ℕ) × ℕ =>
    weightDark dark * mass x.1 x.2 dark), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro copies
  rw [ENNReal.tsum_mul_left]

noncomputable def radialSequence (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)

theorem radialSequence_bounds (k : ℕ) : 0 < radialSequence k ∧ radialSequence k < 1 := by
  have hk : (1 : ℝ) < (k : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr hk
  unfold radialSequence
  exact ⟨sub_pos.mpr hlt, sub_lt_self _ hpos⟩

theorem radialSequence_tendsto : Tendsto radialSequence atTop (𝓝 1) := by
  have reciprocal : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have shift := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [Nat.cast_add, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using shift
  unfold radialSequence
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub reciprocal

end TwoBE2
