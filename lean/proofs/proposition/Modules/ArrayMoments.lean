import CenteredOutputArrays
import SectorSums

open scoped ENNReal BigOperators

namespace TwoBE2

theorem averagedTransformNormSq_eq_input (weight : ℕ → ℝ)
    (z : (ℕ × ℕ) → ℕ → ℕ → ℂ) :
    averagedOutputNormSq weight (fun copies => transformBeamArray (z copies)) =
      averagedOutputNormSq weight z := by
  unfold averagedOutputNormSq
  apply tsum_congr
  intro copies
  simp only [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm (f := fun light dark =>
    ENNReal.ofReal (‖transformBeamArray (z copies) light dark‖ ^ 2))]
  exact beamTransform_iterated_norm_square (fun p => z copies p.1 p.2)

theorem darkMean_eq_inputArrayNormSq (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) (α : ℂ) :
    darkMean weight state =
      averagedOutputNormSq weight
        (fun copies => firstCenteredArray α (state copies.1) (state copies.2)) := by
  rw [darkMean_eq_transformedCenteredArray weight state α, averagedTransformNormSq_eq_input]

theorem darkFactorialMoment_eq_inputArrayNormSq (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ)
    (α : ℂ) :
    darkFactorialMoment weight state =
      averagedOutputNormSq weight
        (fun copies => secondCenteredArray α (state copies.1) (state copies.2)) := by
  rw [darkFactorialMoment_eq_transformedCenteredArray weight state α,
    averagedTransformNormSq_eq_input]

end TwoBE2
