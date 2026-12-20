import ArrayMoments
import TensorCoordinates
import CenteredMoments

open scoped ENNReal BigOperators TensorProduct lp

namespace TwoBE2

private theorem weighted_tensor_coordinates_eq {ι : Type*} (s : Finset ι) (coef : ι → ℂ)
    (left right : ι → CoordinateL2) (w : ℝ) :
    (∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal
      (w * ‖∑ r ∈ s, coef r * left r p * right r q‖ ^ 2)) =
      ENNReal.ofReal (w * ‖∑ r ∈ s, coef r • (left r ⊗ₜ[ℂ] right r)‖ ^ 2) := by
  simp only [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.tsum_mul_left,
    tensor_coordinates_iterated_norm_square s coef left right]

/-- The first dark moment in the normalization of the centered tensor expansion. -/
theorem darkMean_eq_firstCenteredTensor (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) (α : ℂ)
    (u v : ℕ → CoordinateL2) (hu : ∀ i n, u i n = state i n)
    (hv : ∀ i n, v i n = centeredAnnihilate α (state i) n) :
    darkMean weight state =
      ∑' copies : ℕ × ℕ, ENNReal.ofReal (weight copies.1 * weight copies.2 *
        ‖firstCenteredTensor u v copies.1 copies.2‖ ^ 2) := by
  rw [darkMean_eq_inputArrayNormSq weight state α]
  unfold averagedOutputNormSq
  apply tsum_congr
  intro copies
  let left : Fin 2 → CoordinateL2 := ![v copies.1, u copies.1]
  let right : Fin 2 → CoordinateL2 := ![u copies.2, v copies.2]
  let coef : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]
  have hArray (p q : ℕ) :
      firstCenteredArray α (state copies.1) (state copies.2) p q =
        ∑ r : Fin 2, coef r * left r p * right r q := by
    simp only [firstCenteredArray, Fin.sum_univ_two, left, right, coef, Matrix.cons_val_zero,
      Matrix.cons_val_one, hu, hv]
    ring
  have hTensor :
      (∑ r : Fin 2, coef r • (left r ⊗ₜ[ℂ] right r)) =
        firstCenteredTensor u v copies.1 copies.2 := by
    simp only [Fin.sum_univ_two, left, right, coef, Matrix.cons_val_zero, Matrix.cons_val_one,
      firstCenteredTensor, one_div, Complex.ofReal_inv, sub_eq_add_neg, smul_add, smul_neg]
    congr 1
    exact neg_smul ((Real.sqrt 2 : ℂ)⁻¹) (u copies.1 ⊗ₜ[ℂ] v copies.2)
  simp only [hArray]
  rw [weighted_tensor_coordinates_eq Finset.univ coef left right, hTensor]

/-- The second dark factorial moment in the normalization of the centered tensor expansion. -/
theorem darkFactorialMoment_eq_secondCenteredTensor (weight : ℕ → ℝ)
    (state : ℕ → ℕ → ℂ) (α : ℂ)
    (u v z : ℕ → CoordinateL2) (hu : ∀ i n, u i n = state i n)
    (hv : ∀ i n, v i n = centeredAnnihilate α (state i) n)
    (hz : ∀ i n, z i n = centeredAnnihilate α (centeredAnnihilate α (state i)) n) :
    darkFactorialMoment weight state =
      ∑' copies : ℕ × ℕ, ENNReal.ofReal (weight copies.1 * weight copies.2 *
        ‖secondCenteredTensor u v z copies.1 copies.2‖ ^ 2) := by
  rw [darkFactorialMoment_eq_inputArrayNormSq weight state α]
  unfold averagedOutputNormSq
  apply tsum_congr
  intro copies
  let left : Fin 3 → CoordinateL2 := ![z copies.1, v copies.1, u copies.1]
  let right : Fin 3 → CoordinateL2 := ![u copies.2, v copies.2, z copies.2]
  let coef : Fin 3 → ℂ := ![(1 / 2 : ℂ), -1, 1 / 2]
  have hArray (p q : ℕ) :
      secondCenteredArray α (state copies.1) (state copies.2) p q =
        ∑ r : Fin 3, coef r * left r p * right r q := by
    simp only [secondCenteredArray, Fin.sum_univ_three, left, right, coef, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hu, hv, hz]
    ring
  have hTensor :
      (∑ r : Fin 3, coef r • (left r ⊗ₜ[ℂ] right r)) =
        secondCenteredTensor u v z copies.1 copies.2 := by
    simp only [Fin.sum_univ_three, left, right, coef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, secondCenteredTensor,
      sub_eq_add_neg, add_assoc]
    congr 1
    congr 1
    exact neg_one_smul ℂ (v copies.1 ⊗ₜ[ℂ] v copies.2)
  simp only [hArray]
  rw [weighted_tensor_coordinates_eq Finset.univ coef left right, hTensor]

end TwoBE2
