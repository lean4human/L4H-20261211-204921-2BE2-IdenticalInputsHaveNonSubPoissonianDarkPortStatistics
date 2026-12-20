import Krawtchouk

open Matrix
open scoped BigOperators

namespace BeamIsometry

/-- Literal coefficient of the frozen target, before specialization to a sector. -/
noncomputable def beamCoefficient (light dark firstInput secondInput : ℕ) : ℝ :=
  (Real.sqrt
    (((Nat.factorial light:ℝ)*(Nat.factorial dark:ℝ)) /
      ((Nat.factorial firstInput:ℝ)*(Nat.factorial secondInput:ℝ))) /
      (Real.sqrt 2)^(light+dark)) *
    (∑ j ∈ Finset.range (dark+1),
      (-1:ℝ)^(dark-j)*(Nat.choose firstInput j:ℝ)*
        (Nat.choose secondInput (dark-j):ℝ))

/-- Rows are dark occupation and columns are first input occupation. -/
noncomputable def sectorMatrix (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  fun dark first => beamCoefficient (N-dark.val) dark.val first.val (N-first.val)

theorem factorial_ratio_binomial (N p d : ℕ) (hp : p ≤ N) (hd : d ≤ N) :
    ((Nat.factorial (N-d):ℝ)*(Nat.factorial d:ℝ)) /
      ((Nat.factorial p:ℝ)*(Nat.factorial (N-p):ℝ)) =
      (N.choose p:ℝ)/(N.choose d:ℝ) := by
  have hf (n : ℕ) : (Nat.factorial n:ℝ) ≠ 0 := by positivity
  rw [Nat.cast_choose ℝ hp,Nat.cast_choose ℝ hd]
  field_simp [hf]

noncomputable def rowScale (N d : ℕ) : ℝ :=
  (Real.sqrt (N.choose d:ℝ)*(Real.sqrt 2)^N)⁻¹

theorem sector_entry (N : ℕ) (d p : Fin (N+1)) :
    sectorMatrix N d p =
      rowScale N d.val * Real.sqrt (N.choose p.val:ℝ) * kernel N p.val d.val := by
  have hd : d.val ≤ N := by omega
  have hp : p.val ≤ N := by omega
  have hs : N-d.val+d.val=N := Nat.sub_add_cancel hd
  unfold sectorMatrix beamCoefficient
  rw [factorial_ratio_binomial N p.val d.val hp hd,hs,Real.sqrt_div (by positivity)]
  unfold kernel rowScale
  ring

theorem rowScale_normalization (N d : ℕ) (hd : d ≤ N) :
    rowScale N d * rowScale N d * ((2:ℝ)^N*(N.choose d:ℝ)) = 1 := by
  have hchoose : 0 < (N.choose d:ℝ) := by exact_mod_cast Nat.choose_pos hd
  have hn : 0 < Real.sqrt (N.choose d:ℝ)*(Real.sqrt 2)^N := by positivity
  have htwo : ((Real.sqrt 2)^N)^2=(2:ℝ)^N := by
    rw [← pow_mul,Nat.mul_comm N 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hnorm : (Real.sqrt (N.choose d:ℝ)*(Real.sqrt 2)^N)^2 =
      (2:ℝ)^N*(N.choose d:ℝ) := by
    rw [mul_pow,Real.sq_sqrt hchoose.le,htwo,mul_comm]
  unfold rowScale
  rw [← hnorm,pow_two,← mul_inv]
  exact inv_mul_cancel₀ (mul_ne_zero hn.ne' hn.ne')

theorem sector_row_gram (N : ℕ) :
    sectorMatrix N * (sectorMatrix N)ᵀ = 1 := by
  ext d e
  rw [Matrix.mul_apply]
  have hterm (p : Fin (N+1)) :
      sectorMatrix N d p * (sectorMatrix N)ᵀ p e =
      (rowScale N d.val*rowScale N e.val) *
        ((N.choose p.val:ℝ)*kernel N p.val d.val*kernel N p.val e.val) := by
    rw [Matrix.transpose_apply,sector_entry,sector_entry]
    have hsq := Real.sq_sqrt (show 0 ≤ (N.choose p.val:ℝ) by positivity)
    linear_combination (rowScale N d.val * rowScale N e.val *
      kernel N p.val d.val * kernel N p.val e.val)*hsq
  simp_rw [hterm]
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun p : ℕ =>
    (N.choose p:ℝ)*kernel N p d.val*kernel N p e.val),weighted_orthogonality]
  by_cases hde : d=e
  · subst e
    simp only [ite_true,Matrix.one_apply_eq]
    exact rowScale_normalization N d.val (by omega)
  · have hv : d.val≠e.val := fun h => hde (Fin.ext h)
    simp [hv,hde]

theorem sector_column_gram (N : ℕ) :
    (sectorMatrix N)ᵀ * sectorMatrix N = 1 :=
  mul_eq_one_comm.mp (sector_row_gram N)

/-- The real beam matrix on complex input amplitudes. -/
noncomputable def complexSector (N : ℕ) :
    Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  (sectorMatrix N).map (Complex.ofRealHom : ℝ →+* ℂ)

theorem complexSector_entry (N : ℕ) (d p : Fin (N+1)) :
    complexSector N d p =
      Complex.ofReal (beamCoefficient (N-d.val) d.val p.val (N-p.val)) := rfl

theorem complexSector_star (N : ℕ) :
    (complexSector N)ᴴ = ((sectorMatrix N)ᵀ).map (Complex.ofRealHom : ℝ →+* ℂ) := by
  ext i j
  simp [complexSector,Matrix.conjTranspose_apply]

theorem complexSector_unitary (N : ℕ) :
    (complexSector N)ᴴ*complexSector N=1 ∧
      complexSector N*(complexSector N)ᴴ=1 := by
  constructor
  · rw [complexSector_star,complexSector,← Matrix.map_mul,sector_column_gram]
    simp
  · rw [complexSector_star,complexSector,← Matrix.map_mul,sector_row_gram]
    simp

/-- The complex amplitudes preserve their finite norm square in each sector. -/
theorem complexSector_norm_square (N : ℕ) (z : Fin (N+1) → ℂ) :
    (∑ d, ‖(complexSector N *ᵥ z) d‖^2) = ∑ p, ‖z p‖^2 := by
  have h : star (complexSector N *ᵥ z) ⬝ᵥ (complexSector N *ᵥ z) =
      star z ⬝ᵥ z := by
    rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
      (complexSector_unitary N).1,Matrix.one_mulVec]
  have he (v : Fin (N+1) → ℂ) :
      (star v ⬝ᵥ v).re = ∑ i, ‖v i‖^2 := by
    simp [dotProduct,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]
  exact (he _).symm.trans ((congrArg Complex.re h).trans (he z))

/-- Literal finite-range identity used by the frozen output-amplitude formula. -/
theorem beam_sector_product_norm_square (N : ℕ) (a b : ℕ → ℂ) :
    (∑ d ∈ Finset.range (N+1),
      ‖∑ p ∈ Finset.range (N+1),
        Complex.ofReal (beamCoefficient (N-d) d p (N-p))*a p*b (N-p)‖^2) =
      ∑ p ∈ Finset.range (N+1), ‖a p*b (N-p)‖^2 := by
  have h := complexSector_norm_square N (fun p => a p.val*b (N-p.val))
  have hrow (d : Fin (N+1)) :
      (complexSector N *ᵥ (fun p => a p.val*b (N-p.val))) d =
        ∑ p ∈ Finset.range (N+1),
          Complex.ofReal (beamCoefficient (N-d.val) d.val p (N-p))*a p*b (N-p) := by
    simp only [Matrix.mulVec,dotProduct,complexSector_entry,← mul_assoc]
    exact Fin.sum_univ_eq_sum_range (fun p : ℕ =>
      Complex.ofReal (beamCoefficient (N-d.val) d.val p (N-p))*a p*b (N-p)) (N+1)
  simp_rw [hrow] at h
  rw [Fin.sum_univ_eq_sum_range (fun d : ℕ =>
      ‖∑ p ∈ Finset.range (N+1),
        Complex.ofReal (beamCoefficient (N-d) d p (N-p))*a p*b (N-p)‖^2),
    Fin.sum_univ_eq_sum_range (fun p : ℕ => ‖a p*b (N-p)‖^2)] at h
  exact h


end BeamIsometry
