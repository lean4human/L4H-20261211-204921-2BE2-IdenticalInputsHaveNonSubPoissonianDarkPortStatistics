import SectorSums

open scoped TensorProduct BigOperators ENNReal lp

namespace TwoBE2

noncomputable abbrev CoordinateL2 := lp (fun _ : ℕ => ℂ) 2

private theorem scalar_inner_star_mul (x y : ℂ) :
    inner ℂ x y = star x*y := by
  simpa only [starRingEnd_apply] using RCLike.inner_apply' x y

/-- Absolute summability of the coordinate inner products of l2 sequences. -/
theorem coordinate_inner_summable_norm (x y : CoordinateL2) :
    Summable (fun n => ‖inner ℂ (x n) (y n)‖) := by
  have h := lp.summable_mul (p := (2:ℝ≥0∞)) (q := (2:ℝ≥0∞))
    (by rw [Real.holderConjugate_iff]; norm_num) x y
  refine h.congr ?_
  intro n
  rw [scalar_inner_star_mul,norm_mul,norm_star]
private theorem hasSum_abs_product {f g : ℕ → ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y)
    (hfn : Summable (fun n => ‖f n‖)) (hgn : Summable (fun n => ‖g n‖)) :
    HasSum (fun pq : ℕ × ℕ => f pq.1*g pq.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm hfn hgn)

private theorem hasSum_coordinate_inner_product (x y u v : CoordinateL2) :
    HasSum (fun pq : ℕ × ℕ => inner ℂ (x pq.1) (y pq.1)*inner ℂ (u pq.2) (v pq.2))
      (inner ℂ x y * inner ℂ u v) := by
  let f : ℕ → ℂ := fun n => inner ℂ (x n) (y n)
  let g : ℕ → ℂ := fun n => inner ℂ (u n) (v n)
  have hf : HasSum f (inner ℂ x y) := lp.hasSum_inner (𝕜:=ℂ) (G:=fun _ : ℕ => ℂ) x y
  have hg : HasSum g (inner ℂ u v) := lp.hasSum_inner (𝕜:=ℂ) (G:=fun _ : ℕ => ℂ) u v
  have hfn : Summable (fun n => ‖f n‖) := coordinate_inner_summable_norm x y
  have hgn : Summable (fun n => ‖g n‖) := coordinate_inner_summable_norm u v
  exact hasSum_abs_product (f:=f) (g:=g) hf hg hfn hgn


/-- The finite Gram expansion of the algebraic tensor norm. -/
theorem tensor_norm_square_gram {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a b : ι → CoordinateL2) :
    ‖∑ r ∈ s, c r • (a r ⊗ₜ[ℂ] b r)‖^2 =
      (∑ r ∈ s, ∑ t ∈ s, star (c r)*c t*
        (inner ℂ (a r) (a t)*inner ℂ (b r) (b t))).re := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  apply congrArg Complex.re
  rw [sum_inner]
  simp only [inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  rw [inner_smul_left (𝕜:=ℂ) (a r ⊗ₜ[ℂ] b r)
    (c t • (a t ⊗ₜ[ℂ] b t)) (c r),
    inner_smul_right (𝕜:=ℂ) (a r ⊗ₜ[ℂ] b r) (a t ⊗ₜ[ℂ] b t) (c t),
    TensorProduct.inner_tmul,starRingEnd_apply]
  ring

/-- The parallel finite Gram expansion at one pair of coordinates. -/
private theorem coordinate_norm_square_gram {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a b : ι → CoordinateL2) (p q : ℕ) :
    ‖∑ r ∈ s, c r*a r p*b r q‖^2 =
      (∑ r ∈ s, ∑ t ∈ s, star (c r)*c t*
        (inner ℂ (a r p) (a t p)*inner ℂ (b r q) (b t q))).re := by
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  apply congrArg Complex.re
  rw [sum_inner]
  simp only [inner_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro t _
  simp only [scalar_inner_star_mul,star_mul]
  ring

/-- Summing the squared coordinates of a finite tensor combination converges
to its algebraic tensor product norm squared. -/
theorem hasSum_tensor_coordinates {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a b : ι → CoordinateL2) :
    HasSum (fun pq : ℕ × ℕ => ‖∑ r ∈ s, c r*a r pq.1*b r pq.2‖^2)
      (‖∑ r ∈ s, c r • (a r ⊗ₜ[ℂ] b r)‖^2) := by
  have hTerm (r t : ι) :
      HasSum (fun pq : ℕ × ℕ => star (c r)*c t*
        (inner ℂ (a r pq.1) (a t pq.1)*inner ℂ (b r pq.2) (b t pq.2)))
        (star (c r)*c t*(inner ℂ (a r) (a t)*inner ℂ (b r) (b t))) := by
    have hp := hasSum_coordinate_inner_product (a r) (a t) (b r) (b t)
    exact hp.mul_left (star (c r)*c t)
  have hSum := hasSum_sum (s:=s) (fun r _ =>
    hasSum_sum (s:=s) (fun t _ => hTerm r t))
  rw [tensor_norm_square_gram s c a b]
  apply (Complex.reCLM.hasSum hSum).congr_fun
  rintro ⟨p,q⟩
  exact coordinate_norm_square_gram s c a b p q

/-- Exact ENNReal coordinate norm equality for any finite list of pure tensors. -/
theorem tensor_coordinates_norm_square {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a b : ι → CoordinateL2) :
    (∑' pq : ℕ × ℕ,
      ENNReal.ofReal (‖∑ r ∈ s, c r*a r pq.1*b r pq.2‖^2)) =
      ENNReal.ofReal (‖∑ r ∈ s, c r • (a r ⊗ₜ[ℂ] b r)‖^2) := by
  have h := hasSum_tensor_coordinates s c a b
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) h.summable,h.tsum_eq]

/-- The iterated coordinate form used by the sector-sum theorem. -/
theorem tensor_coordinates_iterated_norm_square {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a b : ι → CoordinateL2) :
    (∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal
      (‖∑ r ∈ s, c r*a r p*b r q‖^2)) =
      ENNReal.ofReal (‖∑ r ∈ s, c r • (a r ⊗ₜ[ℂ] b r)‖^2) := by
  rw [← ENNReal.tsum_prod]
  exact tensor_coordinates_norm_square s c a b

/-- Combined with the accepted sector sum, the optical output norm
equals the algebraic tensor norm for any finite product combination. -/
theorem output_tensor_norm_square {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (a b : ι → CoordinateL2) :
    (∑' d : ℕ, ∑' l : ℕ, ENNReal.ofReal
      (‖∑ r ∈ s, c r*outputAmplitude (a r) (b r) l d‖^2)) =
      ENNReal.ofReal (‖∑ r ∈ s, c r • (a r ⊗ₜ[ℂ] b r)‖^2) := by
  rw [output_sum_products_iterated_norm_square,
    tensor_coordinates_iterated_norm_square s c a b]


end TwoBE2
