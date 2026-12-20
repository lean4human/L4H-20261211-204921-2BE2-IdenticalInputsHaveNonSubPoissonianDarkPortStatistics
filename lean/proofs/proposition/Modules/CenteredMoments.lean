import Mathlib

open scoped TensorProduct BigOperators

noncomputable def TwoBE2.momentGram {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (x y : ι → H) : ℂ :=
  ∑' i, (weight i : ℂ) * inner ℂ (x i) (y i)

private theorem TwoBE2.summable_norm_weighted_inner {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) {x y : ι → H}
    (hx : Summable (fun i => weight i * ‖x i‖ ^ 2))
    (hy : Summable (fun i => weight i * ‖y i‖ ^ 2)) :
    Summable (fun i => ‖(weight i : ℂ) * inner ℂ (x i) (y i)‖) := by
  refine (hx.add hy).div_const 2 |>.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro i
  rw [norm_mul, Complex.norm_of_nonneg (hw i)]
  have hBound := mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) (x i) (y i)) (hw i)
  have hSquares := mul_nonneg (hw i) (sq_nonneg (‖x i‖ - ‖y i‖))
  nlinarith only [hBound, hSquares]

private theorem TwoBE2.momentGram_conj {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i) {x y : ι → H}
    (hx : Summable (fun i => weight i * ‖x i‖ ^ 2))
    (hy : Summable (fun i => weight i * ‖y i‖ ^ 2)) :
    star (momentGram weight x y) = momentGram weight y x := by
  have h := Complex.hasSum_conj'.mpr (summable_norm_weighted_inner hw hx hy).of_norm.hasSum
  have h' : HasSum (fun i => (weight i : ℂ) * inner ℂ (y i) (x i))
      (star (momentGram weight x y)) := by
    simpa only [map_mul, Complex.conj_ofReal, inner_conj_symm, Complex.star_def, momentGram] using h
  exact h'.tsum_eq.symm

private theorem TwoBE2.momentGram_self {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {weight : ι → ℝ} {x : ι → H} {value : ℝ}
    (hx : HasSum (fun i => weight i * ‖x i‖ ^ 2) value) :
    momentGram weight x x = (value : ℂ) := by
  have h := Complex.ofRealCLM.hasSum hx
  have h' : HasSum (fun i => (weight i : ℂ) * inner ℂ (x i) (x i)) (value : ℂ) := by
    apply h.congr_fun
    intro i
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow]
    exact congrArg ((weight i : ℂ) * ·) (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x i))
  exact h'.tsum_eq

private theorem TwoBE2.hasSum_product {ι : Type*} {x y : ι → ℂ} {a b : ℂ}
    (hx : Summable (fun i => ‖x i‖)) (hy : Summable (fun i => ‖y i‖))
    (hxa : HasSum x a) (hyb : HasSum y b) :
    HasSum (fun p : ι × ι => x p.1 * y p.2) (a * b) :=
  hxa.mul hyb (summable_mul_of_summable_norm hx hy)

/-- The expectation of the finite tensor Gram expansion, with a convergent sum over the copies. -/
theorem TwoBE2.hasSum_tensorNormSq {ι κ H : Type*} [Fintype κ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (left right : κ → ι → H) (coef : κ → ℂ)
    (hl : ∀ r, Summable (fun i => weight i * ‖left r i‖ ^ 2))
    (hr : ∀ r, Summable (fun i => weight i * ‖right r i‖ ^ 2)) :
    HasSum (fun p : ι × ι => weight p.1 * weight p.2 *
        ‖∑ r, coef r • (left r p.1 ⊗ₜ[ℂ] right r p.2)‖ ^ 2)
      (∑ r, ∑ s, star (coef r) * coef s *
        (momentGram weight (left r) (left s) * momentGram weight (right r) (right s))).re := by
  have hTerm (r s : κ) :
      HasSum (fun p : ι × ι => star (coef r) * coef s *
        (((weight p.1 : ℂ) * inner ℂ (left r p.1) (left s p.1)) *
          ((weight p.2 : ℂ) * inner ℂ (right r p.2) (right s p.2))))
        (star (coef r) * coef s *
          (momentGram weight (left r) (left s) * momentGram weight (right r) (right s))) := by
    have hLeft := summable_norm_weighted_inner hw (hl r) (hl s)
    have hRight := summable_norm_weighted_inner hw (hr r) (hr s)
    have hProd := hasSum_product hLeft hRight hLeft.of_norm.hasSum hRight.of_norm.hasSum
    exact hProd.mul_left (star (coef r) * coef s)
  have hSum := hasSum_sum (s := Finset.univ) (fun r _ =>
    hasSum_sum (s := Finset.univ) (fun s _ => hTerm r s))
  apply (Complex.reCLM.hasSum hSum).congr_fun
  rintro ⟨i, j⟩
  simp only [Complex.reCLM_apply]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  let t : H ⊗[ℂ] H := ∑ r, coef r • (left r i ⊗ₜ[ℂ] right r j)
  change weight i * weight j * (inner ℂ t t).re = _
  have hRe (z : ℂ) : ((weight i : ℂ) * (weight j : ℂ) * z).re =
      weight i * weight j * z.re := by
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  rw [← hRe]
  apply congrArg Complex.re
  simp only [t, sum_inner]
  simp only [inner_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  rw [inner_smul_left (𝕜 := ℂ) (left r i ⊗ₜ[ℂ] right r j)
    (coef s • (left s i ⊗ₜ[ℂ] right s j)) (coef r)]
  rw [inner_smul_right (𝕜 := ℂ) (left r i ⊗ₜ[ℂ] right r j)
    (left s i ⊗ₜ[ℂ] right s j) (coef s), TensorProduct.inner_tmul, starRingEnd_apply]
  ring

/-- The half-scaled three-term tensor entering the second factorial moment. -/
noncomputable def TwoBE2.secondCenteredTensor {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v z : ι → H) (i j : ι) : H ⊗[ℂ] H :=
  (1 / 2 : ℂ) • (z i ⊗ₜ[ℂ] u j) - (v i ⊗ₜ[ℂ] v j) + (1 / 2 : ℂ) • (u i ⊗ₜ[ℂ] z j)

/-- The exact second factorial norm-square average under the three finite norm-sum hypotheses. -/
theorem TwoBE2.hasSum_secondCentered {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (u v z : ι → H) (n f : ℝ)
    (hu : HasSum (fun i => weight i * ‖u i‖ ^ 2) (1 : ℝ))
    (hv : HasSum (fun i => weight i * ‖v i‖ ^ 2) n)
    (hz : HasSum (fun i => weight i * ‖z i‖ ^ 2) f)
    (hc : momentGram weight u v = 0) :
    HasSum (fun p : ι × ι => weight p.1 * weight p.2 *
        ‖secondCenteredTensor u v z p.1 p.2‖ ^ 2)
      (n ^ 2 + (f + ‖momentGram weight u z‖ ^ 2) / 2) := by
  let left : Fin 3 → ι → H := ![z, v, u]
  let right : Fin 3 → ι → H := ![u, v, z]
  let coef : Fin 3 → ℂ := ![(1 / 2 : ℂ), -1, 1 / 2]
  have hl (r : Fin 3) : Summable (fun i => weight i * ‖left r i‖ ^ 2) := by
    fin_cases r
    · exact hz.summable
    · exact hv.summable
    · exact hu.summable
  have hr (r : Fin 3) : Summable (fun i => weight i * ‖right r i‖ ^ 2) := by
    fin_cases r
    · exact hu.summable
    · exact hv.summable
    · exact hz.summable
  have hc' : momentGram weight v u = 0 := by
    rw [← momentGram_conj hw hu.summable hv.summable, hc, star_zero]
  have hm := momentGram_conj hw hu.summable hz.summable
  have h := hasSum_tensorNormSq weight hw left right coef hl hr
  simp only [Fin.sum_univ_three, left, right, coef, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_one_smul,
    ← sub_eq_add_neg] at h
  rw [momentGram_self hu, momentGram_self hv, momentGram_self hz, hc, hc', ← hm] at h
  convert h using 1
  · exact rfl
  · rw [← Complex.ofReal_re (n ^ 2 + (f + ‖momentGram weight u z‖ ^ 2) / 2)]
    apply congrArg Complex.re
    have hmSq := RCLike.mul_conj (momentGram weight u z)
    simp only [Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.star_def, map_div₀, map_one, map_ofNat,
      map_neg] at *
    linear_combination -(1 / 2 : ℂ) * hmSq

/-- The scaled first difference tensor. -/
noncomputable def TwoBE2.firstCenteredTensor {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : ι → H) (i j : ι) : H ⊗[ℂ] H :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (v i ⊗ₜ[ℂ] u j - u i ⊗ₜ[ℂ] v j)

theorem TwoBE2.hasSum_firstCentered {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (u v : ι → H) (n : ℝ)
    (hu : HasSum (fun i => weight i * ‖u i‖ ^ 2) (1 : ℝ))
    (hv : HasSum (fun i => weight i * ‖v i‖ ^ 2) n)
    (hc : momentGram weight u v = 0) :
    HasSum (fun p : ι × ι => weight p.1 * weight p.2 *
        ‖firstCenteredTensor u v p.1 p.2‖ ^ 2) n := by
  let left : Fin 2 → ι → H := ![v, u]
  let right : Fin 2 → ι → H := ![u, v]
  let coef : Fin 2 → ℂ := ![1, -1]
  have hl (r : Fin 2) : Summable (fun i => weight i * ‖left r i‖ ^ 2) := by
    fin_cases r
    · exact hv.summable
    · exact hu.summable
  have hr (r : Fin 2) : Summable (fun i => weight i * ‖right r i‖ ^ 2) := by
    fin_cases r
    · exact hu.summable
    · exact hv.summable
  have hc' : momentGram weight v u = 0 := by
    rw [← momentGram_conj hw hu.summable hv.summable, hc, star_zero]
  have h := hasSum_tensorNormSq weight hw left right coef hl hr
  have hTwo : HasSum (fun p : ι × ι => weight p.1 * weight p.2 *
      ‖v p.1 ⊗ₜ[ℂ] u p.2 - u p.1 ⊗ₜ[ℂ] v p.2‖ ^ 2) (n + n) := by
    simpa [Fin.sum_univ_two, left, right, coef, sub_eq_add_neg, momentGram_self hu,
      momentGram_self hv, hc, hc', Complex.add_re] using h
  have hHalf := hTwo.div_const 2
  rw [show (n + n) / 2 = n by ring] at hHalf
  apply hHalf.congr_fun
  intro p
  rw [firstCenteredTensor, norm_smul, Complex.norm_of_nonneg (by positivity),
    mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem TwoBE2.centered_normSq_defect {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i)
    (u v z : ι → H) (n f : ℝ)
    (hu : HasSum (fun i => weight i * ‖u i‖ ^ 2) (1 : ℝ))
    (hv : HasSum (fun i => weight i * ‖v i‖ ^ 2) n)
    (hz : HasSum (fun i => weight i * ‖z i‖ ^ 2) f)
    (hc : momentGram weight u v = 0) :
    (∑' p : ι × ι, weight p.1 * weight p.2 * ‖secondCenteredTensor u v z p.1 p.2‖ ^ 2) -
      (∑' p : ι × ι, weight p.1 * weight p.2 * ‖firstCenteredTensor u v p.1 p.2‖ ^ 2) ^ 2 =
      (f + ‖momentGram weight u z‖ ^ 2) / 2 := by
  rw [(hasSum_firstCentered weight hw u v n hu hv hc).tsum_eq,
    (hasSum_secondCentered weight hw u v z n f hu hv hz hc).tsum_eq]
  exact add_sub_cancel_left _ _

private theorem TwoBE2.summable_weighted_sq_sub {ι H : Type*}
    [NormedAddCommGroup H] {weight : ι → ℝ} (hw : ∀ i, 0 ≤ weight i)
    {x y : ι → H} (hx : Summable (fun i => weight i * ‖x i‖ ^ 2))
    (hy : Summable (fun i => weight i * ‖y i‖ ^ 2)) :
    Summable (fun i => weight i * ‖x i - y i‖ ^ 2) := by
  refine ((hx.add hy).mul_left 2).of_nonneg_of_le (fun i => mul_nonneg (hw i) (sq_nonneg _)) ?_
  intro i
  have hNorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x i) (y i)) 2
  have hSq := sq_nonneg (‖x i‖ - ‖y i‖)
  have hBound : ‖x i - y i‖ ^ 2 ≤ 2 * (‖x i‖ ^ 2 + ‖y i‖ ^ 2) := by
    nlinarith only [hNorm, hSq]
  have h := mul_le_mul_of_nonneg_left hBound (hw i)
  linarith only [h]

private theorem TwoBE2.summable_weighted_sq_smul {ι H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    {weight : ι → ℝ} {x : ι → H}
    (hx : Summable (fun i => weight i * ‖x i‖ ^ 2)) (α : ℂ) :
    Summable (fun i => weight i * ‖α • x i‖ ^ 2) := by
  refine (hx.mul_left (‖α‖ ^ 2)).congr ?_
  intro i
  rw [norm_smul, mul_pow]
  ring

/-- The centered norm sums exist under the corresponding uncentered hypotheses. -/
theorem TwoBE2.centered_moment_data {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (u a₁ a₂ : ι → H)
    (hu : HasSum (fun i => weight i * ‖u i‖ ^ 2) (1 : ℝ))
    (h₁ : Summable (fun i => weight i * ‖a₁ i‖ ^ 2))
    (h₂ : Summable (fun i => weight i * ‖a₂ i‖ ^ 2)) :
    let α := momentGram weight u a₁
    let v := fun i => a₁ i - α • u i
    let z := fun i => a₂ i - (2 * α) • a₁ i + α ^ 2 • u i
    momentGram weight u v = 0 ∧
      Summable (fun i => weight i * ‖v i‖ ^ 2) ∧ Summable (fun i => weight i * ‖z i‖ ^ 2) := by
  dsimp only
  let α := momentGram weight u a₁
  have hMoment : HasSum (fun i => (weight i : ℂ) * inner ℂ (u i) (a₁ i)) α :=
    (summable_norm_weighted_inner hw hu.summable h₁).of_norm.hasSum
  have hUnit : HasSum (fun i => (weight i : ℂ) * inner ℂ (u i) (u i)) (1 : ℂ) := by
    have hGram := (summable_norm_weighted_inner hw hu.summable hu.summable).of_norm.hasSum
    change HasSum (fun i => (weight i : ℂ) * inner ℂ (u i) (u i)) (momentGram weight u u) at hGram
    simpa only [momentGram_self hu, Complex.ofReal_one] using hGram
  have hDifference := hMoment.sub (hUnit.mul_left α)
  rw [mul_one, sub_self] at hDifference
  have hCenter : HasSum (fun i => (weight i : ℂ) * inner ℂ (u i) (a₁ i - α • u i)) 0 := by
    apply hDifference.congr_fun
    intro i
    rw [inner_sub_right, inner_smul_right (𝕜 := ℂ), mul_sub]
    ring
  refine ⟨hCenter.tsum_eq, summable_weighted_sq_sub hw h₁ (summable_weighted_sq_smul hu.summable α), ?_⟩
  have hDiff := summable_weighted_sq_sub hw h₂ (summable_weighted_sq_smul h₁ (2 * α))
  have hNeg : Summable (fun i => weight i * ‖-(α ^ 2 • u i)‖ ^ 2) := by
    simpa only [norm_neg] using summable_weighted_sq_smul hu.summable (α ^ 2)
  simpa only [sub_neg_eq_add] using summable_weighted_sq_sub hw hDiff hNeg

/-- The same displacement on the two copies cancels in each difference tensor. -/
theorem TwoBE2.centering_invariance {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u a₁ a₂ : ι → H) (α : ℂ) (i j : ι) :
    let v := fun k => a₁ k - α • u k
    let z := fun k => a₂ k - (2 * α) • a₁ k + α ^ 2 • u k
    firstCenteredTensor u v i j = firstCenteredTensor u a₁ i j ∧
      secondCenteredTensor u v z i j = secondCenteredTensor u a₁ a₂ i j := by
  dsimp only
  constructor
  · simp only [firstCenteredTensor, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module
  · simp only [secondCenteredTensor, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
      TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    module

/-- The raw difference tensors have the centered norm sums and exact factorial correction. -/
theorem TwoBE2.hasSum_uncentered_normSquares {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (weight : ι → ℝ) (hw : ∀ i, 0 ≤ weight i) (u a₁ a₂ : ι → H)
    (hu : HasSum (fun i => weight i * ‖u i‖ ^ 2) (1 : ℝ))
    (h₁ : Summable (fun i => weight i * ‖a₁ i‖ ^ 2))
    (h₂ : Summable (fun i => weight i * ‖a₂ i‖ ^ 2)) :
    let α := momentGram weight u a₁
    let v := fun i => a₁ i - α • u i
    let z := fun i => a₂ i - (2 * α) • a₁ i + α ^ 2 • u i
    let n := ∑' i, weight i * ‖v i‖ ^ 2
    let f := ∑' i, weight i * ‖z i‖ ^ 2
    HasSum (fun p : ι × ι => weight p.1 * weight p.2 *
        ‖firstCenteredTensor u a₁ p.1 p.2‖ ^ 2) n ∧
    HasSum (fun p : ι × ι => weight p.1 * weight p.2 *
        ‖secondCenteredTensor u a₁ a₂ p.1 p.2‖ ^ 2)
      (n ^ 2 + (f + ‖momentGram weight u z‖ ^ 2) / 2) := by
  let α := momentGram weight u a₁
  let v := fun i => a₁ i - α • u i
  let z := fun i => a₂ i - (2 * α) • a₁ i + α ^ 2 • u i
  obtain ⟨hc, hv, hz⟩ := centered_moment_data weight hw u a₁ a₂ hu h₁ h₂
  have hFirst := hasSum_firstCentered weight hw u v _ hu hv.hasSum hc
  have hSecond := hasSum_secondCentered weight hw u v z _ _ hu hv.hasSum hz.hasSum hc
  exact ⟨hFirst.congr_fun fun p => by rw [(centering_invariance u a₁ a₂ α p.1 p.2).1],
    hSecond.congr_fun fun p => by rw [(centering_invariance u a₁ a₂ α p.1 p.2).2]⟩
