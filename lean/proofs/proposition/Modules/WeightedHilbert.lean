import FilteredHilbert

open scoped ENNReal BigOperators

namespace TwoBE2

theorem attenuatedAnn_hasSum_number (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ‖filterState s u i n‖ ^ 2)
      (‖attenuatedAnnLp u i hu s hs hs'‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * ‖filterState s u i n‖ ^ 2
  have h : Summable f := by
    simpa only [f, pow_one] using attenuated_summable_occupation_power u i 1 hu s hs hs'
  have heq : (∑' n, f n) = ‖attenuatedAnnLp u i hu s hs hs'‖ ^ 2 := by
    rw [h.tsum_eq_zero_add, norm_sq_eq_tsum_amplitude_squares]
    simp only [f, Nat.cast_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one,
      attenuatedAnnLp_apply, annihilate_norm_sq]
  exact heq ▸ h.hasSum

theorem attenuatedAnnTwice_hasSum_factorial (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * (n - 1 : ℝ) * ‖filterState s u i n‖ ^ 2)
      (‖attenuatedAnnTwiceLp u i hu s hs hs'‖ ^ 2) := by
  let f : ℕ → ℝ := fun n => (n : ℝ) * (n - 1 : ℝ) * ‖filterState s u i n‖ ^ 2
  have h : Summable f := attenuated_summable_factorial_two u i hu s hs hs'
  have htail : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).2 h
  have heq : (∑' n, f n) = ‖attenuatedAnnTwiceLp u i hu s hs hs'‖ ^ 2 := by
    rw [h.tsum_eq_zero_add, htail.tsum_eq_zero_add, norm_sq_eq_tsum_amplitude_squares]
    simp only [f, Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add,
      attenuatedAnnTwiceLp_apply, annihilate_twice_norm_sq]
    apply tsum_congr
    intro n
    push_cast
    ring_nf
  exact heq ▸ h.hasSum

/-- Combine square-norm identities over a nonnegative ensemble without discarding zero weights. -/
theorem weighted_hasSum_of_norm_terms (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : ℕ → FockState) (term : ℕ → ℕ → ℝ) (ht : ∀ i n, 0 ≤ term i n)
    (hx : ∀ i, HasSum (term i) (‖x i‖ ^ 2))
    (hfinite : (∑' i : ℕ, ∑' n : ℕ, ENNReal.ofReal (w i * term i n)) < ∞) :
    HasSum (fun i => w i * ‖x i‖ ^ 2)
      ((∑' i : ℕ, ∑' n : ℕ, ENNReal.ofReal (w i * term i n))).toReal := by
  have heq (i : ℕ) :
      (∑' n, ENNReal.ofReal (w i * term i n)) = ENNReal.ofReal (w i * ‖x i‖ ^ 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (hw i) (ht i n))
      ((hx i).mul_left (w i)).summable, ((hx i).mul_left (w i)).tsum_eq]
  simp_rw [heq] at hfinite ⊢
  have hn (i : ℕ) : 0 ≤ w i * ‖x i‖ ^ 2 := mul_nonneg (hw i) (sq_nonneg _)
  have hsum : Summable (fun i => w i * ‖x i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal hfinite.ne
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum, ENNReal.toReal_ofReal (tsum_nonneg hn)]
  exact hsum.hasSum

theorem attenuated_ensemble_mass (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : HasSum w 1)
    (u : ℕ → ℕ → ℂ) (hu : ∀ i, HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (fun i => w i * ‖attenuatedLp u i (hu i) s hs hs'‖ ^ 2)
        (inputNumberMoment 0 w (filterState s u)).toReal ∧
      (inputNumberMoment 0 w (filterState s u)).toReal ≤ 1 := by
  have hm : inputNumberMoment 0 w (filterState s u) ≤ 1 :=
    input_mass_filter_le_one w hw hws u hu s hs hs'.le
  have hf : inputNumberMoment 0 w (filterState s u) < ∞ :=
    hm.trans_lt ENNReal.one_lt_top
  refine ⟨?_, ?_⟩
  · simp only [inputNumberMoment, pow_zero, one_mul] at hf ⊢
    exact weighted_hasSum_of_norm_terms w hw (fun i => attenuatedLp u i (hu i) s hs hs')
      (fun i n => ‖filterState s u i n‖ ^ 2) (fun _ _ => sq_nonneg _)
      (fun i => by simpa only [attenuatedLp_apply] using
        hasSum_amplitude_squares (attenuatedLp u i (hu i) s hs hs')) hf
  · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hm

theorem attenuated_ensemble_number (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : HasSum w 1)
    (u : ℕ → ℕ → ℂ) (hu : ∀ i, HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (fun i => w i * ‖attenuatedAnnLp u i (hu i) s hs hs'‖ ^ 2)
      (inputNumberMoment 1 w (filterState s u)).toReal := by
  have hf := input_moments_filter_lt_top 1 w hw hws u hu s hs hs'
  simp only [inputNumberMoment, pow_one] at hf ⊢
  exact weighted_hasSum_of_norm_terms w hw (fun i => attenuatedAnnLp u i (hu i) s hs hs')
    (fun i n => (n : ℝ) * ‖filterState s u i n‖ ^ 2) (fun _ _ => by positivity)
    (fun i => attenuatedAnn_hasSum_number u i (hu i) s hs hs') hf

theorem attenuated_ensemble_factorial_two (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : HasSum w 1)
    (u : ℕ → ℕ → ℂ) (hu : ∀ i, HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (fun i => w i * ‖attenuatedAnnTwiceLp u i (hu i) s hs hs'‖ ^ 2)
      ((∑' i : ℕ, ∑' n : ℕ, ENNReal.ofReal
        (w i * ((n : ℝ) * (n - 1 : ℝ) * ‖filterState s u i n‖ ^ 2)))).toReal := by
  refine weighted_hasSum_of_norm_terms w hw (fun i => attenuatedAnnTwiceLp u i (hu i) s hs hs')
    _ ?_ (fun i => attenuatedAnnTwice_hasSum_factorial u i (hu i) s hs hs') ?_
  · intro i n
    cases n with
    | zero => simp
    | succ n => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  · refine lt_of_le_of_lt ?_ (input_moments_filter_lt_top 2 w hw hws u hu s hs hs')
    unfold inputNumberMoment
    apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.tsum_le_tsum
    intro n
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [pow_two (n : ℝ)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    linarith

end TwoBE2
