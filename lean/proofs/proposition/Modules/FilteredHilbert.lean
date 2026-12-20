import FilteredInput

open scoped ENNReal BigOperators

namespace TwoBE2

noncomputable section

abbrev FockState := lp (fun _ : ℕ => ℂ) 2

private theorem toReal_two : (2 : ℝ≥0∞).toReal = 2 := by norm_num

/-- A square-summable amplitude sequence as a vector in the Fock space. -/
def stateOfSummableSquares (x : ℕ → ℂ) (hx : Summable (fun n => ‖x n‖ ^ 2)) : FockState :=
  ⟨x, memℓp_gen (by simpa only [toReal_two, Real.rpow_two] using hx)⟩

theorem hasSum_amplitude_squares (x : FockState) :
    HasSum (fun n => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [toReal_two, Real.rpow_two] using
    lp.hasSum_norm (by rw [toReal_two]; norm_num) x

theorem norm_sq_eq_tsum_amplitude_squares (x : FockState) :
    ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 :=
  (hasSum_amplitude_squares x).tsum_eq.symm

theorem annihilate_norm_sq (x : ℕ → ℂ) (n : ℕ) :
    ‖annihilate x n‖ ^ 2 = (n + 1 : ℝ) * ‖x (n + 1)‖ ^ 2 := by
  simp only [annihilate, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity : 0 ≤ (n + 1 : ℝ))]

theorem annihilate_twice_norm_sq (x : ℕ → ℂ) (n : ℕ) :
    ‖annihilate (annihilate x) n‖ ^ 2 = (n + 2 : ℝ) * (n + 1 : ℝ) * ‖x (n + 2)‖ ^ 2 := by
  rw [annihilate_norm_sq, annihilate_norm_sq]
  push_cast
  ring_nf

private theorem filter_norm_sq (s : ℝ) (hs : 0 ≤ s) (u : ℕ → ℕ → ℂ) (i n : ℕ) :
    ‖filterState s u i n‖ ^ 2 = (s ^ 2) ^ n * ‖u i n‖ ^ 2 := by
  simp only [filterState, norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs, pow_right_comm s n 2]

/-- Every polynomially weighted squared sequence is summable after strict attenuation. -/
theorem attenuated_summable_occupation_power (u : ℕ → ℕ → ℂ) (i k : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * ‖filterState s u i n‖ ^ 2) := by
  have hnorm : ‖s ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    exact pow_lt_one₀ hs hs' (by decide)
  refine (summable_pow_mul_geometric_of_norm_lt_one k hnorm).of_nonneg_of_le
    (fun _ => by positivity) (fun n => ?_)
  rw [filter_norm_sq s hs, ← mul_assoc]
  have hbound : ‖u i n‖ ^ 2 ≤ 1 := by
    rw [← hu.tsum_eq]
    exact hu.summable.le_tsum n (fun j _ => sq_nonneg ‖u i j‖)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hbound (show 0 ≤ (n : ℝ) ^ k * (s ^ 2) ^ n by positivity)

theorem attenuated_summable_factorial_two (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun n : ℕ => (n : ℝ) * (n - 1 : ℝ) * ‖filterState s u i n‖ ^ 2) := by
  refine (attenuated_summable_occupation_power u i 2 hu s hs hs').of_nonneg_of_le ?_ ?_
  · intro n
    cases n with
    | zero => simp
    | succ n => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  · intro n
    rw [pow_two]
    gcongr
    linarith

theorem annihilate_summable_squares {x : ℕ → ℂ}
    (hx : Summable (fun n : ℕ => (n : ℝ) * ‖x n‖ ^ 2)) :
    Summable (fun n => ‖annihilate x n‖ ^ 2) := by
  simpa only [annihilate_norm_sq, Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2 hx

theorem annihilate_twice_summable_squares {x : ℕ → ℂ}
    (hx : Summable (fun n : ℕ => (n : ℝ) * (n - 1 : ℝ) * ‖x n‖ ^ 2)) :
    Summable (fun n => ‖annihilate (annihilate x) n‖ ^ 2) := by
  have hshift := (summable_nat_add_iff 2).2 hx
  simp only [Nat.cast_add, Nat.cast_ofNat] at hshift
  simpa only [annihilate_twice_norm_sq, show ∀ t : ℝ, t + 2 - 1 = t + 1 by intro t; ring]
    using hshift

def attenuatedLp (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    FockState :=
  stateOfSummableSquares (filterState s u i)
    (by simpa only [pow_zero, one_mul] using attenuated_summable_occupation_power u i 0 hu s hs hs')

def attenuatedAnnLp (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    FockState :=
  stateOfSummableSquares (annihilate (filterState s u i))
    (annihilate_summable_squares (by simpa only [pow_one] using
      attenuated_summable_occupation_power u i 1 hu s hs hs'))

def attenuatedAnnTwiceLp (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    FockState :=
  stateOfSummableSquares (annihilate (annihilate (filterState s u i)))
    (annihilate_twice_summable_squares (attenuated_summable_factorial_two u i hu s hs hs'))

@[simp] theorem attenuatedLp_apply (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (n : ℕ) : attenuatedLp u i hu s hs hs' n = filterState s u i n := rfl

@[simp] theorem attenuatedAnnLp_apply (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (n : ℕ) : attenuatedAnnLp u i hu s hs hs' n = annihilate (filterState s u i) n := rfl

@[simp] theorem attenuatedAnnTwiceLp_apply (u : ℕ → ℕ → ℂ) (i : ℕ)
    (hu : HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (n : ℕ) : attenuatedAnnTwiceLp u i hu s hs hs' n =
      annihilate (annihilate (filterState s u i)) n := rfl

end

end TwoBE2
