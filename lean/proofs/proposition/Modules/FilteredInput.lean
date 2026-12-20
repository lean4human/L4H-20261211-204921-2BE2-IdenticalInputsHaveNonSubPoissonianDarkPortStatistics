import ProbabilityReduction

open scoped ENNReal BigOperators

namespace TwoBE2

noncomputable section

def inputNumberMoment (k : ℕ) (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ) : ℝ≥0∞ :=
  ∑' i : ℕ, ∑' n : ℕ, ENNReal.ofReal (w i * ((n : ℝ)^k * ‖u i n‖^2))

private theorem total_weight (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : HasSum w 1) :
    (∑' i, ENNReal.ofReal (w i)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hws.summable, hws.tsum_eq, ENNReal.ofReal_one]

theorem input_mass_filter_le_one (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hws : HasSum w 1) (u : ℕ → ℕ → ℂ)
    (hu : ∀ i, HasSum (fun n => ‖u i n‖^2) (1 : ℝ))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    inputNumberMoment 0 w (filterState s u) ≤ 1 := by
  unfold inputNumberMoment
  calc
    _ ≤ ∑' i : ℕ, ∑' n : ℕ, ENNReal.ofReal (w i) * ENNReal.ofReal (‖u i n‖ ^ 2) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← ENNReal.ofReal_mul (hw i)]
      apply ENNReal.ofReal_le_ofReal
      simp only [pow_zero, one_mul, filterState, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hs, mul_pow]
      have hsn : (s ^ n)^2 ≤ 1 := pow_le_one₀ (pow_nonneg hs _) (pow_le_one₀ hs hs')
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact (mul_le_mul_of_nonneg_right hsn (sq_nonneg _)).trans_eq (one_mul _)
    _ = 1 := by
      simp_rw [ENNReal.tsum_mul_left,
        ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (hu _).summable,
        (hu _).tsum_eq, ENNReal.ofReal_one, mul_one]
      exact total_weight w hw hws

theorem input_moments_filter_lt_top (k : ℕ) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hws : HasSum w 1) (u : ℕ → ℕ → ℂ)
    (hu : ∀ i, HasSum (fun n => ‖u i n‖^2) (1 : ℝ))
    (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    inputNumberMoment k w (filterState s u) < ∞ := by
  let g : ℕ → ℝ := fun n => (n : ℝ)^k * (s^2)^n
  have hg : Summable g := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    simpa using pow_lt_one₀ hs hs' (by decide : 2 ≠ 0)
  have hg₀ (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    positivity
  have hu_le (i n : ℕ) : ‖u i n‖^2 ≤ 1 := by
    rw [← (hu i).tsum_eq]
    exact (hu i).summable.le_tsum n (fun j _ => sq_nonneg ‖u i j‖)
  unfold inputNumberMoment
  calc
    _ ≤ ∑' i : ℕ, ∑' n : ℕ, ENNReal.ofReal (w i) * ENNReal.ofReal (g n) := by
      apply ENNReal.tsum_le_tsum
      intro i
      apply ENNReal.tsum_le_tsum
      intro n
      rw [← ENNReal.ofReal_mul (hw i)]
      apply ENNReal.ofReal_le_ofReal
      simp only [filterState, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hs, mul_pow, pow_right_comm s n 2, g]
      calc
        _ ≤ w i * ((n : ℝ)^k * ((s^2)^n * 1)) := by
          apply mul_le_mul_of_nonneg_left _ (hw i)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left (hu_le i n) (by positivity)
        _ = _ := by rw [mul_one]
    _ < ∞ := by
      simp_rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hg₀ hg]
      rw [ENNReal.tsum_mul_right, total_weight w hw hws, one_mul]
      exact ENNReal.ofReal_lt_top

theorem input_mass_filter_pos (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hws : HasSum w 1) (u : ℕ → ℕ → ℂ)
    (hu : ∀ i, HasSum (fun n => ‖u i n‖^2) (1 : ℝ))
    (s : ℝ) (hs : 0 < s) :
    0 < inputNumberMoment 0 w (filterState s u) := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    have hz : w = 0 := funext fun i => le_antisymm (h i) (hw i)
    have hOne := hws.tsum_eq
    rw [hz] at hOne
    simp at hOne
  obtain ⟨n, hn⟩ : ∃ n, u i n ≠ 0 := by
    by_contra! h
    have hOne := (hu i).tsum_eq
    simp [h] at hOne
  have hState : filterState s u i n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs.ne')) hn
  have hTerm : 0 < ENNReal.ofReal (w i * ((n : ℝ)^0 * ‖filterState s u i n‖^2)) :=
    ENNReal.ofReal_pos.mpr (by positivity [norm_pos_iff.mpr hState])
  unfold inputNumberMoment
  calc
    0 < ENNReal.ofReal (w i * ((n : ℝ)^0 * ‖filterState s u i n‖^2)) := hTerm
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (w i * ((k : ℝ)^0 * ‖filterState s u i k‖^2)) :=
      ENNReal.le_tsum (f := fun k : ℕ => ENNReal.ofReal
        (w i * ((k : ℝ)^0 * ‖filterState s u i k‖^2))) n
    _ ≤ _ := ENNReal.le_tsum (f := fun j => ∑' k : ℕ,
      ENNReal.ofReal (w j * ((k : ℝ)^0 * ‖filterState s u j k‖^2))) i

end

end TwoBE2
