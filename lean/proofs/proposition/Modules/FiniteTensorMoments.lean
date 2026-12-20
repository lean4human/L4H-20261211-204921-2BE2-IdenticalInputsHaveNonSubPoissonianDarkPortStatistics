import WeightScaling
import CenteredMoments
import WeightedHilbert

open scoped ENNReal TensorProduct BigOperators

namespace TwoBE2

theorem dark_moments_of_tensor_sums
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (state : ℕ → ℕ → ℂ) (u v z : ℕ → FockState)
    (hu : HasSum (fun i => w i * ‖u i‖ ^ 2) (1 : ℝ))
    (hv : Summable (fun i => w i * ‖v i‖ ^ 2))
    (hz : Summable (fun i => w i * ‖z i‖ ^ 2))
    (hmean : darkMean w state = ∑' p : ℕ × ℕ,
      ENNReal.ofReal (w p.1 * w p.2 * ‖firstCenteredTensor u v p.1 p.2‖ ^ 2))
    (hfact : darkFactorialMoment w state = ∑' p : ℕ × ℕ,
      ENNReal.ofReal (w p.1 * w p.2 * ‖secondCenteredTensor u v z p.1 p.2‖ ^ 2)) :
    darkMean w state ^ 2 ≤ darkFactorialMoment w state := by
  let α := momentGram w u v
  let a := fun i => v i - α • u i
  let b := fun i => z i - (2 * α) • v i + α ^ 2 • u i
  let n := ∑' i, w i * ‖a i‖ ^ 2
  let f := ∑' i, w i * ‖b i‖ ^ 2
  obtain ⟨h₁, h₂⟩ := hasSum_uncentered_normSquares w hw u v z hu hv hz
  change HasSum _ n at h₁
  change HasSum _ (n ^ 2 + (f + ‖momentGram w u b‖ ^ 2) / 2) at h₂
  have hn : 0 ≤ n := tsum_nonneg (fun i => mul_nonneg (hw i) (sq_nonneg _))
  have hf : 0 ≤ f := tsum_nonneg (fun i => mul_nonneg (hw i) (sq_nonneg _))
  have hpos (p : ℕ × ℕ) (x : ℝ) : 0 ≤ w p.1 * w p.2 * x ^ 2 :=
    mul_nonneg (mul_nonneg (hw p.1) (hw p.2)) (sq_nonneg x)
  rw [hmean, hfact, ← ENNReal.ofReal_tsum_of_nonneg (fun p => hpos p _) h₁.summable,
    ← ENNReal.ofReal_tsum_of_nonneg (fun p => hpos p _) h₂.summable,
    h₁.tsum_eq, h₂.tsum_eq, ← ENNReal.ofReal_pow hn 2]
  apply ENNReal.ofReal_le_ofReal
  linarith [sq_nonneg ‖momentGram w u b‖]

/-- Positive mass allows a common rescaling of ensemble weights. -/
theorem attenuated_weight_normalization
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : HasSum w 1)
    (u : ℕ → ℕ → ℂ) (hu : ∀ i, HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ))
    (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    let m := (inputNumberMoment 0 w (filterState s u)).toReal
    let w' := fun i => w i / m
    let u₀ := fun i => attenuatedLp u i (hu i) s hs.le hs'
    let u₁ := fun i => attenuatedAnnLp u i (hu i) s hs.le hs'
    let u₂ := fun i => attenuatedAnnTwiceLp u i (hu i) s hs.le hs'
    0 < m ∧ m ≤ 1 ∧ (∀ i, 0 ≤ w' i) ∧
      HasSum (fun i => w' i * ‖u₀ i‖ ^ 2) (1 : ℝ) ∧
      Summable (fun i => w' i * ‖u₁ i‖ ^ 2) ∧
      Summable (fun i => w' i * ‖u₂ i‖ ^ 2) := by
  dsimp only
  let m := (inputNumberMoment 0 w (filterState s u)).toReal
  have hmass := attenuated_ensemble_mass w hw hws u hu s hs.le hs'
  have hm0 : 0 < m :=
    ENNReal.toReal_pos (input_mass_filter_pos w hw hws u hu s hs).ne'
      (input_moments_filter_lt_top 0 w hw hws u hu s hs.le hs').ne
  refine ⟨hm0, hmass.2, fun i => div_nonneg (hw i) hm0.le, ?_, ?_, ?_⟩
  · have h₀ := hmass.1.div_const m
    rw [div_self hm0.ne'] at h₀
    convert h₀ using 1
    ext i
    ring
  · have h₁ := (attenuated_ensemble_number w hw hws u hu s hs.le hs').summable.div_const m
    convert h₁ using 1
    ext i
    ring
  · have h₂ := (attenuated_ensemble_factorial_two w hw hws u hu s hs.le hs').summable.div_const m
    convert h₂ using 1
    ext i
    ring

end TwoBE2
