import FiniteTensorMoments
import TensorMomentAdapter

namespace TwoBE2

private theorem centered_zero (x : ℕ → ℂ) :
    centeredAnnihilate 0 x = annihilate x := by
  funext n
  simp [centeredAnnihilate]

theorem dark_port_moments (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ)
    (hw : ∀ i, 0 ≤ w i) (hws : HasSum w 1)
    (hu : ∀ i, HasSum (fun n => ‖u i n‖ ^ 2) (1 : ℝ)) :
    darkMean w u ^ 2 ≤ darkFactorialMoment w u := by
  apply dark_moments_of_attenuated
  intro s hs hs'
  let m := (inputNumberMoment 0 w (filterState s u)).toReal
  let w' := fun i => w i / m
  let u₀ := fun i => attenuatedLp u i (hu i) s hs.le hs'
  let u₁ := fun i => attenuatedAnnLp u i (hu i) s hs.le hs'
  let u₂ := fun i => attenuatedAnnTwiceLp u i (hu i) s hs.le hs'
  obtain ⟨hm, hm_le, hw', h₀, h₁, h₂⟩ := attenuated_weight_normalization w hw hws u hu s hs hs'
  apply dark_moments_of_normalized_weight m hm hm_le
  apply dark_moments_of_tensor_sums w' hw' (filterState s u) u₀ u₁ u₂ h₀ h₁ h₂
  · apply darkMean_eq_firstCenteredTensor w' (filterState s u) 0 u₀ u₁
    · intro i n
      rfl
    · intro i n
      rw [centered_zero]
      rfl
  · apply darkFactorialMoment_eq_secondCenteredTensor w' (filterState s u) 0 u₀ u₁ u₂
    · intro i n
      rfl
    · intro i n
      rw [centered_zero]
      rfl
    · intro i n
      simp only [centered_zero]
      rfl

end TwoBE2
