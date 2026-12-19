import BeamRecurrence
import AttenuationLimit

open scoped ENNReal Topology BigOperators

namespace TwoBE2

noncomputable section

def rawMass (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ)
    (copies : ℕ × ℕ) (light dark : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (weight copies.1 * weight copies.2 *
      ‖outputAmplitude (state copies.1) (state copies.2) light dark‖ ^ 2)

def darkProbability (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) (dark : ℕ) : ℝ≥0∞ :=
  ∑' copies : ℕ × ℕ, ∑' light : ℕ, rawMass weight state copies light dark

def darkMean (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) : ℝ≥0∞ :=
  ∑' dark : ℕ, (dark : ℝ≥0∞) * darkProbability weight state dark

def darkFactorialMoment (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) : ℝ≥0∞ :=
  ∑' dark : ℕ, (dark : ℝ≥0∞) * ((dark - 1 : ℕ) : ℝ≥0∞) *
    darkProbability weight state dark

def filterState (s : ℝ) (state : ℕ → ℕ → ℂ) (i n : ℕ) : ℂ :=
  (s : ℂ) ^ n * state i n

theorem rawMass_filterState (s : ℝ) (hs : 0 ≤ s) (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ)
    (copies : ℕ × ℕ) (light dark : ℕ) :
    rawMass w (filterState s u) copies light dark =
      ENNReal.ofReal (s ^ (2 * (light + dark))) * rawMass w u copies light dark := by
  have hOutput : outputAmplitude (filterState s u copies.1) (filterState s u copies.2)
      light dark = (s : ℂ) ^ (light + dark) * outputAmplitude
        (u copies.1) (u copies.2) light dark :=
    outputAmplitude_attenuate (s : ℂ) (u copies.1) (u copies.2) light dark
  simp only [rawMass, hOutput, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs]
  rw [mul_pow, ← pow_mul, Nat.mul_comm (light + dark) 2]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- It suffices to prove the dark-port inequality for positive strictly attenuated inputs. -/
theorem dark_moments_of_attenuated (w : ℕ → ℝ) (u : ℕ → ℕ → ℂ)
    (h : ∀ s : ℝ, 0 < s → s < 1 →
      darkMean w (filterState s u)^2 ≤ darkFactorialMoment w (filterState s u)) :
    darkMean w u ^ 2 ≤ darkFactorialMoment w u := by
  let meanTerm (x : ℕ × (ℕ × ℕ) × ℕ) := (x.1 : ℝ≥0∞) * rawMass w u x.2.1 x.2.2 x.1
  let factTerm (x : ℕ × (ℕ × ℕ) × ℕ) :=
    (x.1 : ℝ≥0∞) * ((x.1 - 1 : ℕ) : ℝ≥0∞) * rawMass w u x.2.1 x.2.2 x.1
  rw [darkMean, darkFactorialMoment]
  simp only [darkProbability, weighted_sum_dark_probability]
  change (∑' x, meanTerm x)^2 ≤ ∑' x, factTerm x
  refine remove_radial_attenuation meanTerm factTerm (fun x => x.2.2 + x.1)
    radialSequence (fun k => ⟨(radialSequence_bounds k).1.le,
      (radialSequence_bounds k).2.le⟩) radialSequence_tendsto (fun k => ?_)
  let s := radialSequence k
  have hs := radialSequence_bounds k
  have h_filter := h s hs.1 hs.2
  have hraw : rawMass w (filterState s u) = fun copies light dark =>
      ENNReal.ofReal (s ^ (2 * (light + dark))) * rawMass w u copies light dark := by
    funext copies light dark
    exact rawMass_filterState s hs.1.le w u copies light dark
  rw [darkMean, darkFactorialMoment] at h_filter
  simp only [darkProbability, weighted_sum_dark_probability, hraw] at h_filter
  simpa only [meanTerm, factTerm, mul_left_comm, mul_assoc] using h_filter

end

end TwoBE2
