import OutputMoments

open scoped ENNReal BigOperators

namespace TwoBE2

noncomputable section

/-- The balanced beam transform on two-mode amplitude arrays. -/
def transformBeamArray (input : ℕ → ℕ → ℂ) (light dark : ℕ) : ℂ :=
  ∑ first ∈ Finset.range (light + dark + 1),
    let second := light + dark - first
    (beamCoefficient light dark first second : ℂ) * input first second

theorem transformBeamArray_product (x y : ℕ → ℂ) (light dark : ℕ) :
    transformBeamArray (fun m n => x m * y n) light dark = outputAmplitude x y light dark := by
  unfold transformBeamArray outputAmplitude
  simp only [mul_assoc]

def firstCenteredArray (α : ℂ) (x y : ℕ → ℂ) (m n : ℕ) : ℂ :=
  (centeredAnnihilate α x m * y n - x m * centeredAnnihilate α y n) / (Real.sqrt 2 : ℂ)

def secondCenteredArray (α : ℂ) (x y : ℕ → ℂ) (m n : ℕ) : ℂ :=
  (centeredAnnihilate α (centeredAnnihilate α x) m * y n -
    2 * centeredAnnihilate α x m * centeredAnnihilate α y n +
    x m * centeredAnnihilate α (centeredAnnihilate α y) n) / 2

private theorem transform_firstCenteredArray (α : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    transformBeamArray (firstCenteredArray α x y) l d =
      (outputAmplitude (centeredAnnihilate α x) y l d -
        outputAmplitude x (centeredAnnihilate α y) l d) / (Real.sqrt 2 : ℂ) := by
  unfold transformBeamArray firstCenteredArray outputAmplitude
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  ring

private theorem transform_secondCenteredArray (α : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    transformBeamArray (secondCenteredArray α x y) l d =
      (outputAmplitude (centeredAnnihilate α (centeredAnnihilate α x)) y l d -
        2 * outputAmplitude (centeredAnnihilate α x) (centeredAnnihilate α y) l d +
        outputAmplitude x (centeredAnnihilate α (centeredAnnihilate α y)) l d) / 2 := by
  unfold transformBeamArray secondCenteredArray outputAmplitude
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  ring

theorem darkMean_eq_transformedCenteredArray (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ) (α : ℂ) :
    darkMean weight state =
      averagedOutputNormSq weight (fun copies =>
        transformBeamArray (firstCenteredArray α (state copies.1) (state copies.2))) := by
  rw [darkMean_eq_centeredOutputNormSq weight state α]
  congr 1
  funext copies light dark
  exact (transform_firstCenteredArray α (state copies.1) (state copies.2) light dark).symm

theorem darkFactorialMoment_eq_transformedCenteredArray (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ)
    (α : ℂ) :
    darkFactorialMoment weight state =
      averagedOutputNormSq weight (fun copies =>
        transformBeamArray (secondCenteredArray α (state copies.1) (state copies.2))) := by
  rw [darkFactorialMoment_eq_centeredOutputNormSq weight state α]
  congr 1
  funext copies light dark
  exact (transform_secondCenteredArray α (state copies.1) (state copies.2) light dark).symm

end

end TwoBE2
