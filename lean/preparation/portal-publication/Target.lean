import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (weight : ℕ → ℝ) (state : ℕ → ℕ → ℂ),
    (∀ i, 0 ≤ weight i) →
    HasSum weight 1 →
    (∀ i, HasSum (fun n => ‖state i n‖ ^ 2) (1 : ℝ)) →
    let beamCoefficient (light dark firstInput secondInput : ℕ) : ℝ :=
      let normalization :=
        Real.sqrt
          (((Nat.factorial light : ℝ) * (Nat.factorial dark : ℝ)) /
            ((Nat.factorial firstInput : ℝ) * (Nat.factorial secondInput : ℝ))) /
          (Real.sqrt 2) ^ (light + dark)
      normalization *
        Finset.sum (Finset.range (dark + 1)) (fun j =>
          (-1 : ℝ) ^ (dark - j) * (Nat.choose firstInput j : ℝ) *
            (Nat.choose secondInput (dark - j) : ℝ))
    let outputAmplitude (i j light dark : ℕ) : ℂ :=
      Finset.sum (Finset.range (light + dark + 1)) (fun firstInput =>
        let secondInput := light + dark - firstInput
        Complex.ofReal (beamCoefficient light dark firstInput secondInput) *
          state i firstInput * state j secondInput)
    let probability (dark : ℕ) : ENNReal :=
      tsum (fun copies : ℕ × ℕ =>
        tsum (fun light : ℕ =>
          ENNReal.ofReal
            (weight copies.1 * weight copies.2 *
              ‖outputAmplitude copies.1 copies.2 light dark‖ ^ 2)))
    let mean : ENNReal := tsum (fun n : ℕ => (n : ENNReal) * probability n)
    let factorialMoment : ENNReal :=
      tsum (fun n : ℕ => (n : ENNReal) * ((n - 1 : ℕ) : ENNReal) * probability n)
    mean ^ 2 ≤ factorialMoment
