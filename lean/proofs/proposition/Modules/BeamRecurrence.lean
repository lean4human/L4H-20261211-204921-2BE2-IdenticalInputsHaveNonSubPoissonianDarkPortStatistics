import Mathlib

open scoped BigOperators Polynomial
open Polynomial

namespace TwoBE2

noncomputable def signedBinomial (dark firstInput secondInput : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (dark + 1),
    (-1 : ℝ) ^ (dark - j) * (Nat.choose firstInput j : ℝ) *
      (Nat.choose secondInput (dark - j) : ℝ)

noncomputable def beamNormalization (light dark firstInput secondInput : ℕ) : ℝ :=
  Real.sqrt (((Nat.factorial light : ℝ) * (Nat.factorial dark : ℝ)) /
    ((Nat.factorial firstInput : ℝ) * (Nat.factorial secondInput : ℝ))) /
      (Real.sqrt 2) ^ (light + dark)

noncomputable def beamCoefficient (light dark firstInput secondInput : ℕ) : ℝ :=
  beamNormalization light dark firstInput secondInput * signedBinomial dark firstInput secondInput

noncomputable def outputAmplitude (x y : ℕ → ℂ) (light dark : ℕ) : ℂ :=
  ∑ firstInput ∈ Finset.range (light + dark + 1),
    let secondInput := light + dark - firstInput
    (beamCoefficient light dark firstInput secondInput : ℂ) * x firstInput * y secondInput

noncomputable def annihilate (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  (Real.sqrt (n + 1 : ℝ) : ℂ) * x (n + 1)

private theorem coeff_linear_pow (r : ℝ) (n m : ℕ) :
    ((1 + C r * X) ^ n).coeff m = r ^ m * (n.choose m : ℝ) := by
  rw [add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, one_pow, mul_one, mul_pow, ← map_pow, ← C_eq_natCast,
    coeff_mul_C, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · intro hm
    have h : n + 1 ≤ m := by simpa only [Finset.mem_range, not_lt] using hm
    simp [Nat.choose_eq_zero_of_lt h]

private theorem coeff_one_sub_X_pow (n m : ℕ) :
    (((1 : ℝ[X]) - X) ^ n).coeff m = (-1 : ℝ) ^ m * n.choose m := by
  simpa only [map_neg, C_1, neg_mul, one_mul, sub_eq_add_neg] using coeff_linear_pow (-1) n m

theorem signedBinomial_eq_coefficient (dark firstInput secondInput : ℕ) :
    signedBinomial dark firstInput secondInput =
      (((1 + X) ^ firstInput * (1 - X) ^ secondInput : ℝ[X])).coeff dark := by
  unfold signedBinomial
  rw [coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  simp only [coeff_one_add_X_pow, coeff_one_sub_X_pow]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℝ) ^ (dark - j) * (firstInput.choose j : ℝ) * (secondInput.choose (dark - j) : ℝ)
    = (firstInput.choose j : ℝ) * ((-1 : ℝ) ^ (dark - j) * (secondInput.choose (dark - j) : ℝ))
  ring

theorem signedBinomial_derivative (dark firstInput secondInput : ℕ) :
    (dark + 1 : ℝ) * signedBinomial (dark + 1) firstInput secondInput =
      (firstInput : ℝ) * signedBinomial dark (firstInput - 1) secondInput -
        (secondInput : ℝ) * signedBinomial dark firstInput (secondInput - 1) := by
  have h (P Q : ℝ[X]) (m n : ℕ) :
      derivative (P ^ m * Q ^ n) =
        C (m : ℝ) * (P ^ (m - 1) * Q ^ n) * derivative P +
          C (n : ℝ) * (P ^ m * Q ^ (n - 1)) * derivative Q := by
    rw [derivative_mul, derivative_pow, derivative_pow]
    ring
  have hderiv := congrArg (fun P : ℝ[X] => P.coeff dark)
    (h (1 + X) (1 - X) firstInput secondInput)
  simp only [coeff_derivative, derivative_add, derivative_one, derivative_X, zero_add,
    derivative_sub, zero_sub, mul_one, mul_neg, coeff_add, coeff_neg, coeff_C_mul] at hderiv
  simp only [signedBinomial_eq_coefficient]
  linarith

private noncomputable def factorialRoot (n : ℕ) : ℝ := Real.sqrt (n.factorial : ℝ)

private theorem factorialRoot_ne_zero (n : ℕ) : factorialRoot n ≠ 0 := by
  exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n))

private theorem factorialRoot_succ (n : ℕ) :
    factorialRoot (n + 1) = Real.sqrt (n + 1 : ℝ) * factorialRoot n := by
  simp only [factorialRoot, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.sqrt_mul (by positivity)]

private theorem beamNormalization_eq (l d m n : ℕ) :
    beamNormalization l d m n =
      (factorialRoot l * factorialRoot d) /
        ((factorialRoot m * factorialRoot n) * (Real.sqrt 2) ^ (l + d)) := by
  simp only [beamNormalization, factorialRoot]
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  rw [div_div]

private theorem normalization_dark_succ (l d m n : ℕ) :
    Real.sqrt (d + 1 : ℝ) * beamNormalization l (d + 1) m n =
      ((d + 1 : ℝ) * beamNormalization l d m n) / Real.sqrt 2 := by
  simp only [beamNormalization_eq, factorialRoot_succ, ← Nat.add_assoc, pow_succ]
  have h := Real.sq_sqrt (show 0 ≤ (d + 1 : ℝ) by positivity)
  have hd : Real.sqrt (d + 1 : ℝ) * Real.sqrt (d + 1 : ℝ) = d + 1 := by
    simpa only [pow_two] using h
  calc
    _ = (Real.sqrt (d + 1 : ℝ) * Real.sqrt (d + 1 : ℝ)) *
          (factorialRoot l * factorialRoot d) /
        ((factorialRoot m * factorialRoot n) * ((Real.sqrt 2) ^ (l + d) * Real.sqrt 2)) := by ring
    _ = _ := by rw [hd]; ring

private theorem normalization_first_prev (l d m n : ℕ) :
    Real.sqrt (m : ℝ) * beamNormalization l d (m - 1) n =
      (m : ℝ) * beamNormalization l d m n := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [beamNormalization_eq, Nat.succ_sub_one, factorialRoot_succ, Nat.cast_succ]
    have hs : Real.sqrt (m + 1 : ℝ) ≠ 0 := by positivity
    have hm : factorialRoot m ≠ 0 := factorialRoot_ne_zero m
    have hn : factorialRoot n ≠ 0 := factorialRoot_ne_zero n
    have htwo : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (show 0 ≤ (m + 1 : ℝ) by positivity)]

private theorem normalization_second_prev (l d m n : ℕ) :
    Real.sqrt (n : ℝ) * beamNormalization l d m (n - 1) =
      (n : ℝ) * beamNormalization l d m n := by
  have h (m n : ℕ) : beamNormalization l d m n = beamNormalization l d n m := by
    simp only [beamNormalization, mul_comm (Nat.factorial m : ℝ) (Nat.factorial n : ℝ)]
  rw [h m (n - 1), normalization_first_prev, h n m]

theorem beamCoefficient_dark_succ (l d m n : ℕ) :
    Real.sqrt (d + 1 : ℝ) * beamCoefficient l (d + 1) m n =
      (Real.sqrt (m : ℝ) * beamCoefficient l d (m - 1) n -
        Real.sqrt (n : ℝ) * beamCoefficient l d m (n - 1)) / Real.sqrt 2 := by
  simp only [beamCoefficient, ← mul_assoc, normalization_dark_succ, normalization_first_prev,
    normalization_second_prev]
  calc
    _ = (beamNormalization l d m n / Real.sqrt 2) *
          ((d + 1 : ℝ) * signedBinomial (d + 1) m n) := by ring
    _ = _ := by rw [signedBinomial_derivative]; ring

theorem outputAmplitude_dark_annihilation (x y : ℕ → ℂ) (l d : ℕ) :
    (Real.sqrt (d + 1 : ℝ) : ℂ) * outputAmplitude x y l (d + 1) =
      (outputAmplitude (annihilate x) y l d - outputAmplitude x (annihilate y) l d) /
        (Real.sqrt 2 : ℂ) := by
  let total := l + d
  let leftTerm (m : ℕ) :=
    (Real.sqrt (m : ℝ) : ℂ) * (beamCoefficient l d (m - 1) (total + 1 - m) : ℂ) *
      x m * y (total + 1 - m)
  let rightTerm (m : ℕ) :=
    (Real.sqrt ((total + 1 - m : ℕ) : ℝ) : ℂ) *
      (beamCoefficient l d m ((total + 1 - m) - 1) : ℂ) * x m * y (total + 1 - m)
  have hleft : (∑ m ∈ Finset.range (total + 2), leftTerm m) = outputAmplitude (annihilate x) y l d := by
    rw [Finset.sum_range_succ', show leftTerm 0 = 0 by simp [leftTerm], add_zero]
    unfold outputAmplitude
    apply Finset.sum_congr rfl
    intro m _
    simp only [leftTerm, total, Nat.add_sub_add_right, Nat.add_one_sub_one, annihilate, Nat.cast_add,
      Nat.cast_one]
    ring
  have hright : (∑ m ∈ Finset.range (total + 2), rightTerm m) = outputAmplitude x (annihilate y) l d := by
    rw [Finset.sum_range_succ, show rightTerm (total + 1) = 0 by simp [rightTerm], add_zero]
    unfold outputAmplitude
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : m ≤ total := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hm
    have hh : total + 1 - m = total - m + 1 := Nat.succ_sub hm'
    simp only [rightTerm, hh, Nat.add_one_sub_one, annihilate, Nat.cast_add, Nat.cast_one]
    change _ = (beamCoefficient l d m (total - m) : ℂ) * x m *
      ((Real.sqrt ((total - m : ℕ) + 1 : ℝ) : ℂ) * y (total - m + 1))
    ring
  rw [← hleft, ← hright, ← Finset.sum_sub_distrib, Finset.sum_div]
  unfold outputAmplitude
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hc := congrArg Complex.ofReal (beamCoefficient_dark_succ l d m (total + 1 - m))
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_mul] at hc
  change ((Real.sqrt (d + 1 : ℝ) : ℂ) * ((beamCoefficient l (d + 1) m (total + 1 - m) : ℂ) *
    x m * y (total + 1 - m))) = _
  rw [← mul_assoc, ← mul_assoc, hc]
  dsimp only [leftTerm, rightTerm]
  ring

theorem outputAmplitude_attenuate (s : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    outputAmplitude (fun n => s ^ n * x n) (fun n => s ^ n * y n) l d =
      s ^ (l + d) * outputAmplitude x y l d := by
  unfold outputAmplitude
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ l + d := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hm
  rw [show s ^ (l + d) = s ^ m * s ^ (l + d - m) by
    rw [← pow_add, Nat.add_sub_of_le hm']]
  ring

noncomputable def centeredAnnihilate (α : ℂ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  annihilate x n - α * x n

private theorem outputAmplitude_center_left (α : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    outputAmplitude (centeredAnnihilate α x) y l d =
      outputAmplitude (annihilate x) y l d - α * outputAmplitude x y l d := by
  unfold outputAmplitude
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [centeredAnnihilate]
  ring

private theorem outputAmplitude_center_right (α : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    outputAmplitude x (centeredAnnihilate α y) l d =
      outputAmplitude x (annihilate y) l d - α * outputAmplitude x y l d := by
  unfold outputAmplitude
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m _
  simp only [centeredAnnihilate]
  ring

/-- Applying a common scalar shift to the two annihilators leaves their difference unchanged. -/
theorem outputAmplitude_dark_centered (α : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    (Real.sqrt (d + 1 : ℝ) : ℂ) * outputAmplitude x y l (d + 1) =
      (outputAmplitude (centeredAnnihilate α x) y l d -
        outputAmplitude x (centeredAnnihilate α y) l d) / (Real.sqrt 2 : ℂ) := by
  rw [outputAmplitude_dark_annihilation, outputAmplitude_center_left, outputAmplitude_center_right]
  ring

/-- The second dark annihilation has the coefficients (1,-2,1) of the centered difference. -/
theorem outputAmplitude_dark_centered_twice (α : ℂ) (x y : ℕ → ℂ) (l d : ℕ) :
    (Real.sqrt (d + 1 : ℝ) : ℂ) * (Real.sqrt ((d + 1 : ℕ) + 1 : ℝ) : ℂ) *
      outputAmplitude x y l (d + 1 + 1) =
      (outputAmplitude (centeredAnnihilate α (centeredAnnihilate α x)) y l d -
        2 * outputAmplitude (centeredAnnihilate α x) (centeredAnnihilate α y) l d +
        outputAmplitude x (centeredAnnihilate α (centeredAnnihilate α y)) l d) / 2 := by
  let r : ℂ := Real.sqrt 2
  have hr : r ^ 2 = 2 := by
    rw [show r = (Real.sqrt 2 : ℂ) from rfl, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mul_assoc, outputAmplitude_dark_centered α x y l (d + 1)]
  rw [← mul_div_assoc, mul_sub, outputAmplitude_dark_centered α (centeredAnnihilate α x) y l d,
    outputAmplitude_dark_centered α x (centeredAnnihilate α y) l d]
  change (_ / r - _ / r) / r = _
  rw [← sub_div, div_div, ← pow_two, hr]
  ring

end TwoBE2
