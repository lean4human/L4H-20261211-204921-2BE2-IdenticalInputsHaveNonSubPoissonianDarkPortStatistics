import Mathlib

open Polynomial
open scoped BigOperators

namespace BeamIsometry

/-- The unnormalized signed binomial sum in the frozen amplitudes. -/
def kernel (N p dark : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (dark+1),
    (-1:ℝ)^(dark-j)*(Nat.choose p j:ℝ)*(Nat.choose (N-p) (dark-j):ℝ)

abbrev Poly := Polynomial ℝ
abbrev BiPoly := Polynomial Poly

noncomputable def gen (N p : ℕ) : Poly := (1+X)^p*(1-X)^(N-p)

/-- Coefficients of a linear binomial, including degrees larger than n. -/
theorem coeff_linear_binomial {R : Type*} [CommSemiring R] (a : R) (n k : ℕ) :
    ((C a*X+1)^n).coeff k = a^k*(n.choose k:R) := by
  rw [add_pow,finsetSum_coeff]
  simp only [one_pow,mul_one,mul_pow,← C_pow,coeff_mul_natCast,coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k,ite_eq_left rfl]
  · intro j _ hj
    simp [Ne.symm hj]
  · intro hk
    have hk' : n < k := by simpa [Finset.mem_range] using hk
    simp [Nat.choose_eq_zero_of_lt hk']

theorem coeff_one_sub_X_pow (n k : ℕ) :
    ((1-X:Poly)^n).coeff k = (-1:ℝ)^k*(n.choose k:ℝ) := by
  have h : (1-X:Poly) = C (-1)*X+1 := by simp; ring
  rw [h,coeff_linear_binomial]

theorem gen_coeff (N p dark : ℕ) :
    (gen N p).coeff dark = kernel N p dark := by
  rw [gen,kernel,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_one_add_X_pow,coeff_one_sub_X_pow]
  apply Finset.sum_congr rfl
  intro j _
  ring

noncomputable def pairGen (N p : ℕ) : BiPoly :=
  C (gen N p)*(gen N p).map (C : ℝ →+* Poly)

theorem pairGen_powers (N p : ℕ) :
    pairGen N p =
      (C (1+X:Poly)*(1+X:BiPoly))^p *
        (C (1-X:Poly)*(1-X:BiPoly))^(N-p) := by
  simp only [pairGen,gen,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,
    Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,map_mul,map_pow,mul_pow]
  ring

/-- The binomial generating identity for the entire occupation sector. -/
theorem pairGen_sum (N : ℕ) :
    (∑ p ∈ Finset.range (N+1), (N.choose p:BiPoly)*pairGen N p) =
      (2*(C (X:Poly)*X+1))^N := by
  let A : BiPoly := C (1+X:Poly)*(1+X:BiPoly)
  let B : BiPoly := C (1-X:Poly)*(1-X:BiPoly)
  have hadd : A+B=2*(C (X:Poly)*X+1) := by
    unfold A B
    simp [map_add,map_sub]
    ring
  rw [← hadd,add_pow]
  apply Finset.sum_congr rfl
  intro p _
  rw [pairGen_powers]
  change _ * (A^p*B^(N-p)) = _
  ring

theorem pairGen_coeff (N p d e : ℕ) :
    ((pairGen N p).coeff d).coeff e = kernel N p d * kernel N p e := by
  rw [pairGen,coeff_C_mul,coeff_map]
  simp [coeff_mul_C,gen_coeff,mul_comm]

/-- Weighted Krawtchouk orthogonality for all nonnegative total occupations. -/
theorem weighted_orthogonality (N d e : ℕ) :
    (∑ p ∈ Finset.range (N+1), (N.choose p:ℝ)*kernel N p d*kernel N p e) =
      if d=e then (2:ℝ)^N*(N.choose d:ℝ) else 0 := by
  have h := congrArg (fun P : BiPoly => (P.coeff d).coeff e) (pairGen_sum N)
  have hl (p : ℕ) :
      (((N.choose p:BiPoly)*pairGen N p).coeff d).coeff e =
        (N.choose p:ℝ)*kernel N p d*kernel N p e := by
    rw [← C_eq_natCast,coeff_C_mul]
    rw [mul_comm,coeff_mul_natCast]
    rw [pairGen_coeff]
    ring
  have hr :
      (((2*(C (X:Poly)*X+1):BiPoly)^N).coeff d).coeff e =
        if d=e then (2:ℝ)^N*(N.choose d:ℝ) else 0 := by
    rw [show (2:BiPoly) = C (C (2:ℝ)) by rw [C_ofNat,C_ofNat], mul_pow,← C_pow,coeff_C_mul,coeff_linear_binomial]
    rw [← C_pow,coeff_C_mul,coeff_mul_natCast,coeff_X_pow]
    by_cases hde : d=e
    · subst e
      simp
    · simp [hde,Ne.symm hde]
  simpa only [finsetSum_coeff,hl,hr] using h


end BeamIsometry
