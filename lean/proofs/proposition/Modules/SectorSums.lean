import BeamRecurrence
import SectorIsometry

open Matrix
open scoped BigOperators ENNReal

namespace TwoBE2

/-- A pair of occupations is equivalent to its total and its first occupation. -/
def occupationEquiv : (Σ N : ℕ, Fin (N+1)) ≃ ℕ × ℕ where
  toFun s := (s.2.val,s.1-s.2.val)
  invFun p := ⟨p.1+p.2,⟨p.1,by omega⟩⟩
  left_inv := by
    rintro ⟨N,k⟩
    have h : k.val+(N-k.val)=N := by omega
    apply Sigma.ext h
    exact (Fin.heq_ext_iff (congrArg (fun n : ℕ => n+1) h)).2 rfl
  right_inv := by
    rintro ⟨a,b⟩
    simp

/-- Decompose a nonnegative sum into finite sectors by total occupation. -/
theorem tsum_occupation_first (f : ℕ × ℕ → ℝ≥0∞) :
    (∑' p, f p) = ∑' N : ℕ, ∑ k : Fin (N+1), f (k.val,N-k.val) := by
  calc
    _ = ∑' s : (Σ N : ℕ, Fin (N+1)), f (occupationEquiv s) :=
      (occupationEquiv.tsum_eq f).symm
    _ = _ := by rw [ENNReal.tsum_sigma']; simp [occupationEquiv,tsum_fintype]

/-- The same sector decomposition with the second occupation as index. -/
theorem tsum_occupation_second (f : ℕ × ℕ → ℝ≥0∞) :
    (∑' p, f p) = ∑' N : ℕ, ∑ k : Fin (N+1), f (N-k.val,k.val) := by
  let e := occupationEquiv.trans (Equiv.prodComm ℕ ℕ)
  calc
    _ = ∑' s : (Σ N : ℕ, Fin (N+1)), f (e s) := (e.tsum_eq f).symm
    _ = _ := by rw [ENNReal.tsum_sigma']; simp [e,occupationEquiv,tsum_fintype]

/-- The beam splitter on an arbitrary array. Every coefficient uses a finite sum. -/
noncomputable def beamTransform (z : ℕ × ℕ → ℂ) (ld : ℕ × ℕ) : ℂ :=
  ∑ p ∈ Finset.range (ld.1+ld.2+1),
    (beamCoefficient ld.1 ld.2 p (ld.1+ld.2-p):ℂ) * z (p,ld.1+ld.2-p)

/-- The coefficient definitions of the two accepted modules agree exactly. -/
theorem beamCoefficient_eq_isometry (l d p q : ℕ) :
    beamCoefficient l d p q = BeamIsometry.beamCoefficient l d p q := rfl

/-- The output coefficient on a fixed sector is the checked finite matrix product. -/
theorem beamTransform_sector (z : ℕ × ℕ → ℂ) (N : ℕ) (d : Fin (N+1)) :
    beamTransform z (N-d.val,d.val) =
      (BeamIsometry.complexSector N *ᵥ (fun p => z (p.val,N-p.val))) d := by
  have h : N-d.val+d.val=N := Nat.sub_add_cancel (by omega)
  unfold beamTransform
  simp only [h,Matrix.mulVec,dotProduct,BeamIsometry.complexSector_entry,
    ← beamCoefficient_eq_isometry]
  exact (Fin.sum_univ_eq_sum_range
    (fun p : ℕ => (beamCoefficient (N-d.val) d.val p (N-p):ℂ)*z (p,N-p)) (N+1)).symm

/-- The normalized finite sector equality in the extended nonnegative reals. -/
theorem beamTransform_sector_norm_square (z : ℕ × ℕ → ℂ) (N : ℕ) :
    (∑ d : Fin (N+1), ENNReal.ofReal (‖beamTransform z (N-d.val,d.val)‖^2)) =
      ∑ p : Fin (N+1), ENNReal.ofReal (‖z (p.val,N-p.val)‖^2) := by
  have h := congrArg ENNReal.ofReal
    (BeamIsometry.complexSector_norm_square N (fun p => z (p.val,N-p.val)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at h
  simpa only [beamTransform_sector] using h

/-- Conservation of the summed squared norm, allowing the value infinity. -/
theorem beamTransform_tsum_norm_square (z : ℕ × ℕ → ℂ) :
    (∑' ld : ℕ × ℕ, ENNReal.ofReal (‖beamTransform z ld‖^2)) =
      ∑' pq : ℕ × ℕ, ENNReal.ofReal (‖z pq‖^2) := by
  rw [tsum_occupation_second (fun ld => ENNReal.ofReal (‖beamTransform z ld‖^2)),
    tsum_occupation_first (fun pq => ENNReal.ofReal (‖z pq‖^2))]
  exact tsum_congr (beamTransform_sector_norm_square z)

/-- The equivalent iterated form used by the frozen output probabilities. -/
theorem beamTransform_iterated_norm_square (z : ℕ × ℕ → ℂ) :
    (∑' d : ℕ, ∑' l : ℕ, ENNReal.ofReal (‖beamTransform z (l,d)‖^2)) =
      ∑' a : ℕ, ∑' b : ℕ, ENNReal.ofReal (‖z (a,b)‖^2) := by
  rw [ENNReal.tsum_comm (f:=fun d l => ENNReal.ofReal (‖beamTransform z (l,d)‖^2)),
    ← ENNReal.tsum_prod,← ENNReal.tsum_prod]
  exact beamTransform_tsum_norm_square z

/-- The array transform specializes to the accepted product amplitude. -/
theorem beamTransform_product (a b : ℕ → ℂ) (l d : ℕ) :
    beamTransform (fun p => a p.1*b p.2) (l,d) = outputAmplitude a b l d := by
  unfold beamTransform outputAmplitude
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- An arbitrary finite linear combination of product arrays is transformed
into the same linear combination of the individual output amplitudes. -/
theorem beamTransform_sum_products {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (a b : ι → ℕ → ℂ) (l d : ℕ) :
    beamTransform (fun p => ∑ r ∈ s, c r*a r p.1*b r p.2) (l,d) =
      ∑ r ∈ s, c r*outputAmplitude (a r) (b r) l d := by
  unfold beamTransform outputAmplitude
  simp only
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- Pair-norm preservation for arbitrary finite linear combinations of products,
using the amplitude definitions of BeamRecurrence. -/
theorem output_sum_products_tsum_norm_square {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (a b : ι → ℕ → ℂ) :
    (∑' ld : ℕ × ℕ, ENNReal.ofReal
      (‖∑ r ∈ s, c r*outputAmplitude (a r) (b r) ld.1 ld.2‖^2)) =
      ∑' pq : ℕ × ℕ, ENNReal.ofReal
        (‖∑ r ∈ s, c r*a r pq.1*b r pq.2‖^2) := by
  have h := beamTransform_tsum_norm_square (fun p => ∑ r ∈ s, c r*a r p.1*b r p.2)
  have hentry (ld : ℕ × ℕ) :
      beamTransform (fun p => ∑ r ∈ s, c r*a r p.1*b r p.2) ld =
        ∑ r ∈ s, c r*outputAmplitude (a r) (b r) ld.1 ld.2 := by
    rcases ld with ⟨l,d⟩
    exact beamTransform_sum_products s c a b l d
  simpa only [hentry] using h

/-- Iterated form with dark occupation first, for the factorial-moment proof. -/
theorem output_sum_products_iterated_norm_square {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (a b : ι → ℕ → ℂ) :
    (∑' d : ℕ, ∑' l : ℕ, ENNReal.ofReal (‖∑ r ∈ s, c r*outputAmplitude (a r) (b r) l d‖^2)) =
      ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (‖∑ r ∈ s, c r*a r p*b r q‖^2) := by
  have h := beamTransform_iterated_norm_square (fun p => ∑ r ∈ s, c r*a r p.1*b r p.2)
  simpa only [beamTransform_sum_products] using h

/-- Direct product-state form for the accepted outputAmplitude definition. -/
theorem outputAmplitude_iterated_norm_square (a b : ℕ → ℂ) :
    (∑' d : ℕ, ∑' l : ℕ, ENNReal.ofReal (‖outputAmplitude a b l d‖^2)) =
      ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (‖a p*b q‖^2) := by
  simpa only [beamTransform_product] using
    beamTransform_iterated_norm_square (fun pq => a pq.1*b pq.2)


end TwoBE2
