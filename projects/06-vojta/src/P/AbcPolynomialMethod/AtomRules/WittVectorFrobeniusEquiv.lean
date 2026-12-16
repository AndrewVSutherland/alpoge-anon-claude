import P.AbcPolynomialMethod.AtomRules.ArithmeticAllDegreesFormCondition

namespace Arithmetic.AllDegreesForm

open ArithmeticProofFramework

variable {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]

variable (p) in
private noncomputable abbrev wittVectorFrobeniusEquiv_2 : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p :=
  (WittVector.frobeniusEquiv p (ResidueGeometry.PrimeFieldClosure p)).symm

variable (p) in
noncomputable def wittVectorFrobeniusEquiv (n : ℕ) (τ : R →+* WittVectorSubfieldCarrier p) : R →+* WittVectorSubfieldCarrier p :=
  (((WittVector.frobeniusEquiv p (ResidueGeometry.PrimeFieldClosure p)).symm : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p) ^ (n - 1)).comp τ

theorem isUnitInProof_37 {n : ℕ} {τ : R →+* WittVectorSubfieldCarrier p} {x : R} (h : IsUnit (τ x)) :
    IsUnit (wittVectorFrobeniusEquiv p n τ x) :=
  h.map (wittVectorFrobeniusEquiv_2 p ^ (n - 1))

private theorem wittVectorEqZ (k : ℕ) (z : WittVectorSubfieldCarrier p) :
    WittVector.frobenius^[k] ((wittVectorFrobeniusEquiv_2 p ^ k) z) = z := by
  rw [RingHom.coe_pow]
  exact Function.LeftInverse.iterate
    (WittVector.frobeniusEquiv p (ResidueGeometry.PrimeFieldClosure p)).apply_symm_apply k z

theorem wittVectorIdentity_57 {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    (τ : R →+* WittVectorSubfieldCarrier p) (q e : ℕ) (x : R) (y : WittVectorSubfieldCarrier p)
    (h : (q : WittVectorSubfieldCarrier p) ^ e * y = WittVector.frobenius^[n - d] (wittVectorFrobeniusEquiv p n τ x)) :
    (q : WittVectorSubfieldCarrier p) ^ e * WittVector.frobenius^[d - 1] y = τ x := by
  have h' := congrArg WittVector.frobenius^[d - 1] h
  rw [← Function.iterate_add_apply, show d - 1 + (n - d) = n - 1 by omega, wittVectorFrobeniusEquiv,
    RingHom.comp_apply, wittVectorEqZ] at h'
  rw [← h', ← RingHom.coe_pow, map_mul, map_pow, map_natCast]

end Arithmetic.AllDegreesForm
