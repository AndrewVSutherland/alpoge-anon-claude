import P.FixedDegreeWittMethod.CharacteristicPElimination.MatrixIdentityBound

noncomputable section
namespace Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.AllDegreesForm
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace DataImpl
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : DataImpl p α β κ)

private theorem valuationIdentityEqDen : D.valuationIdentity_4 ∘ Sum.inl = D.denInProof_2 := rfl

private theorem subfieldEqAlgebraMap_2 (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) :
    ev (PrimeFieldClosure p) (fun _ : α => D.n) D.denInProof_2 F = algebraMap _ D.Field F := by
  have h : ev (PrimeFieldClosure p) (fun _ : α => D.n) D.denInProof_2 = IsScalarTower.toAlgHom (PrimeFieldClosure p) (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field := by
    refine MvPolynomial.algHom_ext fun v => ?_
    rw [depEqCoeff, IsScalarTower.coe_toAlgHom', denInProof_2, WittVector.map_coeff]
    simp [aevalIdentity, v.2]
    rfl
  rw [h, IsScalarTower.coe_toAlgHom']

private theorem subfieldEqWittVector_2 (P : MvPolynomial α (WittVectorSubfieldCarrier p)) :
    mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 P =
      WittVector.map (algebraMap (MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) D.Field) (mvPolynomialWittVector p (PrimeFieldClosure p) (aevalIdentity p _ (PrimeFieldClosure p)) P) := by
  rw [mvPolynomialWittVector, mvPolynomialWittVector, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
  congr 1

theorem pullEqSubfield : pull p (PrimeFieldClosure p) D.n .inl D.subfieldInProof_12 = aevalIdentityInl p (PrimeFieldClosure p) D.n (β := β) D.den := by
  have h := congrArg (fun w => WittVector.coeff w 0) (Arithmetic.V.DegreeOneTransfer.RelMemVarsTheory.wittVectorEqEval (p := p) (K := PrimeFieldClosure p) D.n
    (Sum.inl : α → α ⊕ β) id D.den)
  simp only [WittVector.map_coeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, id] at h
  rw [subfieldInProof_12, map_pow, aevalIdentityInl, mvPolynomialWittVector, mvPolynomialWittVector, coe_eval₂Hom, coe_eval₂Hom, MvPolynomial.algebraMap_eq]
  exact congrArg (· ^ p ^ (D.n - 1)) h

theorem subfieldNeZero : (mvPolynomialWittVector p (PrimeFieldClosure p) (D.valuationIdentity_4 ∘ .inl) D.den).coeff 0 ≠ 0 := by
  rw [valuationIdentityEqDen, subfieldEqWittVector_2, WittVector.map_coeff]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 fun h0 => D.hSubfieldNeZero ?_
  rw [← pullEqSubfield, subfieldInProof_12, h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), map_zero]

theorem subfieldEqOne : mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 D.den * D.wittVector_50 = 1 := by
  have : CharP D.Field p :=
    charP_of_injective_algebraMap (algebraMap (PrimeFieldClosure p) D.Field).injective p
  exact Ring.mul_inverse_cancel _ (WittVector.isUnit_of_coeff_zero_ne_zero _ D.subfieldNeZero)

theorem subfieldIdentity_14 (l : β) :
    mvPolynomialWittVector p (PrimeFieldClosure p) (D.valuationIdentity_4 ∘ .inl) D.den * D.valuationIdentity_4 (.inr l) = mvPolynomialWittVector p (PrimeFieldClosure p) (D.valuationIdentity_4 ∘ .inl) (D.num l) := by
  rw [valuationIdentityEqDen, show D.valuationIdentity_4 (.inr l) = D.wittVector_50 * mvPolynomialWittVector p (PrimeFieldClosure p) D.denInProof_2 (D.num l) from rfl,
    ← mul_assoc, subfieldEqOne, one_mul]

theorem subfieldEqAlgebraMap (F : MatrixCoeffCarrier (PrimeFieldClosure p) D.n α) : D.subfieldInProof_22 (pull p (PrimeFieldClosure p) D.n .inl F) = algebraMap _ D.Field F := by
  rw [subfieldInProof_22, (D.primeCharP_2 Sum.inl Sum.inl_injective).2.2.1, valuationIdentityEqDen, subfieldEqAlgebraMap_2]

theorem injectiveGtValuationIdentity : Function.Injective (ev (PrimeFieldClosure p) (fun _ : α => D.n) (D.valuationIdentity_4 ∘ .inl)) := by
  intro F G h
  rw [valuationIdentityEqDen, subfieldEqAlgebraMap_2, subfieldEqAlgebraMap_2] at h
  exact IsFractionRing.injective _ _ h

theorem existsSubmoduleSubfield (h : DepLamCondition p D.n D.den D.num D.ρ D.u (D.τ ∘ .inl) D.γ D.k D.len) :
    ∃ 𝒞 : ℕ → Submodule (PrimeFieldClosure p) D.Field, D.LenSubfieldCondition 𝒞 := by
  obtain ⟨𝒞, h𝒞⟩ := h D.Field D.valuationIdentity_4 D.wittVector_50 D.subfieldEqOne fun _ => rfl
  exact ⟨𝒞, h𝒞⟩

end DataImpl
end Arithmetic.FixedDegree.RelativeFormEffectiveFormCondition
