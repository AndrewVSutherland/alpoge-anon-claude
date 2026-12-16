module
public import P.EffectiveVojtaInequality.DegreeOneTransfer.ArithmeticVariantsCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

namespace PrimeDenCondition_3

theorem evalIdentity_225 {R S σ : Type} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]
    (f : R →+* WittVector p S) (z : σ → WittVector p S) (P : MvPolynomial σ R) :
    (eval₂ f z P).coeff 0 = eval₂ (WittVector.constantCoeff.comp f) (fun a => (z a).coeff 0) P := by
  have h := hom_eval₂ P f WittVector.constantCoeff z
  simpa [WittVector.constantCoeff_apply] using h

theorem aevalIdentityEqEval_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β : Type} (hn : 0 < n)
    (den : MvPolynomial α (WittVector p K)) (y : α ⊕ β → WittVector p K) :
    ev K (fun _ : α ⊕ β => n) y ((mvPolynomialWittVector p K (fun a => aevalIdentity p _ K (.inl a)) den).coeff 0) =
      (eval (y ∘ Sum.inl) den).coeff 0 := by
  rw [mvPolynomialWittVector, coe_eval₂Hom, evalIdentity_225, ← AlgHom.coe_toRingHom, hom_eval₂, MvPolynomial.eval,
    coe_eval₂Hom, evalIdentity_225]
  congr 1
  · ext c
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
  · funext a
    simp only [aevalIdentity, WittVector.coeff_mk, hn, dite_true, ev, Function.comp_apply, AlgHom.coe_toRingHom]
    exact aeval_X _ _

end PrimeDenCondition_3

open PrimeDenCondition_3 in
theorem denKey : PrimeDenCondition_3 := by
  intro p _ K _ n α β den x hn hx hEqInProof_34
  have key := congrArg (ev K (fun _ : α ⊕ β => n) (Sum.elim x 0)) hEqInProof_34
  rw [aevalIdentityInl, map_pow, aevalIdentityEqEval_2 p K n hn, map_zero] at key
  exact pow_ne_zero _ hx key

end Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData
