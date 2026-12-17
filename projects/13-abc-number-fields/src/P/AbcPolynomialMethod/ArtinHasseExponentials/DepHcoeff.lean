import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory
  ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory MvPolynomial

namespace PrimeDepCondition_26

theorem wittVectorIdentity_119 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem wittVectorIdentity_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [wittVector_28, Function.iterate_succ_apply] at ih ⊢
    rw [ih, wittVectorIdentity_119]

end PrimeDepCondition_26

theorem depHcoeff_2 (h : PrimeDepCondition_13) : PrimeDepCondition_26 := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc hCutEqMin hf hT hcoeff hvalImpl
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : elimInr dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.appIdentity_2 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hCutEqMin I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : submoduleInProof_113 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iteratedPreimageIff ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : iteratedPreimage p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hCutEqMin I β hI
    rw [map_zero]
    exact hb ((iteratedPreimageIff ht).1 hx)
  · rw [← hvalImpl x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (elimInrDep dep) c A (valueEqZero_53 K) (Pt.map (algebraMap K A) x) β i (n β i), PrimeDepCondition_26.wittVectorIdentity_49]
    rfl

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
