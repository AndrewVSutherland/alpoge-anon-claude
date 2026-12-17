import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.RestrictSupportMonomialMemRestrictTheory MvPolynomial

private theorem wittVectorIdentity_49 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (wittVector_28 p i ξ) = wittVector_28 p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, wittVector_28, wittVector_28, wittVectorFrobenius_3, wittVectorFrobenius_3, map_pow,
    WittVector.map_coeff]

theorem depSubsingletonOrNontrivial (h : PrimeDepCondition_13) : PrimeDepCondition_30 := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← depEqRange (fun l i => rangeCoeff_3 c (dep l) (wittVector_28 p i (Pt.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, oneIdentity_81 hc]) hM, depInProof_26, map_prod]
  refine Finset.prod_congr rfl fun β _ => (rangeCoeffIdentity c _ (gen dep K ν : idealMvPowerSeries K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : idealMvPowerSeries K dep →+* A).comp (C : K →+* idealMvPowerSeries K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : idealMvPowerSeries K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, wittVectorIdentity_49, RingHom.coe_coe, genIdentity_19]
  rfl

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
