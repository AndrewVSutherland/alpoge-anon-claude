module
public import P.VarietiesOverNumberFields.ProjBasicOpens.OpensConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneousIdealLeBot :
    ¬HomogeneousIdeal.irrelevant submoduleMvPolynomial_5 ≤ ⊥ := by
  intro h
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ HomogeneousIdeal.irrelevant submoduleMvPolynomial_5 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_ne submoduleMvPolynomial_5 (mvPolynomialMembership_5 0) one_ne_zero]
  have hbot : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ (⊥ : HomogeneousIdeal submoduleMvPolynomial_5).toIdeal :=
    h hX
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hbot
  exact X_ne_zero 0 hbot

private noncomputable def projectiveSpectrum : ProjectiveSpectrum submoduleMvPolynomial_5 where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le := homogeneousIdealLeBot

private theorem closureEqUniv :
    closure ({projectiveSpectrum} : Set (ProjectiveSpectrum submoduleMvPolynomial_5)) = Set.univ := by
  refine Set.eq_univ_of_forall fun y ↦ ?_
  rw [← ProjectiveSpectrum.le_iff_mem_closure, ← ProjectiveSpectrum.as_ideal_le_as_ideal]
  exact bot_le

private theorem irreducibleSpaceInProof : IrreducibleSpace schemeInProof_2 := by
  rw [irreducibleSpace_def]
  have h := (isIrreducible_singleton (x := projectiveSpectrum)).closure
  rw [closureEqUniv] at h
  exact h

private theorem rootIsReduced_2 (x : schemeInProof_2) :
    _root_.IsReduced (schemeInProof_2.presheaf.stalk x) := by
  have : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime
  have : _root_.IsReduced
      (HomogeneousLocalization.AtPrime submoduleMvPolynomial_5 x.asHomogeneousIdeal.toIdeal) :=
    isReduced_of_injective (algebraMap _ (Localization.AtPrime x.asHomogeneousIdeal.toIdeal))
      (HomogeneousLocalization.val_injective _)
  exact isReduced_of_injective (Proj.stalkIso submoduleMvPolynomial_5 x).hom.hom
    (Proj.stalkIso submoduleMvPolynomial_5 x).commRingCatIsoToRingEquiv.injective

theorem irreducibleSpaceAlgebraicGeometry : IsIntegralSchemeCondition_5 := by
  have := irreducibleSpaceInProof
  have : AlgebraicGeometry.IsReduced schemeInProof_2 :=
    @isReduced_of_isReduced_stalk _ rootIsReduced_2
  exact isIntegral_of_irreducibleSpace_of_isReduced schemeInProof_2

end Arithmetic.V.SchemeSetting
