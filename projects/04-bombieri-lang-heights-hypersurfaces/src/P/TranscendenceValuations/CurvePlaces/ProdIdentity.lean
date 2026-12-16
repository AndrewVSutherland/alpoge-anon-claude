import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.ExistsNumberFieldFinrank
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UniformPoints.IdsLeSelfAddTheory.Y
open BoundedComplexity UniformPoints.W
theorem prodIdentity_5 (differentiableOnIdentity : UniformPoints.Y.StdSubgroupCondition) (mNePolynomial : BoundedComplexity.MvPolynomialTotalDegreeCondition_3) (idsInProof : BoundedComplexity.SubringIdealCondition) (ids : BoundedComplexity.AlgebraicIndependentMatrixCondition) (totalDegreeIffEval : UniformBounds.SubringContainsSpecialLinear_2) : UniformPoints.Y.TightValInvCornerData := by
  obtain ⟨C, hC, differentiableOnIdentity⟩ := differentiableOnIdentity
  refine ⟨fun g => U 4 (C (U 40 (g + g)) + U 40 (g + g)), fun g => ?_, fun g K σ _ _ _ w s gt nb => ?_⟩
  · have a := Bd.eNNRealIdentity (k := 19) (UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 40 (g + g)) (.add (j := 0) (x := g) .subInProof_2 .subInProof_2)
    exact (Bd.eNNRealIdentity (UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.addBound_29 4 _) (.add (.eNNRealIdentity (hC _) a) (a.mono (Nat.le_add_left _ _)))).mono
  · have l : g ≤ U 40 (g + g) := le_self_add.trans (xBound_3 _ _)
    have l1 : U 1 g ≤ U 40 (g + g) := monotoneLe
    let e := (Fintype.equivFin σ).symm
    obtain ⟨E, _, _, n, x, T, a1, a2, a3, a4Impl, i, h⟩ := cardIdentity ids totalDegreeIffEval s gt nb e
    obtain ⟨P, p1, p2, p3Impl⟩ := ackMembership mNePolynomial idsInProof (f := e ∘ T) (g := C (U 40 (g + g)) + U 40 (g + g)) i (s.1.trans (l.trans le_add_self))
    refine ⟨P, p1, p2, fun y m le => p3Impl y ?_⟩
    obtain ⟨F, _, _, φ, f1, f2, f3Impl, f4⟩ := existsNumberFieldFinrank g
    choose y' hy using fun i => f3Impl _ (m (e i))
    refine (differentiableOnIdentity _ E _ (s.1.trans l) _ x T a1 a2 a3 a4Impl F y' (f1.trans l1) (f2.trans l1) (h y le F φ y' (funext hy))).imp (fun a => ?_) fun a => ?_
    · have := GrpLeadingCoeffNeZeroTheory.monotoneInProof_8 (le_self_add (b := U 40 (g + g))) (GrpLeadingCoeffNeZeroTheory.AlgImpl.exceptionalInProof_7 φ a)
      rwa [show φ ∘ y' ∘ T = y ∘ e ∘ T from funext fun i => hy (T i)] at this
    · have := f4 (y' (T 0)) (C (U 40 (g + g)) + U 40 (g + g)) (l.trans le_add_self) ((a _).trans (Nat.cast_le.2 le_self_add))
      rwa [hy] at this
end UniformPoints.IdsLeSelfAddTheory.Y
