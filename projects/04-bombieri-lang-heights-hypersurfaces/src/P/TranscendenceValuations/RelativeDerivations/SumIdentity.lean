import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.RelativeDerivations.IdealMemAdjoin
import P.TranscendenceValuations.RelativeDerivations.AckBound

set_option autoImplicit false
set_option linter.all false
namespace UniformPoints.AllUncountableTheory.V
open IntermediateField Set Filter UniformBounds UniformBounds.algebraMapInProof_160 UniformBoundedness.ReductionModP.J PointwiseStopTheory.GrwDenNzTheory
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv
open DynamicalSetting (AlgebraicClosureCarrier)

theorem sumIdentity_20 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (pullIdentity : UniformBounds.CharZeroIsAlgClosedCondition_3) (uniformBounds_3 : UniformBounds.SubringIsAlgebraicCondition) (mulIdentity_75 : UniformPoints.V.UniformBoundsIsTranscendenceBasis) : UniformPoints.V.TrdegCardCondition_2 := by
  intro va Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb hD aMemIntermediateField gt
  have : Algebra.IsAlgebraic ℚ AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨W, hW⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  have top := va (Fintype.card κ) Ω R (y ∘ (Fintype.equivFin κ).symm) (D ∘ (Fintype.equivFin κ).symm) hD.fg aMemIntermediateField
    (hD.tb.comp_equiv _) (Matrix.ext fun a b => (hD.dual _ _).trans
      ((if_congr (Fintype.equivFin κ).symm.apply_eq_iff_eq rfl rfl).trans Matrix.one_apply.symm)) gt _ le_rfl
  have nm := ackBound (Fintype.card κ)
  have analyticAtInProof : 0 < 2 ^ 2 ^ (Fintype.card κ + 12) := Nat.two_pow_pos _
  generalize 2 ^ 2 ^ (Fintype.card κ + 12) = l at top nm analyticAtInProof
  obtain ⟨g, z, g0Impl, hz, tendstoGtAtTop_2, ez⟩ := insertDistinct_2 hD.fg hD.tb (ratFuncSubmodule D l) (eq_top_iff.2 (top.ge.trans (adjoin.mono _ _ _ (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨a, idealMemAdjoin _ ha, b, idealMemAdjoin _ hb, rfl⟩)))) fun sj => submoduleIff_5.2 fun O o => (oneLtValuation o.1 sj o.2).elim
  obtain ⟨s, s1, F, ⟨hF, hM⟩, hh⟩ := mulIdentity_75 Ω R τ κ t y D permInProof_13 tb hD aMemIntermediateField gt W hW z l analyticAtInProof g g0Impl (isTranscendenceBasisElim tb tendstoGtAtTop_2) hz
  obtain ⟨r, ψ, h, li, hψ, h0, h1, H⟩ := sMemEval vEqZero pow pullIdentity permInProof_13 tb hD aMemIntermediateField hW (uniformBounds_3 Ω R hD.fg κ y D hD _).1 s1 hF hh hM
  refine ⟨_, Nat.succ_pos _, nm, r, ψ, aevalDistinct_2 li ez h0 (mul_one h ▸ h1 1 (Or.inl rfl)) fun i => h1 _ (Or.inr ⟨i, rfl⟩), hψ, ?_⟩
  rw [zero_add]
  exact H

end UniformPoints.AllUncountableTheory.V
