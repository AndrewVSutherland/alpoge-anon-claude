import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition
import P.TranscendenceValuations.EffectiveIdealMembership.MemIInfOfMemDom
import P.TranscendenceValuations.EffectiveIdealMembership.Ideal

set_option autoImplicit false
namespace UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
open MvPolynomial
theorem uniformPoints_21 (dom : ErgodicHeights.A.IsAlgClosedDenCondition) (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) (logLeNatAbs : EffectiveDefinability.subalgebraInProof_5.EncArrCondition) (exs : EffectiveDefinability.mvPolynomialDistBound.SubalgebraEndCondition_3) (constantZeroIdeal : EffectiveDefinability.ValuationSubringEvalCondition) (constantZeroDom : EffectiveDefinability.IdealValuationSubringCondition_4) : UniformPoints.ComputableUniformlyCondition := by
  obtain ⟨L⟩ := logLeNatAbs
  refine (SubsemiringDepSubringCondition.IrreducibleOrFactorSubsetSdiffTheory.existsComputableValuationSubring K exs L dom constantZeroIdeal constantZeroDom fun _ _ _ _ => EffectiveDefinability.MemIInfOfMemNoetherianTheory.atTopInProof_22).imp fun g h => ⟨h.1, fun σ ι κ _ _ α π q w l hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact Nat.zero_le _) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin σ) (by rw [Fintype.card_fin]; omega)
  exact SubsemiringDepSubringCondition.IrreducibleOrFactorSubsetSdiffTheory.polynomialIdentity f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ _ le_rfl α _ _ _ (fun a => (totalDegree_rename_le _ _).trans (hq a))
    ((totalDegree_rename_le _ _).trans hw))
end UniformPoints.IrreducibleOrFactorSubsetSdiffTheory
