import P.PadicFrobeniusMethod.WeightSupportedMatrices.AlgebIdentityAbsLe
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.SubgroupZModModelCondition
import P.PadicFrobeniusMethod.EffectiveSizeLevels.MatrixSubring
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PowerSeries
namespace idealInProof_3
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A : Type} [CommRing A] {Z : MatrixMvPolynomialCondition n A}
end idealInProof_3
theorem matrixSubringAbsLe (elimBound : SubringCountableCondition) : MvPolynomialTopCondition_139 := fun s => by
  obtain ⟨c, c0, g⟩ := matrixSubring_2 s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨p3Impl, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact idealInProof_3.idealIdentity_44 e.tosubmoduleInProof_7 e.v.hp.1 p3Impl (elimBound.2 p e).2.2.1 g
end PureShimura.PowerSeriesExpansions
