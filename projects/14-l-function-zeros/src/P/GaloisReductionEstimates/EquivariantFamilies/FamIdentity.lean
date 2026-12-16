module

public import P.GaloisReductionEstimates.EquivariantFamilies.ComapSubmodule
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.PiCongrLeftMapUnivEquivTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem famIdentity {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {Γ : ι → Type} [∀ i, Fintype (Γ i)] (F : ∀ i, FamImpl w (Γ i)) (X : MixedSampleSpace → ∀ i, Γ i) (hX : IsUniformLocal X) :
    (FamImpl.productSubmodules fun k : κ => F (e.symm k)).Y (fun o => Equiv.piCongrLeft' Γ e (X o)) = (FamImpl.productSubmodules F).Y X := by
  classical
  show FamImpl.spanUniv_5 (fun k : κ => F (e.symm k)) (fun o => Equiv.piCongrLeft' Γ e (X o)) = FamImpl.spanUniv_5 F X
  unfold FamImpl.spanUniv_5
  have hMulEqE := (iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX
  have hN : ∀ α, IsPolarToInvariants ((F α).Y fun o => X o α) ∧ IsFixedByStabilizer (fun o => X o α) ((F α).Y fun o => X o α) := fun α =>
    ⟨matrixCondition_4 w.A.prod ((F α).mean _ (hMulEqE.1 α)), (F α).fix _ (hMulEqE.1 α)⟩
  obtain ⟨K, hK, hExpBound_11, -⟩ := matrixConditionMembership hMulEqE.2 hN
  conv_rhs => rw [← Finset.map_univ_equiv e.symm]
  rw [IndepIsDenseTheory.spanIdentity_7 hK e.symm.toEmbedding (fun i _ => hExpBound_11 _)]
  rfl

end ArtinLSeries.RampProfiles.PiCongrLeftMapUnivEquivTheory
