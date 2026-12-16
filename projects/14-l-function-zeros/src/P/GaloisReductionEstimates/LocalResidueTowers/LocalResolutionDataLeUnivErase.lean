module

public import P.GaloisReductionEstimates.LocalResidueTowers.SubmoduleEqTop
public import P.GaloisReductionEstimates.LocalResidueTowers.AevalIdentityLeAlgebraMap
import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem toFunInvFun_31 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {a : MixedSampleSpace → Γ} {b : MixedSampleSpace → Δ}
    {c : MixedSampleSpace → Θ} (h : IsUniformLocal fun ω => (a ω, b ω, c ω)) : IsUniformLocal (pairVariables b a) := by
  let e : Γ × Δ × Θ ≃ (Δ × Γ) × Θ :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun q => (q.1.2, q.1.1, q.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : IsUniformLocal (pairVariables (pairVariables b a) c) := LevelLift.equivOfBijective h e.bijective
  exact IsUniformLocal.computableGt h2

theorem monotoneInProof_16 {E : LocalResolutionData L} {m r : ℕ} {δ δ' : ℝ} {a : MeasurableBddAboveCarrier L} (h : E.NeZeroSubmoduleCondition m r δ a) (hδ : δ ≤ δ') :
    E.NeZeroSubmoduleCondition m r δ' a := by
  intro q q' _ _ X X' hs hs' hX hX' hp
  exact (h q q' X X' hs hs' hX hX' hp).trans hδ

theorem localResolutionDataLeUnivErase (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b (F.EffectiveFormInjectiveCondition ⊞₂ entropyFiltration E.w.W F.X.V) (E.S.isUnitIffEval F.univErase_2) - F.σ 0 * H F.X.V - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.EffectiveFormInjectiveCondition (E.S.isUnitIffEval F.univErase_2) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := HuLocTheory.submoduleEqTop hH k
  obtain ⟨k₂, c₂, h₂⟩ := HuLocTheory.aevalIdentityLeAlgebraMap hH k
  refine ⟨max k₁ k₂, max c₁ c₂, fun E hE F hR => ?_⟩
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hZp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hZImpl
  have hR₁ : E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k₁)⁻¹ (E.coneAckMembershipNe F.v) :=
    monotoneInProof_16 hR (inv_anti₀ (pow_pos hZp _) (pow_le_pow_right₀ hZImpl (le_max_left _ _)))
  have hR₂ : E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k₂)⁻¹ (E.coneAckMembershipNe F.v) :=
    monotoneInProof_16 hR (inv_anti₀ (pow_pos hZp _) (pow_le_pow_right₀ hZImpl (le_max_right _ _)))
  have hU : IsUniformLocal (pairVariables F.X.V F.X.submoduleExpIdentity_2) := toFunInvFun_31 F.X.valuationIdentity_2
  obtain ⟨u', hp, ihInProof_2, hfix, edgeInProof_6⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) hU 1
  rw [one_smul] at ihInProof_2 hfix edgeInProof_6
  have a := h₁ E (hE.mono (le_max_left _ _)) F hR₁ u' hp ihInProof_2 hfix edgeInProof_6
  have b := h₂ E (hE.mono (le_max_right _ _)) F hR₂ u' hp ihInProof_2 hfix edgeInProof_6
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisLtOfLtOfLeTheory

end
