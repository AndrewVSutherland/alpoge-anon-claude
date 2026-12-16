module

public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SubStep
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StepCondition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinLSeries.InvInvInvNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

theorem existsSupportMonomialZIdentity {Γ : Type} [Fintype Γ] (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) {t : ℝ≥0} (ht : 0 < t)
    (R₀ : ℕ) :
    ∃ c : BinaryForms.TopIntSmulSubData w.A.M, c.z = BinaryForms.roundedTruncation R₀ (t • entropyFiltration w.A.toGaussianGeometry X) ∧
      ∀ y : w.A.M.F, IsFixedByStabilizer X y → ∀ R : ℕ, L2Filtration.PairingsCancelOnSteps c.z c.z' (BinaryForms.roundedTruncation R (t • y)) := by
  obtain ⟨B, hB⟩ := IsUniformLocal.existsIndRangeIdentity hX
  have ihInProof_2 : L2Filtration.IsOpposite (entropyFiltration w.A.toGaussianGeometry X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) := by
    have := FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) B
    rwa [hB.top] at this
  have hAlgOfSizeIdentity : (t⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero ht.ne'
  obtain ⟨c, -, hcz, edgeInProof_6⟩ := BinaryForms.cellIff ihInProof_2 hAlgOfSizeIdentity 0 R₀
  refine ⟨c, ?_, ?_⟩
  · rw [hcz, inv_inv, L2Filtration.natAbsEqX]
  · intro y hy R
    have hIsIntegralIdentity : L2Filtration.PairingsCancelOnSteps (entropyFiltration w.A.toGaussianGeometry X) (B.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) y := by
      have := FamElimInrDepNilData.topInProof_3 (W := w.A.toGaussianGeometry) (IsFixedByStabilizer.on hy (B := B) hB.ge)
      rwa [hB.top] at this
    have hyc : L2Filtration.PairingsCancelOnSteps c.z c.z' y := fun a => edgeInProof_6 _ (hIsIntegralIdentity a)
    have intermediateFieldAdjoin_54 : L2Filtration.PairingsCancelOnSteps c.z c.z' (t • y) := c.topInProof.smulStep hyc t
    have hst : DistLeCoePosTheory.StepCondition_7 (BinaryForms.roundedTruncation R (t • y)) (t • y) := by
      intro a
      simp only [BinaryForms.roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl rfl)
    exact hst.comapBound c.topInProof intermediateFieldAdjoin_54

end ArtinLSeries.InvInvInvNeZeroTheory
