module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L}

theorem haveIIsDenseLe (hI : ValuationSubringDistCondition h) (p : valuationSubringInProof L) {Γ Δ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E)
    {Z : MixedSampleSpace → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : IsFixedByStabilizer Z q) (hq0Impl : IsPolarToInvariants q) (hy : IsFixedByStabilizer Z y)
    (hy0 : IsPolarToInvariants y) (t : ℝ≥0) :
    (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval (q ⊞₂ t • entropyFiltration h.W E)) ≤ (h.surjectiveIffValuation p).b y ((h.surjectiveIffValuation p).isUnitIffEval q) := by
  classical
  haveI : h.W.IsDense := Ext.isDense h.toExt
  obtain ⟨B, hBEImpl, hBZ⟩ := IsUniformLocal.rangeIdentity hE hi
  have hFE : entropyFiltration h.W E = B.top h.W := by
    unfold entropyFiltration FamElimInrDepNilData.top
    rw [hBEImpl]
  rw [hFE]
  have hcone := Ext.isClosedMatrixCondition h.toExt
  have hTopEqBy_3 : IsPolarToInvariants (B.top h.W) := (B.topInProof_2 (W := h.W)).1
  have hMatrixConditionEqTop_7 : IsPolarToInvariants (B.existsCharZeroIsAlgClosed h.W) := (B.topInProof_2 (W := h.W)).2
  have inlInr : IsPolarToInvariants (0 : h.W.M.F) := by
    have h0 := hcone.2.2 0 _ hTopEqBy_3
    rwa [RadialMetricAction.zero_smul'] at h0
  set 𝒦 : Set h.W.M.F := {x | IsPolarToInvariants x ∧ B.subringInProof_3 x}
  have spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦 := by
    refine ⟨⟨inlInr, (subringIsClosed (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (subringIsClosed (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (subringIsClosed (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have hMatrixConditionIdentity_4 : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x := fun x hx => hx
  have hTopEqPosOfNeZero : (B.top h.W).firstMoment = 0 := hTopEqBy_3.eNNRealLeBall
  have hTopInProof : (B.existsCharZeroIsAlgClosed h.W).firstMoment = 0 := hMatrixConditionEqTop_7.eNNRealLeBall
  have hTopEqSmul : t • B.top h.W ∈ 𝒦 := spanInProof_19.smul t _ ⟨hTopEqBy_3, (FamElimInrDepNilData.subringTop (W := h.W) B).1⟩
  have hSmulIdentity_3 : t • B.existsCharZeroIsAlgClosed h.W ∈ 𝒦 := spanInProof_19.smul t _ ⟨hMatrixConditionEqTop_7, (FamElimInrDepNilData.subringTop (W := h.W) B).2⟩
  have hSubmoduleMatrixIdentity_5 : B.subalgebraMvPolynomial h.W q := IsFixedByStabilizer.existsMvPolynomialAeval hq hBZ
  have hSubmoduleMatrixIdentity_12 : B.subalgebraMvPolynomial h.W (0 : h.W.M.F) := IsFixedByStabilizer.existsMvPolynomialAeval ((submoduleMatrixIsClosed Z).1.zero) hBZ
  have hFinSuccEquivEqBy : B.subalgebraMvPolynomial h.W y := IsFixedByStabilizer.existsMvPolynomialAeval hy hBZ
  have hprodImpl := distIdentity_23 spanInProof_19 hMatrixConditionIdentity_4 hTopEqSmul hSmulIdentity_3 hSubmoduleMatrixIdentity_5 hSubmoduleMatrixIdentity_12
  have hEquivIdentity_3 := distIdentity_23 spanInProof_19 hMatrixConditionIdentity_4 hTopEqSmul hTopEqSmul hSubmoduleMatrixIdentity_5 hSubmoduleMatrixIdentity_12
  have hnt : B.existsCharZeroIsAlgClosed h.W ⊞₂ B.top h.W = 0 := LevelLift.topEqZero (W := h.W) B
  have hsq : radius (B.existsCharZeroIsAlgClosed h.W) ^ 2 + radius (B.top h.W) ^ 2 + 2 * conePairing (B.existsCharZeroIsAlgClosed h.W) (B.top h.W) = 0 := by
    rw [← powEqMatrix, hnt, valueEqZero_8]; ring
  have hMatrixIdentity_42 : |conePairing (B.existsCharZeroIsAlgClosed h.W) (B.top h.W)| ≤ radius (B.existsCharZeroIsAlgClosed h.W) * radius (B.top h.W) := matrixLeMul _ _
  have hnn : radius (B.existsCharZeroIsAlgClosed h.W) = radius (B.top h.W) := by
    have hgeImpl : -(radius (B.existsCharZeroIsAlgClosed h.W) * radius (B.top h.W)) ≤ conePairing (B.existsCharZeroIsAlgClosed h.W) (B.top h.W) := by
      linarith [neg_abs_le (conePairing (B.existsCharZeroIsAlgClosed h.W) (B.top h.W))]
    have hexpImpl : (radius (B.existsCharZeroIsAlgClosed h.W) - radius (B.top h.W)) ^ 2 =
        radius (B.existsCharZeroIsAlgClosed h.W) ^ 2 + radius (B.top h.W) ^ 2 - 2 * (radius (B.existsCharZeroIsAlgClosed h.W) * radius (B.top h.W)) := by ring
    have h1 : (radius (B.existsCharZeroIsAlgClosed h.W) - radius (B.top h.W)) ^ 2 ≤ 0 := by
      rw [hexpImpl]; linarith [hsq, hgeImpl]
    have h2 : radius (B.existsCharZeroIsAlgClosed h.W) - radius (B.top h.W) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have hMatrixEqTop : conePairing (B.top h.W) (B.existsCharZeroIsAlgClosed h.W) = -radius (B.top h.W) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [matrixIdentity]; linarith
  have hsum : t • B.existsCharZeroIsAlgClosed h.W ⊞₂ t • B.top h.W = 0 := by rw [← boxIdentity, hnt, RadialMetricAction.valueEqZero_10]
  have hx0 : (q ⊞₂ t • B.top h.W).firstMoment = 0 := by
    rw [L2Filtration.addIdentity, hq0Impl.eNNRealLeBall, L2Filtration.mulIdentity_2, hTopEqPosOfNeZero]; ring
  have hu0 : (t • B.existsCharZeroIsAlgClosed h.W).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopInProof, mul_zero]
  have hCoeffEqHu : (t • B.top h.W).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopEqPosOfNeZero, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((h.surjectiveIffValuation p).isUnitIffEval (c • t • B.existsCharZeroIsAlgClosed h.W)) ((h.surjectiveIffValuation p).isUnitIffEval (c • t • B.top h.W)) =
      c * dist (t • B.existsCharZeroIsAlgClosed h.W) (t • B.top h.W) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.existsCharZeroIsAlgClosed h.W) (t • B.top h.W) =
        dist ((c * t) • B.existsCharZeroIsAlgClosed h.W) ((c * t) • B.top h.W) := by
      rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, RadialMetricAction.zero_smul', RadialMetricAction.zero_smul', dist_self, dist_self]
    · have hBMembershipEqLtOfLtOfLe : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (PartitionPath.F (Setoid.ker E)).IsFinitelySupportedFiltration := setoidKer hE.1
      have hxn : ((PartitionPath.negativeStep ⊤ B.I).move B.g.1).IsFinitelySupportedFiltration := (submoduleCondition B.I).move B.g.2
      have hIntermediateFieldEqTop_7 : B.top h.W = h.W.F (PartitionPath.F (Setoid.ker E)) := by
        unfold FamElimInrDepNilData.top; rw [hBEImpl]
      have hSubmoduleConditionIdentity_4 : B.existsCharZeroIsAlgClosed h.W = h.W.F ((PartitionPath.negativeStep ⊤ B.I).move B.g.1) := by
        unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
        rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ (submoduleCondition B.I)]
      obtain ⟨subalgebraInProof, hIn⟩ := hxn
      obtain ⟨ValuationSubringValuationCondition, hCardBound_14⟩ := hxt
      have hpn : (((PartitionPath.negativeStep ⊤ B.I).move B.g.1).dilate ((c * t : ℝ≥0) : ℝ)).IsFinitelySupportedFiltration := ⟨subalgebraInProof, hIn.evalIff hBMembershipEqLtOfLtOfLe⟩
      have hptImpl : ((PartitionPath.F (Setoid.ker E)).dilate ((c * t : ℝ≥0) : ℝ)).IsFinitelySupportedFiltration := ⟨ValuationSubringValuationCondition, hCardBound_14.evalIff hBMembershipEqLtOfLtOfLe⟩
      have hsn : (c * t) • B.existsCharZeroIsAlgClosed h.W = h.W.F (((PartitionPath.negativeStep ⊤ B.I).move B.g.1).dilate ((c * t : ℝ≥0) : ℝ)) := by
        rw [hSubmoduleConditionIdentity_4, h.W.scale (c * t) _ ha ⟨subalgebraInProof, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((PartitionPath.F (Setoid.ker E)).dilate ((c * t : ℝ≥0) : ℝ)) := by
        rw [hIntermediateFieldEqTop_7, h.W.scale (c * t) _ ha ⟨ValuationSubringValuationCondition, hCardBound_14⟩]
      have hm1 : ((c * t) • B.existsCharZeroIsAlgClosed h.W).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopInProof, mul_zero]
      have hm2Impl : ((c * t) • B.top h.W).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopEqPosOfNeZero, mul_zero]
      have key := hI p _ _ hpn hptImpl
      rw [← hsn, ← hst, xIdentity_3 hm1, xIdentity_3 hm2Impl] at key
      exact key
  have hip : conePairing (q ⊞₂ t • B.top h.W) (t • B.existsCharZeroIsAlgClosed h.W) + conePairing (q ⊞₂ t • B.top h.W) (t • B.top h.W) = 0 := by
    have e1 : conePairing (q ⊞₂ t • B.top h.W) (t • B.existsCharZeroIsAlgClosed h.W) = conePairing (t • B.top h.W) (t • B.existsCharZeroIsAlgClosed h.W) + conePairing q 0 := by
      rw [boxMidIdentityEq q, ← hprodImpl.2.1, boxEqTop]
    have e2 : conePairing (q ⊞₂ t • B.top h.W) (t • B.top h.W) = conePairing (t • B.top h.W) (t • B.top h.W) + conePairing q 0 := by
      rw [boxMidIdentityEq q, ← hEquivIdentity_3.2.1, boxEqTop]
    have e0 : conePairing q (0 : h.W.M.F) = 0 := by
      have := matrixIdentity_9 (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, RadialMetricAction.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, matrixIdentity_9, matrixIdentity_9, hMatrixEqTop, matrixEqPow]; ring
  have hyuImpl : conePairing y (t • B.existsCharZeroIsAlgClosed h.W) = 0 := by
    rw [matrixIdentity]; exact matrixEqZero_8 hSmulIdentity_3.1 hSmulIdentity_3.2 hFinSuccEquivEqBy
  have hback : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.existsCharZeroIsAlgClosed h.W = q := by
    have := hprodImpl.2.2
    rw [boxEqTop, boxEqTop] at this
    rw [boxMidIdentityEq q, this, boxMidIdentityEq (t • B.top h.W), hsum, xIdentity]
  have key := matrixBound_7 (h.surjectiveIffValuation p) hx0 hu0 hCoeffEqHu hy0.eNNRealLeBall hsum hiso hip
  rw [hyuImpl, add_zero, hback] at key
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl
