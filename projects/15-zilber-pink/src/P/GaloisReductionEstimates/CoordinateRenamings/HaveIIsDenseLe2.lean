module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound
public import P.GaloisReductionEstimates.CoordinateRenamings.ValuationSubringDistCondition
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry

variable {A : ArithmeticGaussianGeometry}

theorem haveIIsDenseLe (hI : ValuationSubringDistCondition A) (ℓ : Nat.Primes) {Γ Δ : Type} [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E)
    {Z : MixedSampleSpace → Δ} (hi : Indep E Z) {q y : A.M.F} (hq : IsFixedByStabilizer Z q) (hq0Impl : q.firstMoment = 0) (hy : IsFixedByStabilizer Z y)
    (hy0 : y.firstMoment = 0) (t : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval (q ⊞₂ t • entropyFiltration A.toGaussianGeometry E)) ≤ (A.pl ℓ).b y ((A.pl ℓ).isUnitIffEval q) := by
  classical
  obtain ⟨B, hBEImpl, hBZ⟩ := IsUniformLocal.rangeIdentity hE hi
  have hFE : entropyFiltration A.toGaussianGeometry E = B.top A.toGaussianGeometry := by
    unfold entropyFiltration FamElimInrDepNilData.top
    rw [hBEImpl]
  rw [hFE]
  set 𝒦 : Set A.M.F := {x | x.firstMoment = 0 ∧ B.subringInProof_3 x} with subringInProof_519
  have spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦 := by
    refine ⟨⟨L2Filtration.valueEqZero_6, (subringIsClosed (X := A.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨by rw [L2Filtration.mulIdentity_2, hx.1, mul_zero], (subringIsClosed (X := A.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨by rw [L2Filtration.addIdentity, hx.1, hx'.1, add_zero], (subringIsClosed (X := A.M.F) B).1.box x hx.2 x' hx'.2⟩
  have hMatrixConditionIdentity_4 : ∀ x ∈ 𝒦, IsPolarToInvariants x ∧ B.subringInProof_3 x := fun x hx => ⟨matrixCondition_2 hx.1, hx.2⟩
  have hTopEqPosOfNeZero : (B.top A.toGaussianGeometry).firstMoment = 0 := (B.topInProof_2 (W := A.toGaussianGeometry)).1.eNNRealLeBall
  have hTopInProof : (B.existsCharZeroIsAlgClosed A.toGaussianGeometry).firstMoment = 0 := (B.topInProof_2 (W := A.toGaussianGeometry)).2.eNNRealLeBall
  have hTopEqSmul : t • B.top A.toGaussianGeometry ∈ 𝒦 := spanInProof_19.smul t _ ⟨hTopEqPosOfNeZero, (FamElimInrDepNilData.subringTop (W := A.toGaussianGeometry) B).1⟩
  have hSmulIdentity_3 : t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry ∈ 𝒦 := spanInProof_19.smul t _ ⟨hTopInProof, (FamElimInrDepNilData.subringTop (W := A.toGaussianGeometry) B).2⟩
  have hSubmoduleMatrixIdentity_5 : B.subalgebraMvPolynomial A.toGaussianGeometry q := IsFixedByStabilizer.existsMvPolynomialAeval hq hBZ
  have hFinSuccEquivEqBy : B.subalgebraMvPolynomial A.toGaussianGeometry y := IsFixedByStabilizer.existsMvPolynomialAeval hy hBZ
  have hSubmoduleMatrixIdentity_12 : B.subalgebraMvPolynomial A.toGaussianGeometry (0 : A.M.F) := IsFixedByStabilizer.existsMvPolynomialAeval ((submoduleMatrixIsClosed Z).1.zero) hBZ
  have hprodImpl := distIdentity_23 spanInProof_19 hMatrixConditionIdentity_4 hTopEqSmul hSmulIdentity_3 hSubmoduleMatrixIdentity_5 hSubmoduleMatrixIdentity_12
  have hEquivIdentity_3 := distIdentity_23 spanInProof_19 hMatrixConditionIdentity_4 hTopEqSmul hTopEqSmul hSubmoduleMatrixIdentity_5 hSubmoduleMatrixIdentity_12
  have hnt : B.existsCharZeroIsAlgClosed A.toGaussianGeometry ⊞₂ B.top A.toGaussianGeometry = 0 := LevelLift.topEqZero (W := A.toGaussianGeometry) B
  have hsq : radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) ^ 2 + radius (B.top A.toGaussianGeometry) ^ 2 + 2 * conePairing (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (B.top A.toGaussianGeometry) = 0 := by
    rw [← powEqMatrix, hnt, valueEqZero_8]; ring
  have hMatrixIdentity_42 : |conePairing (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (B.top A.toGaussianGeometry)| ≤ radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) * radius (B.top A.toGaussianGeometry) := matrixLeMul _ _
  have hnn : radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) = radius (B.top A.toGaussianGeometry) := by
    have hgeImpl : -(radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) * radius (B.top A.toGaussianGeometry)) ≤
        conePairing (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (B.top A.toGaussianGeometry) := by
      linarith [neg_abs_le (conePairing (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (B.top A.toGaussianGeometry))]
    have hexpImpl : (radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) - radius (B.top A.toGaussianGeometry)) ^ 2 =
        radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) ^ 2 + radius (B.top A.toGaussianGeometry) ^ 2 -
          2 * (radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) * radius (B.top A.toGaussianGeometry)) := by ring
    have h1 : (radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) - radius (B.top A.toGaussianGeometry)) ^ 2 ≤ 0 := by
      rw [hexpImpl]; linarith [hsq, hgeImpl]
    have h2 : radius (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) - radius (B.top A.toGaussianGeometry) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have hMatrixEqTop : conePairing (B.top A.toGaussianGeometry) (B.existsCharZeroIsAlgClosed A.toGaussianGeometry) = -radius (B.top A.toGaussianGeometry) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [matrixIdentity]; linarith
  have hsum : t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry ⊞₂ t • B.top A.toGaussianGeometry = 0 := by rw [← boxIdentity, hnt, RadialMetricAction.valueEqZero_10]
  have hx0 : (q ⊞₂ t • B.top A.toGaussianGeometry).firstMoment = 0 := by rw [L2Filtration.addIdentity, hq0Impl, L2Filtration.mulIdentity_2, hTopEqPosOfNeZero]; ring
  have hu0 : (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopInProof, mul_zero]
  have hCoeffEqHu : (t • B.top A.toGaussianGeometry).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopEqPosOfNeZero, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((A.pl ℓ).isUnitIffEval (c • t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry)) ((A.pl ℓ).isUnitIffEval (c • t • B.top A.toGaussianGeometry)) =
      c * dist (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (t • B.top A.toGaussianGeometry) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) (t • B.top A.toGaussianGeometry) =
        dist ((c * t) • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) ((c * t) • B.top A.toGaussianGeometry) := by
      rw [RadialMetricAction.distIdentity, RadialMetricAction.distIdentity, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, RadialMetricAction.zero_smul', RadialMetricAction.zero_smul', dist_self, dist_self]
    · have hBMembershipEqLtOfLtOfLe : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (PartitionPath.F (Setoid.ker E)).IsFinitelySupportedFiltration := setoidKer hE.1
      have hxn : ((PartitionPath.negativeStep ⊤ B.I).move B.g.1).IsFinitelySupportedFiltration := (submoduleCondition B.I).move B.g.2
      have hIntermediateFieldEqTop_7 : B.top A.toGaussianGeometry = A.F (PartitionPath.F (Setoid.ker E)) := by
        unfold FamElimInrDepNilData.top; rw [hBEImpl]
      have hSubmoduleConditionIdentity_4 : B.existsCharZeroIsAlgClosed A.toGaussianGeometry = A.F ((PartitionPath.negativeStep ⊤ B.I).move B.g.1) := by
        unfold FamElimInrDepNilData.existsCharZeroIsAlgClosed negCoordinateFiltration
        rw [GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.moveIdentity _ _ (submoduleCondition B.I)]
      obtain ⟨subalgebraInProof, hIn⟩ := hxn
      obtain ⟨ValuationSubringValuationCondition, hCardBound_14⟩ := hxt
      have hpn : (((PartitionPath.negativeStep ⊤ B.I).move B.g.1).dilate ((c * t : ℝ≥0) : ℝ)).IsFinitelySupportedFiltration := ⟨subalgebraInProof, hIn.evalIff hBMembershipEqLtOfLtOfLe⟩
      have hptImpl : ((PartitionPath.F (Setoid.ker E)).dilate ((c * t : ℝ≥0) : ℝ)).IsFinitelySupportedFiltration := ⟨ValuationSubringValuationCondition, hCardBound_14.evalIff hBMembershipEqLtOfLtOfLe⟩
      have hsn : (c * t) • B.existsCharZeroIsAlgClosed A.toGaussianGeometry = A.F (((PartitionPath.negativeStep ⊤ B.I).move B.g.1).dilate ((c * t : ℝ≥0) : ℝ)) := by
        rw [hSubmoduleConditionIdentity_4, A.toGaussianGeometry.scale (c * t) _ ha ⟨subalgebraInProof, hIn⟩]
      have hst : (c * t) • B.top A.toGaussianGeometry = A.F ((PartitionPath.F (Setoid.ker E)).dilate ((c * t : ℝ≥0) : ℝ)) := by
        rw [hIntermediateFieldEqTop_7, A.toGaussianGeometry.scale (c * t) _ ha ⟨ValuationSubringValuationCondition, hCardBound_14⟩]
      have hm1 : ((c * t) • B.existsCharZeroIsAlgClosed A.toGaussianGeometry).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopInProof, mul_zero]
      have hm2Impl : ((c * t) • B.top A.toGaussianGeometry).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hTopEqPosOfNeZero, mul_zero]
      have key := hI ℓ _ _ hpn hptImpl
      rw [← hsn, ← hst, xIdentity_3 hm1, xIdentity_3 hm2Impl] at key
      exact key
  have hip : conePairing (q ⊞₂ t • B.top A.toGaussianGeometry) (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) + conePairing (q ⊞₂ t • B.top A.toGaussianGeometry) (t • B.top A.toGaussianGeometry) = 0 := by
    have e1 : conePairing (q ⊞₂ t • B.top A.toGaussianGeometry) (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) = conePairing (t • B.top A.toGaussianGeometry) (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) + conePairing q 0 := by
      rw [boxMidIdentityEq q, ← hprodImpl.2.1, boxEqTop]
    have e2 : conePairing (q ⊞₂ t • B.top A.toGaussianGeometry) (t • B.top A.toGaussianGeometry) = conePairing (t • B.top A.toGaussianGeometry) (t • B.top A.toGaussianGeometry) + conePairing q 0 := by
      rw [boxMidIdentityEq q, ← hEquivIdentity_3.2.1, boxEqTop]
    have e0 : conePairing q (0 : A.M.F) = 0 := by
      have := matrixIdentity_9 (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, RadialMetricAction.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, matrixIdentity_9, matrixIdentity_9, hMatrixEqTop, matrixEqPow]; ring
  have hyuImpl : conePairing y (t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry) = 0 := by
    rw [matrixIdentity]; exact matrixEqZero_8 (matrixCondition_2 hu0) (spanInProof_19.smul t _ ⟨hTopInProof, (FamElimInrDepNilData.subringTop (W := A.toGaussianGeometry) B).2⟩).2 hFinSuccEquivEqBy
  have hback : (q ⊞₂ t • B.top A.toGaussianGeometry) ⊞₂ t • B.existsCharZeroIsAlgClosed A.toGaussianGeometry = q := by
    have := hprodImpl.2.2
    rw [boxEqTop, boxEqTop] at this
    rw [boxMidIdentityEq q, this, boxMidIdentityEq (t • B.top A.toGaussianGeometry), hsum, xIdentity]
  have key := matrixBound_7 (A.pl ℓ) hx0 hu0 hCoeffEqHu hy0 hsum hiso hip
  rw [hyuImpl, add_zero, hback] at key
  exact key

end ZeroFreeHalfPlane
