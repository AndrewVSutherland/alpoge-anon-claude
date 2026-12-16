module

public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.ResidueInvariance.AlgebraMapMemCardIdentity
public import P.GaloisReductionEstimates.LocalResidueTowers.MatrixZModZModGt
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
public import P.GaloisReductionEstimates.CoordinateRenamings.Matrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valueEqZero_736 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  ZeroSmulMetricSpaceTheory.xEqY (by rw [RadialMetricAction.valuationIdentity_3, ZeroSmulMetricSpaceTheory.matrixEqZero, ZeroSmulMetricSpaceTheory.valueEqZero_8]; simp)

theorem injEqInProof_2 {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D] (X : RedData S D) :
    IsDeterminedBy (X.X 0) (pairVariables X.submoduleExpIdentity_2 X.V) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  funext c
  simp [RedData.X, RedData.posOfNeZero, RedData.T, h.1, h.2]

theorem polynomialIdentity_25 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) :
    E.S.b F.B (E.S.isUnitIffEval (toNNRealInProof_17 F)) = E.S.b F.B (E.S.isUnitIffEval F.univErase_2) := by
  have hU : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 (pairVariables F.X.V (pairVariables F.X.A F.X.U))) := F.X.valuationIdentity_2
  obtain ⟨hPrimrecSuccEqZero_3, hIndepIff_9, hIndepIff_35⟩ := indepIff.1 hU
  obtain ⟨hV, hAU, hIndepIff_41⟩ := indepIff.1 hIndepIff_9
  obtain ⟨hA, -, -⟩ := indepIff.1 hAU
  have hIndepIdentity_66 : ArithmeticProofFramework.ResidueGeometry.Indep (pairVariables F.X.submoduleExpIdentity_2 F.X.V) (pairVariables F.X.A F.X.U) := (Indep.elimInProof hIndepIff_35 hIndepIff_41).1
  have hIndepEqMono_29 : ArithmeticProofFramework.ResidueGeometry.Indep (pairVariables F.X.submoduleExpIdentity_2 F.X.V) F.X.A := hIndepIdentity_66.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)
  have hByIdentity_52 : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 F.X.V) :=
    indepIff.2 ⟨hPrimrecSuccEqZero_3, hV, hIndepIff_35.mono (submoduleInjectiveSubmodule _) (submoduleInjective _ _)⟩
  have pairInProof_27 : IsUniformLocal (pairVariables F.X.A (pairVariables F.X.submoduleExpIdentity_2 F.X.V)) := indepIff.2 ⟨hA, hByIdentity_52, hIndepEqMono_29.symm⟩
  obtain ⟨u', hu', ihInProof_2, -, hkN⟩ :=
    ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) pairInProof_27 (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • entropyFiltration E.w.W F.X.A = 0 := by rw [ht]; exact valueEqZero_736 _
    rw [show toNNRealInProof_17 F = F.univErase_2 ⊞₂ (F.σ 0).toNNReal • entropyFiltration E.w.W F.X.A from rfl, h0, boxEqTop]
  have hu : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.A) :=
    ⟨(PartitionPath.F (Setoid.ker F.X.A)).dilate (F.σ 0).toNNReal,
      aevalIffImpMap.scale (setoidKer hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (setoidKer hA.1)⟩
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h0 := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    have h1 := (indepIff.1 (indepIff.1 h0).2.1).1
    exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have primeFactorsInProof_6 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hBN : IsPolarToInvariants F.B := E.ℛ.topInProof_2 (F.X.X 0) primeFactorsInProof_6 F.topBound_2.2.2.2.2 hClosedBallMembership
  have uniformPoints_4 : IsFixedByStabilizer (pairVariables F.X.submoduleExpIdentity_2 F.X.V) F.B :=
    IsFixedByStabilizer.mono (E.ℛ.fix (F.X.X 0) primeFactorsInProof_6 F.topBound_2.2.2.2.2 hClosedBallMembership) (injEqInProof_2 F.X)
  have hLocIdentity_67 : Loc F.X.submoduleExpIdentity_2 := hPrimrecSuccEqZero_3.1
  have hres : ∀ j : ℕ, IsDeterminedBy (E.finrankBound (j + 1) F.X.submoduleExpIdentity_2) (pairVariables F.X.submoduleExpIdentity_2 F.X.V) := by
    intro j ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    exact congrArg (fun x => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ (j + 1)) (E.w.submoduleInProof_5 1 (fun _ => x) ω)) h.1
  have hToNNReal_12 := (submoduleMatrixIsClosed (X := E.w.W.M.F) (pairVariables F.X.submoduleExpIdentity_2 F.X.V)).1
  have hSubmoduleMatrixIdentity_44 : IsFixedByStabilizer (pairVariables F.X.submoduleExpIdentity_2 F.X.V) (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) := by
    refine hToNNReal_12.spanInProof fun j _ => hToNNReal_12.smul _ _ ?_
    exact IsFixedByStabilizer.mono (submoduleMatrix_3 (hByIdentity_52.1.rootSharpMordellConjecture (hres j))) (hres j)
  have coreInProof_97 : IsFixedByStabilizer (pairVariables F.X.submoduleExpIdentity_2 F.X.V) ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.V) :=
    hToNNReal_12.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 hV.1) (submoduleInjective_2 _ _))
  have hSubmoduleMatrixEqBox_6 : IsFixedByStabilizer (pairVariables F.X.submoduleExpIdentity_2 F.X.V) F.univErase_2 := hToNNReal_12.box _ hSubmoduleMatrixIdentity_44 _ coreInProof_97
  have cardInProof_126 := Ext.isClosedMatrixCondition E.w.toExt
  have hMatrixConditionIdentity_3 : SmulBoxSpanDisjointUnionRightData {x : E.w.W.M.F | IsPolarToInvariants x} := ⟨by
      have h0 := matrixCondition (W := E.w.W) (Loc.rootSharpMordellConjecture hA.1 (Z' := fun _ : MixedSampleSpace => ()) (fun _ _ _ => rfl))
      rwa [valueEqZero_20] at h0, fun c x hx => cardInProof_126.2.2 c x hx, fun x hx y hy => cardInProof_126.2.1 x y hx hy⟩
  have hMatrixConditionIdentity_14 : IsPolarToInvariants (E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2) :=
    hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hByIdentity_52.1.rootSharpMordellConjecture (hres j)))
  have hMatrixConditionEqBox : IsPolarToInvariants F.univErase_2 := hMatrixConditionIdentity_3.box _ hMatrixConditionIdentity_14 _ (hMatrixConditionIdentity_3.smul _ _ (matrixCondition hV.1))
  have logInProof_154 := ArtinLSeries.LamDenseIsDenseLamData.matrixBound_7 E.S hu hu' ihInProof_2 (hkN _ hMatrixConditionEqBox hSubmoduleMatrixEqBox_6) (hkN _ hBN uniformPoints_4) hMatrixConditionEqBox.eNNRealLeBall hBN.eNNRealLeBall
  have hip : conePairing F.B ((F.σ 0).toNNReal • entropyFiltration E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.isDense E.w.toExt
    rw [ZeroSmulMetricSpaceTheory.matrixIdentity_2, (matrixIdentity_19 hIndepEqMono_29 uniformPoints_4).2, mul_zero]
  rw [show toNNRealInProof_17 F = F.univErase_2 ⊞₂ (F.σ 0).toNNReal • entropyFiltration E.w.W F.X.A from rfl, logInProof_154, hip, add_zero]

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2

end
