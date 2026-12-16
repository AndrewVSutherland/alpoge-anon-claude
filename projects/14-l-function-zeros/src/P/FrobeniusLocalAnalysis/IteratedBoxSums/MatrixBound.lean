module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_217 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    (E.A : ℝ) * conePairing F.B (normLeBoundedContinuousFunction F 0) ≤ E.S.b F.B (E.S.isUnitIffEval (E.A • normLeBoundedContinuousFunction F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have elimSym_2 := F.topBound_2
  have primeFactorsInProof_6 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have hu0 := F.X.matrixZModZModGt 0 (Nat.zero_le _)
  have hu1 : IsUniformLocal fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : IsUniformLocal fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E' := F.X.U) hu1
  have hu3 := (iffCardSubmoduleIndep
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : IsUniformLocal (F.X.X 0) := by simpa using hu3
  have hn : IsPolarToInvariants F.B := E.ℛ.topInProof_2 (F.X.X 0) primeFactorsInProof_6 elimSym_2.2.2.2.2 hunif
  have hB : F.B.firstMoment = 0 := ExtIsGaloisTheory.valueEqZero_194 E.w.toExt hn
  have key := (E.S.surjectiveIffValuation.matrixEqDist F.B (E.A • normLeBoundedContinuousFunction F 0)).1
  rw [ExtIsGaloisTheory.matrixIdentity_278 E.w.toExt hB, matrixIdentity_2] at key
  exact key

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory

end
