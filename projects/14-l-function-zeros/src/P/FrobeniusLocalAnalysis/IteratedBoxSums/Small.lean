module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NumberFieldIsGalois
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToExtStrictBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

private theorem existsLocalResolutionDataToExt : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    MatrixDerivationCondition E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := valuationPrimesBound (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.matrixZModZModGt 0 (Nat.zero_le _)
  have hu1 : IsUniformLocal fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : IsUniformLocal fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E' := F.X.U) hu1
  have hu3 := (iffCardSubmoduleIndep
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.coneAckMembershipNe F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.topBound_2) (fun _ => hClosedBallMembership) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [boxSum, LocalLogConditionRLeTopLeData.B] using h.1

theorem small (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    MatrixDerivationCondition E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, MatrixDerivationCondition E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := existsLocalResolutionDataToExt (L := L)
  obtain ⟨c₂, h₂⟩ := BoxDepthTheory.toExtStrictBound hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory

end
