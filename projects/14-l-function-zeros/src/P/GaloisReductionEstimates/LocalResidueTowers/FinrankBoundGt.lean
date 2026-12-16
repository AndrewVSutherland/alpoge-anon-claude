module

public import P.GaloisReductionEstimates.LocalResidueTowers.PosOfNeZeroNeZero
public import P.GaloisReductionEstimates.LocalResidueTowers.RedDataGt
public import P.GaloisReductionEstimates.LocalResidueTowers.MatrixZModZModGt
public import P.GaloisReductionEstimates.LocalResidueTowers.CardBound
public import P.GaloisReductionEstimates.LocalResidueTowers.ExpIdentityCard
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt2
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt3

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field

namespace LogCondition_3

variable (S : LogCondition_3)

theorem mulIdentity_180 (j : ℕ) : S.N j = S.P * S.AlgSpanBoundCondition j :=
  SubSumMatrixCases.mulIdentity_180 S j

theorem powIdentity_26 (j : ℕ) (hj : j < S.r) : S.N j = S.P * S.P ^ S.υ * S.N (j + 1) :=
  SubSumMatrixCases.powIdentity_26 S j hj

theorem mulIdentity_95 : S.N 0 = S.Ω * S.cardOnePoint :=
  SubSumMatrixCases.mulIdentity_95 S

end LogCondition_3

variable {D : Type} [Fintype D] [DecidableEq D]

namespace RedData

variable {S : LogCondition_3} (L : RedData S D)

theorem signTypeIdentity_3 (j : ℕ) (a T : ℤ) : signType S.P j a T % S.P = T % S.P :=
  SubSumMatrixCases.signTypeIdentity_3 S j a T

theorem signTypeIdentity_5 (j : ℕ) (a T : ℤ) : (a + mulEqSubmonoid j * signType S.P j a T) / S.P = a / S.P :=
  SubSumMatrixCases.signTypeIdentity_5 S j a T

theorem signTypeStrictBound (j : ℕ) (a T : ℤ) : |signType S.P j a T| < S.P :=
  SubSumMatrixCases.signTypeStrictBound S j a T

theorem redDataLe (j : ℕ) (ω : MixedSampleSpace) (c : D) : |L.T j ω c| ≤ S.Ω :=
  SubSumMatrixCases.redDataLe L j ω c

theorem matrixZModZModGt (j : ℕ) (hj : j ≤ S.r) :
    IsUniformLocal fun ω => ((fun i : Fin j => L.X' i ω), (fun i : Fin (S.r + 1 - j) => L.X (j + i) ω), L.U ω) :=
  Frame.matrixZModZModGt L j hj

theorem expIdentityIdentity_7 (j : ℕ) (ω : MixedSampleSpace) : expIdentity_12 S.P (L.X' j ω) = L.δ j ω :=
  SubSumMatrixCases.expIdentityIdentity_7 L j ω

theorem cardBound_109 (j : ℕ) (hj : j < S.r) :
    eventProbability (fun ω => mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) :=
  Quot.cardBound_109 L j hj

theorem redDataGt : IsDeterminedBy (fun ω (j : Fin S.r) => L.H j ω) (fun ω => (L.V ω, L.A ω)) :=
  SubSumMatrixCases.redDataGt L

theorem redDataGt_2 : IsUniformLocal fun ω (j : Fin S.r) => L.H j ω :=
  NatCastDivCoeCastSuccTheory.redDataGt_2 L

theorem injectiveGt_6 : ∃ (m : ℕ) (C : MixedSampleSpace → Fin m),
    IsUniformLocal (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) ∧ IsDeterminedBy C (fun ω => (L.V ω, L.A ω)) ∧
      IsDeterminedBy (fun ω => (L.V ω, L.A ω)) (fun ω => ((fun j : Fin S.r => L.H j ω), C ω)) :=
  NatCastDivCoeCastSuccTheory.injectiveGt_6 L

theorem finrankBoundGt_2 (j : ℕ) (hj : j < S.r) :
    IsDeterminedBy (fun ω => (L.finrankBound (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) :=
  IndicatorIdentitySubmoduleZModLink.finrankBoundGt_2 L j hj

theorem finrankBoundGt (j : ℕ) (hj : j < S.r) :
    IsDeterminedBy (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.finrankBound (j + 1) ω, L.V ω, L.A ω)) :=
  IndicatorIdentitySubmoduleZModLink.finrankBoundGt L j hj

theorem finrankBoundGt_3 : IsUniformLocal fun ω => (L.finrankBound S.r ω, L.V ω, L.A ω) :=
  MeasureSubgroupEquivCondition.finrankBoundGt_3 L

end RedData

end ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory
