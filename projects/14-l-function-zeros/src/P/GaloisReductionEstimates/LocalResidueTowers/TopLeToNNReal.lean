module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical

variable (E : LocalResolutionData L)

def toNNRealFramePre (τ : L ≃ₐ[ℚ] L) (i : ℕ) (s : ℕ → ℝ) : MeasurableBddAboveCarrier L :=
  fun τ' k μ => if τ' = τ then (s k).toNNReal * (E.framePre_2 i).indicator 1 μ else 0

structure LocalLogConditionRLeTopLeData where
  m : ℕ
  m' : ℕ
  r : ℕ
  σ : ℕ → ℝ
  α : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  v : PrimesResLargeErrData L
  S : LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3
  X : LocalImpl.ZeroEmodSubEmodTheory.RedData S E.w.D
  hOneLeM : 1 ≤ m
  natAbsLeSubgroup : m ≤ m'
  r_le : r ≤ m'
  realInProof_11 : (m' : ℝ) ≤ E.Z
  hLe_17 : m' ≤ E.sc.n
  fderivIdentityLtPow : i < E.intermediateFieldAlgebraicClosure
  antitoneInProof : Antitone σ
  hMulBound : ∀ j, σ j ≤ E.g.β * E.Z
  hEqInProof_4 : ∀ j, r ≤ j → σ j = 0
  hValueEqZero_8 : ∀ j, r ≤ j → α j = 0
  oneBound_32 : ∀ j, α j ≤ σ j
  hAddEqExp : ∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expInProof_12 i)
  intermediateFieldIdentity_5 : S.P = E.P
  hEqInProof_24 : S.υ = E.υ
  r_eq : S.r = r
  topBound_2 : E.MatrixPosCardBitsData m (E.coneAckMembershipNe v) (S.N 0)
  topLe_3 : E.MatrixPosCardBitsData m (E.coneAckMembershipNe v) S.Ω
  adm : ∀ j ≤ r, IntegralIdentityLogCondition E.w E.sc m' (S.N j)
  topLe : IntegralIdentityLogCondition E.w E.sc m' S.ForAllDataFrameCondition
  side : ∀ j ≤ r, E.NumberFieldCloseLogHeightSetupData m r (S.N j)
  topLe_4 : E.NumberFieldCloseLogHeightSetupData m r S.Ω
  monotoneLe : E.Υ * S.ForAllDataFrameCondition ≤ S.N r
  arithmeticAllDegreesFormLe : E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.ForAllDataFrameCondition
  hMulBound_22 : E.Υ * S.Ω ≤ S.ForAllDataFrameCondition
  top_le : S.N 0 * E.Υ ≤ E.top
  hMulLeExp_2 : (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2)

namespace LocalLogConditionRLeTopLeData

variable {E} (F : E.LocalLogConditionRLeTopLeData)

def B : E.w.W.M.F := E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe F.v) (F.S.N 0) (F.X.X 0)

def EffectiveFormInjectiveCondition : E.w.W.M.F := E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe F.v) F.S.Ω F.X.submoduleExpIdentity_2

def e (j : ℕ) : MeasurableBddAboveCarrier L := E.toNNRealFramePre F.τ F.i fun k => F.α (k + j) / (E.A : ℝ)

def γ : ℝ := E.localResolutionData_2 * ∑ j ∈ Finset.range F.r, F.α j * (F.v F.τ F.i j : ℝ)

def u : E.w.W.M.F := E.A • E.spanUniv (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j) (fun j => F.X.X' j)

def spanUniv_14 : E.w.W.M.F := boxSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • entropyFiltration E.w.W (F.X.X' j)

def univErase_2 : E.w.W.M.F := E.icoInProof F.σ F.r F.X.submoduleExpIdentity_2 ⊞₂ (F.σ 0).toNNReal • entropyFiltration E.w.W F.X.V

end LocalLogConditionRLeTopLeData

end ArtinLSeries.LocalResolutionData

end
