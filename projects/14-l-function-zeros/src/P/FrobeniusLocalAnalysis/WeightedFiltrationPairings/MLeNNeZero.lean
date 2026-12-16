module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ENNRealLeBall
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityGtElim {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : MixedSampleSpace → expIdentity D q) (hX : IsUniformLocal X) (M : ℕ) :
    ∃ elimInProof_4 : Fin M → MixedSampleSpace → expIdentity D q₁, IsUniformLocal fun ω => (X ω, fun k => elimInProof_4 k ω) := by
  obtain ⟨E, hE, hind⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (Fin M → expIdentity D q₁) hX.1
  exact ⟨fun k ω => E ω k, ArithmeticProofFramework.ResidueGeometry.indepIff.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : LocalResolutionData L)

instance instNonemptyInProof : Nonempty E.S.X := ⟨E.S.isUnitIffEval 0⟩

def mLeN_2 (u : E.w.W.M.F) : E.S.X := E.S.isUnitIffEval (E.A • u)

structure NeZeroSubmoduleExpIdentityMLeNData where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : MixedSampleSpace → expIdentity E.w.D q
  elimInProof_4 : Fin M → MixedSampleSpace → expIdentity E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  addBound_30 : 1 ≤ M
  hOneLeM : 1 ≤ m
  r_le : r ≤ m
  realInProof_10 : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  antitoneInProof : Antitone σ
  hMulBound : ∀ j, σ j ≤ E.A
  hEqInProof_4 : ∀ j, r ≤ j → σ j = 0
  hAddIdentity_7 : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  hAddLeExp : ∀ j, σ j - σ (j + 1) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁)
  fderivIdentityLtPow : i + E.m₁ < E.intermediateFieldAlgebraicClosure
  valuationLeOne_2 : f ≤ r
  adm : IntegralIdentityLogCondition E.w E.sc m q
  side : E.TopCondition m (2 * r) q
  diagonalLePow : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  valuationIdentity_2 : IsUniformLocal fun ω => (X ω, fun k => elimInProof_4 k ω)

namespace NeZeroSubmoduleExpIdentityMLeNData

attribute [instance] NeZeroSubmoduleExpIdentityMLeNData.hq NeZeroSubmoduleExpIdentityMLeNData.hq₁

variable {E} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.logInProof_8 (F.τ, F.i)

def y : MeasurableBddAboveCarrier L := E.idealInclusion (artinLSeriesLocalResolutionData F.τ F.i F.f)

def s : MeasurableBddAboveCarrier L := E.idealInclusion (artinLSeriesLocalResolutionData F.τ F.i F.f + artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r)

def polynomialMvPolynomial : MeasurableBddAboveCarrier L := E.coneAckMembershipNe (E.toNNRealInProof_13 F.σ F.r F.V)

def residueIdentity : MeasurableBddAboveCarrier L := E.coneAckMembershipNe (E.logToNNReal (fun _ => F.σ) F.r)

def c : MeasurableBddAboveCarrier L :=
  E.coneAckMembershipNe fun τ' j k => if (τ', j) = F.V then 0 else E.logToNNReal (fun _ => F.σ) F.r τ' j k

def mLeN : E.w.W.M.F := E.ℛ.fractionRingAlgebraMap F.y F.q F.X

def spanUniv_3 : E.w.W.M.F := boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 k)

def Y : E.w.W.M.F := F.mLeN ⊞₂ F.spanUniv_3

def p : E.w.W.M.F := E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q F.X ⊞₂ boxSum Finset.univ fun k => E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 k)

def matrixInProof_23 (k : Fin F.M) : E.w.W.M.F := E.ℛ.fractionRingAlgebraMap F.c F.q (E.coeffIdentity F.X (F.elimInProof_4 k))

def C : E.w.W.M.F := boxSum Finset.univ F.matrixInProof_23

def subgroupEquiv_3 : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def distBound_5 : ℝ := radius (E.ℛ.fractionRingAlgebraMap F.c F.q F.X)

def distBound_89 : ℝ := F.distBound_5 ^ 2 * (1 - (F.M : ℝ)⁻¹)

def commuteIdentity (k : Fin F.M) : E.S.X := E.mLeN_2 (F.p ⊞₂ F.matrixInProof_23 k)

def x' : E.S.X := E.mLeN_2 (F.p ⊞₂ F.subgroupEquiv_3)

def grpOver : E.S.X := LocalImpl.MetricSpaceDivPowTheory.eNNRealLeBall Finset.univ F.commuteIdentity

end NeZeroSubmoduleExpIdentityMLeNData

end ArtinLSeries.LocalResolutionData

end
