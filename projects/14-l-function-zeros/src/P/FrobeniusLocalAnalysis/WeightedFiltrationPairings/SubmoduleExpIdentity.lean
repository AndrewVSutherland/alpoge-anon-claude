module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.CastCharZeroIntegerData
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Order
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.RLeMLeN
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PadicIntDistinct

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroSubmoduleExpIdentityMLeNData

variable {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData)

open Classical in
def logInProof_92 : MvPolynomialSubringCondition L := fun τ' j => if j < E.intermediateFieldAlgebraicClosure ∧ E.logInProof_8 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def topInProof_30 : MvPolynomialSubringCondition L := artinLSeriesLocalResolutionData F.τ F.i F.f + artinLSeriesLocalResolutionData F.V.1 F.V.2 F.r

theorem mulIdentity_254 : F.s = E.idealInclusion F.topInProof_30 := rfl

def elimInProof_9 (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance instNeZeroElim_3 (i : Option (Fin F.M)) : NeZero (F.elimInProof_9 i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def submoduleExpIdentity_2 : ∀ i : Option (Fin F.M), MixedSampleSpace → expIdentity E.w.D (F.elimInProof_9 i)
  | none => F.X
  | some k => F.elimInProof_4 k

end NeZeroSubmoduleExpIdentityMLeNData

theorem residueIdentityLeTop : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (∀ a ∈ [F.y, F.s, F.polynomialMvPolynomial, F.residueIdentity, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.MatrixPosCardBitsData F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.NumberFieldCloseLogHeightSetupData F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  DivAddModMLeNTheory.MLeNToNNRealOneTheory.residueIdentityLeTop_2

theorem singleSumEqSingleEq {E : LocalResolutionData L} {m : ℕ} {a : MeasurableBddAboveCarrier L} (h : MeasurableBddAboveCarrier.subringInProof_3 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    MeasurableBddAboveCarrier.subringInProof_3 E.g m (t • a) :=
  DivAddModMLeNTheory.MLeNToNNRealOneTheory.subringInProof_271 h ht

theorem elimCoeffIdentity {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) :
    IsUniformLocal F.X ∧ E.LocalResolutionDataCondition F.elimInProof_4 ∧ (∀ k, IsUniformLocal (E.coeffIdentity F.X (F.elimInProof_4 k))) ∧ E.LocalResolutionDataCondition F.submoduleExpIdentity_2 :=
  DivAddModMLeNTheory.PowLeftInjMotiveTheory.elimCoeffIdentity_2 F

theorem residueIdentityEqAdd {E : LocalResolutionData L} (F : E.NeZeroSubmoduleExpIdentityMLeNData) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.polynomialMvPolynomial τ j μ ≤ F.s τ j μ) ∧ F.residueIdentity = F.polynomialMvPolynomial + F.c :=
  DivAddModMLeNTheory.ToNNRealOneDivEqOfLtTheory.order F

theorem idealInclusionLeLog : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    (∀ τ j μ, F.c τ j μ ≤ E.idealInclusion F.logInProof_92 τ j μ) ∧ E.LogCondition_4 F.topInProof_30 F.logInProof_92 ∧
      (∀ V, E.univRange F.topInProof_30 V ≤ 2 * F.r) ∧ (∀ V, E.univRange F.logInProof_92 V ≤ 2 * F.r) ∧
      ((E.disjointUnionImpl F.topInProof_30 + E.disjointUnionImpl F.logInProof_92 : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.topInProof_30 τ j ≤ F.m) ∧
      ∀ τ j, F.logInProof_92 τ j ≤ F.m :=
  DivAddModMLeNTheory.MLeNLemmasTheory.injOnDistinct

theorem matrixEqDistBound : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, ∀ j, radius (F.matrixInProof_23 j) = F.distBound_5 :=
  DivAddModMLeNTheory.PowLeftInjMotiveTheory.matrixEqDistBound_2

theorem valuationPrimesEqPow : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.valuationPrimes (F.CastCharZeroIntegerData w) ∧ (F.CastCharZeroIntegerData w).firstMoment = 0 ∧ radius (F.CastCharZeroIntegerData w) ≤ E.Z ^ (κ + 1) :=
  DivAddModMLeNTheory.PUnitSumMapToListTheory.padicIntDistinct

theorem localResolutionData_4 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData,
    E.NeZeroSubmoduleCondition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.NeZeroSubmoduleCondition F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  DivAddModMLeNTheory.MLeNLemmasTheory.subInProof_8 hH

end ArtinLSeries.LocalResolutionData

end
