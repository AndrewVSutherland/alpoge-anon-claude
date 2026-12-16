module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.LocalResolutionData

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : LocalResolutionData L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def submoduleExpIdentity_10 (detEqFromCols : κ → ι) {q q' : ℕ} (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') :
    κ → MixedSampleSpace → expIdentity E.w.D q :=
  fun k => E.w.submoduleSubfieldZMod 1 (X k) fun o => -E.w.submoduleInProof_5 1 (Xb (detEqFromCols k)) o

def artinLSeriesLocalResolutionData_2 (detEqFromCols : κ → ι) {q q' : ℕ} (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') :
    E.w.W.M.F :=
  entropyFiltration E.w.W fun o => fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o

def submoduleInProof_159 (detEqFromCols : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') :
    E.w.W.M.F :=
  entropyFiltration E.w.W fun o => ((fun b => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) N (E.w.submoduleInProof_5 1 (Xb b) o)), fun k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o)

def cardLog (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def spanUniv_23 (detEqFromCols : κ → ι) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') : E.w.W.M.F :=
  boxSum Finset.univ (fun b => E.A • E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) ⊞₂ s.toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb

def CardInfinitePlaceCondition (infinitePlaceInProof : ℕ) (detEqFromCols : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ IsUniformLocal (fun o => ((fun k => X k o), fun b => Xb b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ infinitePlaceInProof ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ infinitePlaceInProof ∧
    E.cardLog κ q ≤ E.Z ^ infinitePlaceInProof ∧ E.cardLog ι q' ≤ E.Z ^ infinitePlaceInProof ∧ IntegralIdentityLogCondition E.w E.sc m q ∧ IntegralIdentityLogCondition E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end ArtinLSeries.LocalResolutionData

end
