module
public import P.GaloisReductionEstimates.ResidueInvariance.NeZeroAlgebraicNumbersToExtData
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ValuationBoundEqOnePoint
import P.GaloisReductionEstimates.FrobeniusFiberBounds.AdjoinEqPow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroAlgebraicNumbersToExtData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (Q : NeZeroAlgebraicNumbersToExtData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

def submonoidEndRes_2 : submonoidEnd (haveIPrime_2 p.1.P) S.R := (submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 p.1.P) (M := S.R))^[Q.b] Q.D.submonoidEndRes

def submonoidEndHaveIPrime_2 : submonoidEnd (haveIPrime_2 p.1.P) S.R := (submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 p.1.P) (M := S.R))^[Q.b'] Q.E.submonoidEndRes

theorem haveIPrimeIdentity (v : C) : ∃ s : AlgebraicClosureZMod p.1.P,
    (haveIPrime_2 p.1.P).up Q.b (s : OnePoint (AlgebraicClosureZMod p.1.P)) = Q.D.mvPolynomialEqAeval v ∧
      (haveIPrime_2 p.1.P).up Q.b' (s : OnePoint (AlgebraicClosureZMod p.1.P)) = Q.E.mvPolynomialEqAeval v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.onePointIdentity_26, h1]
    rfl
  · rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.onePointIdentity_26, h2]
    show _ = ((p.1.ι (Q.E.divisorsImage.τ • Q.E.ul v) : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P))
    rw [Q.hEqInProof_2]

theorem quantitativeInProof_13 : Q.submonoidEndRes_2.MatrixSubmonoidEndCondition ∧ Q.submonoidEndHaveIPrime_2.MatrixSubmonoidEndCondition := by
  exact ⟨ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.transNeENNReal _ Q.D.transNeENNReal, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.transNeENNReal _ Q.E.transNeENNReal⟩

theorem pullIdentity_6 : Q.submonoidEndRes_2.ringHomEqSupport = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.submonoidEndRes.ringHomEqSupport ∧ Q.submonoidEndHaveIPrime_2.ringHomEqSupport = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.submonoidEndRes.ringHomEqSupport := by
  exact ⟨ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.adjoinEqPow _ Q.D.transNeENNReal, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.adjoinEqPow _ Q.E.transNeENNReal⟩

theorem matrixIdentity_260 (y : S.R.F) : radius Q.submonoidEndRes_2 = radius Q.D.submonoidEndRes ∧ radius Q.submonoidEndHaveIPrime_2 = radius Q.E.submonoidEndRes ∧
    conePairing Q.submonoidEndRes_2 (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) y) = conePairing Q.D.submonoidEndRes (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) y) ∧
    conePairing Q.submonoidEndHaveIPrime_2 (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) y) = conePairing Q.E.submonoidEndRes (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) y) := by
  exact ⟨ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.addMonoidAlgebraEqSupport _ _, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.addMonoidAlgebraEqSupport _ _,
    ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.elimIdentity_15 _ _ _, ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.elimIdentity_15 _ _ _⟩

theorem pullEqMul (s : OnePoint (AlgebraicClosureZMod p.1.P)) (z : S.R.F) :
    submonoidEnd.isIntegralToSubring s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.submonoidEndRes_2 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * submonoidEnd.isIntegralToSubring ((haveIPrime_2 p.1.P).up Q.b s) z Q.D.submonoidEndRes ∧
      submonoidEnd.isIntegralToSubring s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.submonoidEndHaveIPrime_2 =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * submonoidEnd.isIntegralToSubring ((haveIPrime_2 p.1.P).up Q.b' s) z Q.E.submonoidEndRes := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold submonoidEndRes_2
    rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.subIdentity_13, div_self (hP _), one_smul]
  · unfold submonoidEndHaveIPrime_2
    rw [ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory.subIdentity_13, div_self (hP _), one_smul]

end NeZeroAlgebraicNumbersToExtData

end ArtinLSeries.ResidueInvariance
