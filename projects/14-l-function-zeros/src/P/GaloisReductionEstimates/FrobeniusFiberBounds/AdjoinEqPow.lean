module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ValuationBoundEqOnePoint
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndHaveIPrime

@[expose] public section

noncomputable section

open scoped NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.OrderLinearOrderCondition

variable {P : Nat.Primes} {M : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)} (j : ℕ)

theorem transNeENNReal {ξ : submonoidEnd (haveIPrime_2 P) M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    ((submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 P) (M := M))^[j] ξ).MatrixSubmonoidEndCondition := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact submonoidEndValuationBound_3 (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j hξ

theorem ringHomBound (ξ : submonoidEnd (haveIPrime_2 P) M) (s : OnePoint (AlgebraicClosureZMod P)) :
    ((submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 P) (M := M))^[j] ξ).ringHomBound s = ξ.ringHomBound ((haveIPrime_2 P).up j s) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact pullIdentity_3 (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j ξ s

theorem addMonoidAlgebraEqSupport (ξ : submonoidEnd (haveIPrime_2 P) M) : radius ((submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 P) (M := M))^[j] ξ) = radius ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact submonoidEndValuationBound_5 (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j ξ

theorem elimIdentity_15 (ξ : submonoidEnd (haveIPrime_2 P) M) (y : M.F) :
    conePairing ((submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 P) (M := M))^[j] ξ) (submonoidEnd.coeffEqSupport (haveIPrime_2 P) y) = conePairing ξ (submonoidEnd.coeffEqSupport (haveIPrime_2 P) y) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact matrixSubmonoidEnd_2 (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j ξ y

theorem subIdentity_13 (ξ : submonoidEnd (haveIPrime_2 P) M) (s : OnePoint (AlgebraicClosureZMod P)) (z : M.F) (r : ℝ≥0) :
    submonoidEnd.isIntegralToSubring s (r • z) ((submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 P) (M := M))^[j] ξ) =
      (P : ℝ) ^ j * submonoidEnd.isIntegralToSubring ((haveIPrime_2 P).up j s) ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) ξ := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hP : (((P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := by
    have := P.2.pos
    positivity
  have hr : r • z = (((P : ℕ) ^ j : ℕ) : ℝ≥0) • ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z) := by
    rw [← mul_smul, mul_div_cancel₀ _ hP]
  rw [hr]
  have h := submonoidEndGe (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j ξ s ((r / (((P : ℕ) ^ j : ℕ) : ℝ≥0)) • z)
  rw [valuationBoundEqP] at h
  exact h

theorem onePointIdentity_2 : (haveIPrime_2 P).up j ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = ((0 : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := valuationBoundEqOnePoint (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j (0 : AlgebraicClosureZMod P)
  rw [zero_pow (pow_ne_zero _ P.2.ne_zero)] at h
  exact h

theorem onePointIdentity_26 (a : AlgebraicClosureZMod P) :
    (haveIPrime_2 P).up j (a : OnePoint (AlgebraicClosureZMod P)) = ((a ^ ((P : ℕ) ^ j) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact valuationBoundEqOnePoint (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j a

theorem onePointIdentity_15 : (haveIPrime_2 P).up j (OnePoint.infty : OnePoint (AlgebraicClosureZMod P)) = OnePoint.infty := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  exact valuationBoundEqOnePoint_2 (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j

theorem adjoinEqPow {ξ : submonoidEnd (haveIPrime_2 P) M} (hξ : ξ.MatrixSubmonoidEndCondition) :
    ((submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 P) (M := M))^[j] ξ).ringHomEqSupport = (P : ℝ) ^ j * ξ.ringHomEqSupport := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h := pullIdentity_2 (K := AlgebraicClosureZMod P) (p := (P : ℕ)) j hξ
  rw [valuationBoundEqP] at h
  exact h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InftyZeroPowTheory
