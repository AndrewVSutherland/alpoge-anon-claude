module
public import P.TranscendenceValuations.MordellLangCurves.CorollariesCondition
public import P.DiophantineApplications.AbcStatementSettings.IsSquareCondition

@[expose] public section

namespace Corollaries.DerivationIsFractionRingTheory

open AbcStatement MvPolynomial Module

def CharZeroMvPolynomialCondition_71 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    RingHomKerCondition_5 ⊥ ψ → ∃ aevalEqPolynomial : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, aevalEqPolynomial a (ψ (X b)) = if a = b then 1 else 0

def CorollariesCondition_403 : Prop :=
  IsDomainIsFractionRingCondition_5 → CharZeroDerivationCondition_19 → IdealMvPolynomialCondition_49 →
    CharZeroMvPolynomialCondition_71

def PairCondition_13 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.AevalConditionMatrixDetCondition 1 0 (Q.matrixDet fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def PairUnivCondition : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.heightOneSpectrumValuation (fun k => (y k : ℚ) / y 0) ≤ Real.log (naturalRadical (∏ i, ∑ k, l i k * y k).natAbs)

def CharZeroBasisCondition_7 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (aevalEqPolynomial : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, aevalEqPolynomial a s = if a = 0 then 1 else 0) → (∀ a, aevalEqPolynomial a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      matrixInProof_80 aevalEqPolynomial ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def MvPolynomialIsHomogeneousCondition_84 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def PairConditionCondition_20 : Prop :=
  IdealMvPolynomialCondition_45 → IdealMvPolynomialCondition_49 → IdealMvPolynomialCondition_71 → CharZeroMvPolynomialCondition_71 →
    PairCondition_13 → PairUnivCondition → CharZeroBasisCondition_7 → MvPolynomialIsHomogeneousCondition_84 →
    IsAlgClosedValuationPrimesCondition.LogHeightLogUnivCondition → IsAlgClosedValuationPrimesCondition.PairConditionCondition_5

end Corollaries.DerivationIsFractionRingTheory
