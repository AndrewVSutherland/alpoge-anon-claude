import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.TaylorExpansion
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation
import P.EllipticTranscendence.DifferentialElimination.NumberFieldLamCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M

open MvPolynomial IsogenyEstimates.E IsogenyEstimates.G

noncomputable section

def MatrixCondition_56 : Prop := ∀ (k : Fin 3) (j : ℕ), (matrixInProof_391 j).map (V ℚ k) = 0

def PowerSeriesDerivativeCondition_3 : Prop := ∀ b : CharpolyCarrier ℚ,
  powerSeries_14 (D ℚ) (powerSeries_13 b) = PowerSeries.derivative (R := CharpolyCarrier ℚ) (powerSeries_13 b) ∧
    PowerSeries.derivative (R := CharpolyCarrier ℚ) (powerSeries_13 b) = powerSeries_13 (D ℚ b)

def DerivationDetCondition : Prop :=
  ∀ (zilberPinkHeightsIdentity K : Type) [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K] (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l l' : K)
    (n n' : Fin 3 → K), (matrixInProof_256 ddImpl l n).det ≠ 0 →
    (matrixInProof_256 ddImpl l n).det • matrixMulVec ddImpl l' (matrixMulVec ddImpl l' (matrixMulVec ddImpl l' n')) =
      (matrixInProof_256 ddImpl l' n').mulVec ((matrixInProof_256 ddImpl l n).adjugate.mulVec (matrixMulVec ddImpl l (matrixMulVec ddImpl l (matrixMulVec ddImpl l n)))) →
    (matrixInProof_256 ddImpl l' n' * (matrixInProof_256 ddImpl l n)⁻¹).map ddImpl =
      ddImpl l' • (matrixInProof_135 l' * (matrixInProof_256 ddImpl l' n' * (matrixInProof_256 ddImpl l n)⁻¹)) -
        ddImpl l • ((matrixInProof_256 ddImpl l' n' * (matrixInProof_256 ddImpl l n)⁻¹) * matrixInProof_135 l)

def CharZeroDerivationCondition_16 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (HasDerivAtCondition_2 ℤ) ≠ 0 → ∃! n : Fin 3 → K, AevalCondition_9 d y n

def CharZeroLamCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier]
    (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier) (i : Fin 10),
    1024 ≤ δ → LamAevalCondition x z δ ξ lam mu m → IntermediateFieldAdjoinCondition_8 z δ ξ m η → mvPolynomialEqDet z lam m η ≠ 0 →
    i.val < z → DetIdentityCondition z η d i →
      (∀ n : Fin 3 → FractionRingMvPolynomialCarrier, AevalCondition_9 d (aevalLam lam η) n → ∀ k, n k ∈ frameInProof z δ lam m η 1) ∧
        ∀ n' : Fin 3 → FractionRingMvPolynomialCarrier, AevalCondition_9 d (aevalLam_2 lam η) n' → ∀ k, n' k ∈ frameInProof z δ lam m η 1

def NumberFieldValuationCondition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), ValuationCondition y → ValuationCondition q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → LamAevalCondition (appendInProof y q) z δ ξ lam mu m →
    ∀ (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier),
    IntermediateFieldAdjoinCondition_8 z δ ξ m η → aeval (aevalLam lam η) (tendstoGtAtTop ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (aevalLam lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → AevalCondition_9 (d i) (aevalLam lam η) 0) →
      IsogenyEstimates.Core.IntermediateFieldSubmoduleMatrixData y (δ ^ 14)

def NumberFieldValuationCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), ValuationCondition y → ValuationCondition q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → LamAevalCondition (appendInProof y q) z δ ξ lam mu m →
    ∀ (FractionRingMvPolynomialCarrier : Type) [Field FractionRingMvPolynomialCarrier] [CharZero FractionRingMvPolynomialCarrier] (η : Fin 10 → FractionRingMvPolynomialCarrier) (d : Fin 10 → Derivation ℚ FractionRingMvPolynomialCarrier FractionRingMvPolynomialCarrier),
    IntermediateFieldAdjoinCondition_8 z δ ξ m η → aeval (aevalLam lam η) (tendstoGtAtTop ℤ) = 0 ∧ aeval (aevalLam_2 lam η) (tendstoGtAtTop ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → DetIdentityCondition z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (aevalLam lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → FractionRingMvPolynomialCarrier,
    AevalCondition_9 (d i) (aevalLam lam η) n → AevalCondition_9 (d i) (aevalLam_2 lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation FractionRingMvPolynomialCarrier (WithTop ℤ)) (π : FractionRingMvPolynomialCarrier), AlgebraMapCondition_10 (κ := intermediateFieldInProof_26 z η) (η w) nu π →
    0 < nu (aevalLamLam lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (mvPolynomialInProof_156 (relInProof δ) i')) / ((relInProof δ).factorial : FractionRingMvPolynomialCarrier)) ≤
          (((relInProof δ : ℕ) : ℤ) : WithTop ℤ)

end

end IsogenyEstimates.M
