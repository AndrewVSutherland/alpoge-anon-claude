import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M

open MvPolynomial

noncomputable section

def matrixInProof_162 {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def matrixInProof_129 : Matrix (Fin 3) (Fin 3) (CharpolyCarrier k) := matrixInProof_162 (YaImpl k) (ratFunc_6 k)

def V : Fin 3 → Derivation k (CharpolyCarrier k) (CharpolyCarrier k) := ![e k, h k, rangeIdentity_3 k]

def powerSeries_7 : Fin 3 → Fin 5 := ![2, 3, 4]

def matrixInProof_376 : Matrix (Fin 3) (Fin 3) (CharpolyCarrier k) := Matrix.of fun m i => V k m (X (powerSeries_7 i))

end Ring

def powerSeries_14 (δ : Derivation ℚ (CharpolyCarrier ℚ) (CharpolyCarrier ℚ)) (u : PowerSeries (CharpolyCarrier ℚ)) : PowerSeries (CharpolyCarrier ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def powerSeries_13 (b : CharpolyCarrier ℚ) : PowerSeries (CharpolyCarrier ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def matrixInProof_391 : ℕ → Matrix (Fin 3) (Fin 3) (CharpolyCarrier ℚ)
  | 0 => 1
  | j + 1 => (matrixInProof_391 j).map (D ℚ) + matrixInProof_391 j * matrixInProof_129 ℚ

def matrixPowerSeries : Matrix (Fin 3) (Fin 3) (PowerSeries (CharpolyCarrier ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • matrixInProof_391 j m k

def IntermediateFieldInrSubmodule : Prop := ∀ (k : Type) [CommRing k] (b : CharpolyCarrier k), D k (e k b) - e k (D k b) = ratFunc_6 k * h k b

def CoreConditionIntermediateField : Prop := ∀ (k : Type) [CommRing k] (b : CharpolyCarrier k),
  D k (h k b) - h k (D k b) = -2 * YaImpl k * e k b + 2 * ratFunc_6 k * rangeIdentity_3 k b

def SymInrSubmoduleCondition_2 : Prop := ∀ (k : Type) [CommRing k] (b : CharpolyCarrier k), D k (rangeIdentity_3 k b) - rangeIdentity_3 k (D k b) = -(YaImpl k * h k b)

def SymSubmoduleCondition_2 : Prop := ∀ (k : Type) [CommRing k], (matrixInProof_376 k).det = 24 * HasDerivAtCondition_2 k

def SubmoduleInrSubmoduleCondition : Prop := ∀ (k : Type) [CommRing k], D k (tendstoGtAtTop k) = -2 * YaImpl k * (2 * charpolyCarrier k - 1) * tendstoGtAtTop k

def PowerSeriesDerivativeCondition_4 : Prop :=
  matrixPowerSeries.map (PowerSeries.derivative (R := CharpolyCarrier ℚ)) =
    matrixPowerSeries.map (powerSeries_14 (D ℚ)) + matrixPowerSeries * (matrixInProof_129 ℚ).map (PowerSeries.C (R := CharpolyCarrier ℚ))

def PowerSeriesDerivativeCondition_2 : Prop := matrixPowerSeries.map (PowerSeries.derivative (R := CharpolyCarrier ℚ)) = (matrixInProof_129 ℚ).map powerSeries_13 * matrixPowerSeries

def PowerSeriesCondition_4 : Prop := ∀ (k : Fin 3) (b : CharpolyCarrier ℚ),
  powerSeries_14 (V ℚ k) (powerSeries_13 b) = ∑ m : Fin 3, matrixPowerSeries m k * powerSeries_13 (V ℚ m b)

def PowerSeriesCoeffCondition_6 : Prop :=
  PowerSeries.coeff 0 (matrixPowerSeries 0 2) = 0 ∧ PowerSeries.coeff 1 (matrixPowerSeries 0 2) = 0 ∧
    PowerSeries.coeff 2 (matrixPowerSeries 0 2) = YaImpl ℚ ^ 2

def M1Impl : Prop := IntermediateFieldInrSubmodule ∧ CoreConditionIntermediateField ∧ SymInrSubmoduleCondition_2 ∧ SymSubmoduleCondition_2 ∧ SubmoduleInrSubmoduleCondition ∧ PowerSeriesDerivativeCondition_4 ∧ PowerSeriesDerivativeCondition_2 ∧ PowerSeriesCondition_4 ∧ PowerSeriesCoeffCondition_6

section UltrafilterTendstoTendstoCharZero

variable {zilberPinkHeightsIdentity K : Type*} [Field zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]

def matrixInProof_135 (l : K) : Matrix (Fin 3) (Fin 3) K := matrixInProof_162 (IsogenyEstimates.a l) (1 / 2)

def UltrafilterTendstoTendstoCharZero (s : K) (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) : Prop :=
  Transcendental zilberPinkHeightsIdentity s ∧ Module.Finite (IntermediateField.adjoin zilberPinkHeightsIdentity {s}) K ∧
    ddImpl l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def matrixMulVec (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => ddImpl (n i) - ddImpl l * Matrix.mulVec (matrixInProof_135 l) n i

def matrixInProof_256 (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, matrixMulVec ddImpl l n, matrixMulVec ddImpl l (matrixMulVec ddImpl l n)] : Fin 3 → Fin 3 → K) j i

def AevalCondition_9 (d : Derivation zilberPinkHeightsIdentity K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (powerSeries_7 i)) =
    d (y 0) * aeval y (D ℤ (X (powerSeries_7 i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (powerSeries_7 i)))

end UltrafilterTendstoTendstoCharZero

def AlgebraicNumbersIsCMCondition : Prop :=
  ∀ (zilberPinkHeightsIdentity K : Type) [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]
    (s : K) (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l l' : K), UltrafilterTendstoTendstoCharZero s ddImpl l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map ddImpl = ddImpl l' • (matrixInProof_135 l' * Ψ) - ddImpl l • (Ψ * matrixInProof_135 l) → Ψ 0 2 = 0

def M3Impl : Prop :=
  ∀ (zilberPinkHeightsIdentity K : Type) [Field zilberPinkHeightsIdentity] [CharZero zilberPinkHeightsIdentity] [Field K] [Algebra zilberPinkHeightsIdentity K]
    (s : K) (ddImpl : Derivation zilberPinkHeightsIdentity K K) (l : K), UltrafilterTendstoTendstoCharZero s ddImpl l →
    ∀ n : Fin 3 → K, n ≠ 0 → (matrixInProof_256 ddImpl l n).det ≠ 0

end

end IsogenyEstimates.M
