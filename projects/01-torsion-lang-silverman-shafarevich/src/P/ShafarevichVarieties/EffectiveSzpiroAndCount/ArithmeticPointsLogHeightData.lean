import P.ShafarevichVarieties.EffectiveSzpiroAndCount.HeightTransfer
import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition

noncomputable section

open NumberField Module

namespace SmoothHypersurfaces.EffectiveFormImpl

def NumberFieldCondition_38 : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  MvPolynomialSubmoduleSubgroupData b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  MvPolynomialSubmoduleSubgroupData b y (fun j => factorialBound ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (ackMembership τ) ≤ m * Arithmetic.V.infinitePlaceMult J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure ArithmeticPointsLogHeightData : Prop where
  hMap_60 : CharZeroAbsoluteValueCondition_3 → NumberFieldCondition_38
  arithmeticPoints_4 : PrimrecFactorialCondition → MvPolynomialTotalDegreeCondition_9 → NumberFieldPolynomialCondition → NumberFieldCondition_38 → Arithmetic.PointsImpl.TowerCondition → PrimrecNumberFieldCondition

end SmoothHypersurfaces.EffectiveFormImpl
