import P.NumberFieldHouses.GaussianGeometryEstimates.Index
import P.NumberFieldHouses.GaussianGeometryEstimates.SubStepCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SubValuationConditionCondition : Prop :=
  ∀ A : SubmoduleMaskElimMaskData, (∀ S : A.M.Sub Unit, A.SubGenBotBotMemCases S → InrInlCondition_3.ValuationCondition (cutOutInWeightGt S)) ∧
    ∀ a b : InrInlCondition_3 A, InrInlCondition_3.ValuationCondition a → InrInlCondition_3.ValuationCondition b → InrInlCondition_3.ValuationCondition (a ⊔ b) ∧ InrInlCondition_3.ValuationCondition (a ⊓ b) ∧
      ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
        ∑' ℓ, w ℓ * (InrInlCondition_3.index (a ⊔ b) ℓ).toReal + ∑' ℓ, w ℓ * (InrInlCondition_3.index (a ⊓ b) ℓ).toReal =
          ∑' ℓ, w ℓ * (InrInlCondition_3.index a ℓ).toReal + ∑' ℓ, w ℓ * (InrInlCondition_3.index b ℓ).toReal + ∑' ℓ, w ℓ * A.B.relGrpOver_2 ℓ a.1 b.1

def SubPrimesCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}, NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Y → NumberFieldFinrankCondition_10.AntiAntitoneTopInfLeOfRightLeData r Z → ∀ {q : ℕ},
    2 * r ≤ 2 ^ q → Y (-r) = Z (-r) → (∀ j, A.SubGenBotBotMemCases (Y j) ∧ A.SubGenBotBotMemCases (Z j)) →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ {w : Nat.Primes → ℝ} {c : ℝ}, (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ {e : ℝ}, (∀ S S', A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.relGrpOver_2 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * (InrInlCondition_3.index (convInProof r Y Z i) ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (NumberFieldFinrankCondition_10.conv r Y Z i)

def PrimesScalarColumnImageCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}, 0 < δ → StepLogCondition y δ R → StepLogCondition z δ R →
    A.B.scalarColumnImage ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((convInProof ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal

def SubPrimesCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {y z : A.M.F} {δ R : ℝ}, 0 < δ → δ ≤ R → A.RangeStepCondition y → A.RangeStepCondition z → StepLogCondition y δ R → StepLogCondition z δ R →
    ∀ (χ : A.M.Sub Unit → ℝ), χ ⊥ = 0 → ∀ (w : Nat.Primes → ℝ) (c : ℝ), (∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) →
    ∀ e : ℝ, 0 ≤ e → (∀ S S', A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.B.relGrpOver_2 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) →
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.B.scalarColumnImage ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ))

def PrimesIntegralIdentityCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {y z : A.M.F} {δ R : ℝ}, 0 < δ → A.RangeStepCondition y → A.RangeStepCondition z → StepLogCondition y δ R → StepLogCondition z δ R →
    ∀ (ℓ : Nat.Primes) (n : A.X ℓ), (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0 →
      (A.natDegreeNeEval_2 ℓ).b y n + (A.natDegreeNeEval_2 ℓ).b z n - A.B.scalarColumnImage ℓ y z ≤ (A.natDegreeNeEval_2 ℓ).b (y ⊞₂ z) n

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.ConvIndexTheory
