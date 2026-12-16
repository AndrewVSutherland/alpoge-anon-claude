import P.AbcPolynomialMethod.RankDimensionComparison.ArithmeticConstantFamilyCondition
import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant
import P.AbcPolynomialMethod.GeneralPosition.DepEx

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantFamily
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

def PrimeNeZeroCondition_87 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ) (s : UltrafilterTendstoAtTopRepData) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResidueGeometry.ResidueGaussianGeometry p) (ζ : BotStepLinesCases W n) (σ : ℝ)
    (E : G.matrixInProof_2 dep → ResidueGeometry.MixedSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
    PrimePowerModules.ValuationSubringMvPolynomial ζ (σ ^ 2) → ResidueGeometry.IsUniformLocal (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ G.relDep s ζ E σ ∧ ∀ x x' : submoduleInProof_6 (IhCases ι V), x.ForAllDataInProof (IhCases.SubringLamCondition k) → x'.ForAllDataInProof (IhCases.SubringLamCondition k) →
      PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2 x + PrimePowerModules.WittCellGeometry.subalgebraMvPolynomial_2 x' ≤ k →
      |RealValuedLattice.rel (G.subInProof_4 s ζ E σ y x) (G.subInProof_4 s ζ E σ y x') - G.relDep s ζ E σ * comapInProof p dep (s.N * σ) y x x'| ≤
        1 / k * G.relDep s ζ E σ

def DepCondition_14 : Prop := G.DepPrimeNeZeroDepData → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (C ε : ℝ) (hε : 0 < ε), 0 ≤ C → DepConditionDepCondition dep C 1 → ε ≤ 1 → 100 * ((eighthPowerGapRatio dep : ℝ) + 1) * ε ≤ 1 →
  C * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : PrimePowerModules.WittCellGeometry.IdealIndRenameBindData, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧
    P.SubringLamCondition (PrimePowerModules.WittCellGeometry.fIff dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (PrimePowerModules.WittCellGeometry.coeffCondition (PrimePowerModules.WittCoordinatePolynomials.elimInr dep) P.N)) →
  PrimeNeZeroCondition_87 dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def MaxMinMaxCondition : Prop :=
  (∀ b : ℕ, 1 ≤ b → 0 ≤ maxInProof_15 b ∧ maxInProof_15 b ≤ 10 ^ 4 * (b : ℝ) ^ 2 * (2 * (b : ℝ)) ^ b) ∧
  ∀ b k : ℕ, 1 ≤ k → 0 < minMax_2 b k ∧ minMax_2 b k ≤ 1 ∧ 100 * ((b : ℝ) + 1) * minMax_2 b k ≤ 1 ∧
    maxInProof_15 b * k * minMax_2 b k ≤ 1 / k

def ComparisonConstantMaxCondition : Prop := ∀ b n k : ℕ, 1 ≤ b → 1 ≤ n → 1 ≤ k →
  1 ≤ maxSqrt b n (minMax_2 b k) ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (minMax_2 b k / maxSqrt b n (minMax_2 b k)) ∧
  maxSqrt b n (minMax_2 b k) ≤ comparisonConstant b n k ∧
  1 ≤ (comparisonConstant b n k : ℝ) * (maxMaxSqrt b n (minMax_2 b k) / 2) ∧
  max (maxMaxSqrt_2 b n (minMax_2 b k)) (maxMaxSqrt_3 b n (minMax_2 b k)) ≤ comparisonConstant b n k
def ArithmeticConstantFamilyCondition_12 : Prop := MaxMinMaxCondition → ComparisonConstantMaxCondition

def ComparisonConstantComputable : Prop := ∀ b b' n n' k k' : ℕ, b ≤ b' → n ≤ n' → k ≤ k' → comparisonConstant b n k ≤ comparisonConstant b' n' k'
def ComputableComparisonConstant : Prop := Computable comparisonConstantDiagonal

end Arithmetic.E.ConstantFamily
