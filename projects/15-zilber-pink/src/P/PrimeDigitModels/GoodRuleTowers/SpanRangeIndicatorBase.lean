module

public import P.PrimeDigitModels.GoodRuleTowers.HGToNNReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def spanUniv_10 (T : ∀ l : Λ, SubReadSurjReadData D n η l) (a : Λ × Fin n → ℝ≥0) : PrimePowerFiltrationRule W n := fun E =>
  boxSum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E

def spanRangeIndicatorBase_2 (D : PrimeDigitModel W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : PrimePowerFiltrationRule W n :=
  digitFiltration D n fun _ => 1 - ∑ l ∈ Λ, windowIndicator η l

end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
