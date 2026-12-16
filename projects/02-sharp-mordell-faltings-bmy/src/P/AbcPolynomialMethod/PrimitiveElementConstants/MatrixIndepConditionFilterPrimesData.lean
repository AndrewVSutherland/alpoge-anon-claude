module

public import P.AbcPolynomialMethod.GeneralPosition.TightAtom
public import P.ResidueGeometry.PrimeErrorTerms.IndepCondition

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.PrimePowerModules
open Ultralimits

structure MatrixIndepConditionFilterPrimesData (X : matrixInProof_7) (R : UltrafilterFilterAtTopUniformOnData) extends IndepCondition R where
  exact : ∀ᶠ p in R.filterPrimes, X p.2 (A.res p.2) R.n (ζ p) (mvPolynomialIff p.1)
  normal : ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → MixedSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)) a,
    IsUniformLocal (fun ω α => E α ω) →
      (ζ p E a).rankMeasure = ProbabilityTheory.gaussianReal 0 (RadialMetricAction.radius (ζ p E a) ^ 2).toNNReal

end ArithmeticProofFramework.PrimePowerModules
