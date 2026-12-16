import P.LocalDegreesAtPrimes.LipschitzStepBounds.DegRed

section

open scoped NNReal BigOperators

noncomputable section

namespace Arithmetic.E.BoundCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules RadialMetricAction RealValuedLattice
open ArithmeticProofFramework.Ultralimits.IndepCondition (valueEqZero_7)

def NumberFieldMvPolynomialCondition_2 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gaussianRealReal d b - gaussianRealReal d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def cardOnePoint : Prop := ∀ (L : Type) [CompleteRankLattice L] (y : L2Filtration L) (v : ℝ≥0), 0 < v →
  y.rankMeasure = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gaussianRealReal (Real.sqrt v) c

def GaussianRealDistCondition : Prop := ∀ (L : Type) [CompleteRankLattice L] (x w : L2Filtration L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMeasure = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  rankDistance (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def subringInProof_45 : Prop := ∀ (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.rankMeasure = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFiltration P y) w ≤ e →
  rankDistance (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end Arithmetic.E.BoundCondition

namespace Arithmetic.E.BoundCondition

def StabSubringCondition : Prop := SubDegCondition → uniformPointsIffValuationSubring
def LieSubringCondition : Prop := lieInProof → SubDegCondition → uniformPointsIffValuationSubring → AlgebraicNumbersIsCMCondition
def CoefficientNormFamCondition : Prop := R1Impl → R2Impl
def SubringSublatticeSubCondition : Prop := NumberFieldMvPolynomialCondition_2 → cardOnePoint → GaussianRealDistCondition
def SubringSublatticeSubCondition_2 : Prop := GaussianRealDistCondition → subringInProof_45

end Arithmetic.E.BoundCondition
