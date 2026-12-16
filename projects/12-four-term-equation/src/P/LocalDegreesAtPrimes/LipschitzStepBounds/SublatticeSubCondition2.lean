module

public import P.LocalDegreesAtPrimes.LipschitzStepBounds.DegRed

@[expose] public section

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

def subringInProof_45 : Prop := ∀ (A : ArithmeticGaussianGeometry) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMeasure = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFiltration P y) w ≤ e →
  rankDistance (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def sublatticeSub : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def RangeStepCondition_2 : Prop := ∀ (A : ArithmeticGaussianGeometry) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logRel A m φ (w.shiftByNegFirstMoment.step a) (w'.shiftByNegFirstMoment.step (a - φ)) ≤ ∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ *
    dist ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w'))

def RangeStepCondition_4 : Prop := ∀ (A : ArithmeticGaussianGeometry) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → logRel A m φ (w.shiftByNegFirstMoment.step a) (w'.shiftByNegFirstMoment.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ valueEqZero_7 m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def ArithmeticBoundConditionCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (y : A.M.F) (a : ℤ) (k : ℕ), A.IsFiniteStepGenerated y →
  A.IsFiniteStepGenerated (AddMonoidAlgebraCondition.midNatAbs (a : ℝ) (k : ℝ≥0) y) ∧ A.IsFiniteStepGenerated (AddMonoidAlgebraCondition.natAbsShift (a : ℝ) (k : ℝ≥0) y)

def SupportMonomialCondition_2 : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), BinaryForms.IsIntegerStepWithin y ρ →
  d.D (AddMonoidAlgebraCondition.natAbsShift (a : ℝ) (k : ℝ≥0) y) + d.D (AddMonoidAlgebraCondition.midNatAbs (a : ℝ) (k : ℝ≥0) y) = d.D y

def SupportMonomialDegCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (d : ArakelovDegree A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (AddMonoidAlgebraCondition.midNatAbs (a : ℝ) (k : ℝ≥0) y)

end Arithmetic.E.BoundCondition

namespace Arithmetic.E.BoundCondition

def StabSubringCondition : Prop := SubDegCondition → uniformPointsIffValuationSubring
def LieSubringCondition : Prop := lieInProof → SubDegCondition → uniformPointsIffValuationSubring → AlgebraicNumbersIsCMCondition
def CoefficientNormFamCondition : Prop := R1Impl → R2Impl
def SubringSublatticeSubCondition : Prop := NumberFieldMvPolynomialCondition_2 → cardOnePoint → GaussianRealDistCondition
def SubringSublatticeSubCondition_2 : Prop := GaussianRealDistCondition → subringInProof_45
def SublatticeSubCondition : Prop := sublatticeSub → RangeStepCondition_2 → RangeStepCondition_4

end Arithmetic.E.BoundCondition

