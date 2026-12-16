import P.NumberFieldHouses.GaussianGeometryEstimates.Below

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSubgroupEquivCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (g : subgroupEquiv) (n : A.X q),
      (∀ T, A.SubGenBotBotMemCases T → A.polynomialInProof_2 q (g • n) (A.cardPos_2 g T) = A.polynomialInProof_2 q n T) ∧
    ∀ y, A.RangeStepCondition y → A.logInProof_2 q (g • n) (g • y) = A.logInProof_2 q n y

def PrimesIntegralIdentityCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n n' : A.X q), (A.natDegreeNeEval_2 q).integralIdentity n = 0 → (A.natDegreeNeEval_2 q).integralIdentity n' = 0 →
    (∀ T, |A.polynomialInProof_2 q n T - A.polynomialInProof_2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logInProof_2 q n y - A.logInProof_2 q n' y| ≤ Real.log q * (radius y.shiftByNegFirstMoment * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpOverPrimes q S n - A.B.grpOverPrimes q T n| ≤ √(RealValuedLattice.rankDistance S T) * dist n L2Point.o

def PrimesSubCondition_6 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natDegreeNeEval_2 q).integralIdentity n = 0 →
    A.logInProof_2 q n (x • L2Filtration.ofLatticeElement T) = -(x * A.polynomialInProof_2 q n T)

def PrimesIntegralIdentityCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natDegreeNeEval_2 q).integralIdentity n = 0 → 1 ≤ R →
      A.RangeStepCondition y →
    A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    A.logInProof_2 q n (y ⊞₂ z) ≤ A.logInProof_2 q n y + A.logInProof_2 q n z + 2000 * R * Real.log (2 * R)

def PrimesSubCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases T → 0 ≤
      A.B.boundConditionPrimesLog q S T ∧
    A.polynomialInProof_2 q n S + A.polynomialInProof_2 q n T + A.B.boundConditionPrimesLog q S T ≤ A.polynomialInProof_2 q n (S ⊔ T) + A.polynomialInProof_2 q n (S ⊓ T) + 4

def PrimesIntegralIdentityCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natDegreeNeEval_2 q).integralIdentity n = 0 →
      A.RangeStepCondition y →
    BinaryForms.IsIntegerStepWithin y R → 0 < L → A.FamIsClosedIInterData (R + L) (A.D y) (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment ∧
    (∀ P, A.resInProof P (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) =
        Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (A.resInProof P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logInProof_2 q n (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) - A.logInProof_2 q n y ≤ L * A.polynomialInProof_2 q n (y.step l)

def PrimesMatrixCondition_6 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (x Θ T : A.M.F), (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment -
    radius T.shiftByNegFirstMoment * √(2 * A.B.matrixSupportMonomial q Θ x) ≤ (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval (x ⊞₂ Θ))

def PrimesSupportMonomialCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.RangeStepCondition w → A.RangeStepCondition Θ →
      BinaryForms.IsIntegerStepWithin w R →
    BinaryForms.IsIntegerStepWithin Θ R → 0 < N →
    A.B.matrixSupportMonomial q (m • Θ) (m • w) ≤ m *
        (A.B.scalarColumnImage q ((N : ℝ≥0) • w) Θ + m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
