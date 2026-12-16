import P.LocalDegreesAtPrimes.LipschitzStepBounds.PadicValIntPrimes

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)

def contDiffAtEqFderiv {A : ArithmeticGaussianGeometry} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).isUnitIffEval x) - conePairing x.shiftByNegFirstMoment z.shiftByNegFirstMoment

def SubgroupEquivSubCondition : Prop := ∀ (A : ArithmeticGaussianGeometry) (g : renamingGroup MixedAlphabetIndex) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  BoundCondition.logRel A m φ (cardPos_2 A g U) (cardPos_2 A g U') = BoundCondition.logRel A m φ U U'

def submonoidInProof : Prop := ∀ (A : ArithmeticGaussianGeometry) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment - radius T.shiftByNegFirstMoment * √(2 * contDiffAtEqFderiv q Θ x) ≤
      (A.pl q).b T ((A.pl q).isUnitIffEval (x ⊞₂ Θ))

def idealMvPowerSeries_3 : Prop := ∀ (A : ArithmeticGaussianGeometry) (_ : ArakelovDegree A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.IsFiniteStepGenerated w → A.IsFiniteStepGenerated Θ →
  BinaryForms.IsIntegerStepWithin w R → BinaryForms.IsIntegerStepWithin Θ R → 0 < N →
  contDiffAtEqFderiv q (m • Θ) (m • w) ≤ m * (A.scalarColumnImage q ((N : ℝ≥0) • w) Θ + m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N))

def ArithmeticCondition_191 : Prop := C2Impl → matrixLeSubmodule
def ArithmeticCondition_153 : Prop := MvPolynomialAlgebraicNumbers → matrixLeSubmodule → evalNeEvalEval

structure PostCarrier : Prop where
  dvdRflAlg : evalNeEvalEval
  t1 : LieCastCondition
  t2 : T2Impl
  t3Impl : SpanBoundArithmeticActionCondition
  univPiFinset : ArithmeticActionSpanBoundCondition
  ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition
  powBoundInProof_10 : PrimesSubCondition
  t8 : SubgroupEquivSubCondition
  g1 : submonoidInProof
  g2 : idealMvPowerSeries_3

theorem postCarrier_2 (c1 : MvPolynomialAlgebraicNumbers) (c2 : C2Impl) (ofNatCond_2 : ArithmeticCondition_191) (dvdRflAlg : ArithmeticCondition_153) (t1 : LieCastCondition) (t2 : T2Impl) (t3Impl : SpanBoundArithmeticActionCondition) (univPiFinset : ArithmeticActionSpanBoundCondition)
    (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) (powBoundInProof_10 : PrimesSubCondition)
    (t8 : SubgroupEquivSubCondition) (g1 : submonoidInProof) (g2 : idealMvPowerSeries_3) : PostCarrier :=
  ⟨dvdRflAlg c1 (ofNatCond_2 c2), t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, t8, g1, g2⟩

end Arithmetic.E.ValuationSubringMvPolynomial
