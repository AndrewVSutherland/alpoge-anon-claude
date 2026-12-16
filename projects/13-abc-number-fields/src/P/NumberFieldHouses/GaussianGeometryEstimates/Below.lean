import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticAction
import P.AbcPolynomialMethod.WittExtensionAxioms.LamCondition
import P.GaussianGeometryMethod.UltralimitSequences.DepLaws
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity topBot SubmoduleLiftCondition)

namespace SubmoduleMaskElimMaskData
variable (A : SubmoduleMaskElimMaskData)
def FamIsClosedIInterData (R : ℕ) (D : ℝ) (y : A.M.F) : Prop := A.RangeStepCondition y ∧ BinaryForms.IsIntegerStepWithin y R ∧ A.D y ≤ D
def BelowInProof (f : A.PrImpl → ℝ) (g : Nat.Primes → ℝ) : Prop :=
  (∀ P, 0 ≤ f P) ∧ ∀ (P : Nat.Primes) (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)), ∑ τ ∈ s, f ⟨P, τ⟩ ≤ A.dim * g P
structure MvPolynomialPolynomialConstBallData (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F) where
  E : A.B.SupportMonomialDataMatrixDegData k
  existsIsUnitFactorial : ∀ v, E.existsIsUnitFactorial v = PrimesMassTheory.existsIdealMvPolynomial (N v)
  lab : ∀ v, E.z v = z v
  range : ∀ v, E.R v = R
  diteEqLeftConstEq : E.H = H
  inj : Function.Injective N
  le : ∀ v, |N v| ≤ H
variable {A} in
def MvPolynomialPolynomialConstBallData.ringHomBound {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries) :
    A.M.F :=
  C.E.ringHomBound ((s : A.F), 1)
end SubmoduleMaskElimMaskData

def PrimePadicValNatCondition (g : Nat.Primes → ℝ) (X : ℝ) : Prop :=
  (∀ P, 0 ≤ g P) ∧ ∀ s : Finset Nat.Primes, ∑ P ∈ s, g P * Real.log (P : ℕ) ≤ X
def logInProof_6 (c : ℝ) (k R H : ℕ) : ℝ := c * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R))

variable (A : SubmoduleMaskElimMaskData) (c : ℝ)
structure BoxSupportMonomialScalarColumnData : Prop where
  box : ∀ (y z : A.M.F) (R : ℕ), 1 ≤ R → A.RangeStepCondition y → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R →
    PrimePadicValNatCondition (fun ℓ => A.B.scalarColumnImage ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + c * R * Real.log (2 * R)) ∧
    A.BelowInProof (fun P => dist (A.resInProof P (y ⊞₂ z)) (A.resInProof P y ⊞₂ A.resInProof P z) ^ 2)
        (fun ℓ => 8 * R * A.B.scalarColumnImage ℓ y z) ∧
    A.BelowInProof (fun P => conePairing (A.resInProof P y) (A.resInProof P z) - conePairing y z) (fun ℓ => 4 * R * A.B.scalarColumnImage ℓ y z)
  sup : ∀ U U' : A.M.Sub Unit, A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    PrimePadicValNatCondition (fun ℓ => A.B.relGrpOver_2 ℓ U U') (4 - A.asIdealEqP U - A.asIdealEqP U') ∧
    A.asIdealEqP U + A.asIdealEqP U' - 4 ≤ A.asIdealEqP (U ⊔ U') ∧ A.asIdealEqP U + A.asIdealEqP U' - 4 ≤ A.asIdealEqP (U ⊓ U') ∧
    A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊔ U')) (A.polynomialIdentity P U ⊔ A.polynomialIdentity P U'))
        (fun ℓ => A.B.relGrpOver_2 ℓ U U') ∧
    A.BelowInProof (fun P => RealValuedLattice.rankDistance (A.polynomialIdentity P (U ⊓ U')) (A.polynomialIdentity P U ⊓ A.polynomialIdentity P U'))
        (fun ℓ => A.B.relGrpOver_2 ℓ U U')
  step : ∀ (y : A.M.F) (R : ℕ) (l : ℤ), A.RangeStepCondition y → BinaryForms.IsIntegerStepWithin y R → -A.asIdealEqP (y.step l) ≤ A.D y
  ext : ∀ (y : A.A₀.M.F) (R : ℕ), A.A₀.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y R → A.FamIsClosedIInterData R (A.d₀.D y) (A.B.derivationInProof_8 y)

structure PrimesSubgroupEquivPolynomialData : Prop where
  inv : ∀ (q : Nat.Primes) (g : subgroupEquiv) (n : A.X q),
      (∀ T, A.SubGenBotBotMemCases T → A.polynomialInProof_2 q (g • n) (A.cardPos_2 g T) = A.polynomialInProof_2 q n T) ∧
    ∀ y, A.RangeStepCondition y → A.logInProof_2 q (g • n) (g • y) = A.logInProof_2 q n y
  evalBoundInProof : ∀ (q : Nat.Primes) (n n' : A.X q), (A.natDegreeNeEval_2 q).integralIdentity n = 0 → (A.natDegreeNeEval_2 q).integralIdentity n' = 0 →
    (∀ T, |A.polynomialInProof_2 q n T - A.polynomialInProof_2 q n' T| ≤ Real.log q * dist n n') ∧
    (∀ y, |A.logInProof_2 q n y - A.logInProof_2 q n' y| ≤ Real.log q * (radius y.shiftByNegFirstMoment * dist n n')) ∧
    ∀ S T : A.M.Sub Unit, |A.B.grpOverPrimes q S n - A.B.grpOverPrimes q T n| ≤ √(RealValuedLattice.rankDistance S T) * dist n L2Point.o
  ind : ∀ (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (x : ℝ≥0), (A.natDegreeNeEval_2 q).integralIdentity n = 0 →
    A.logInProof_2 q n (x • L2Filtration.ofLatticeElement T) = -(x * A.polynomialInProof_2 q n T)
  box : ∀ (q : Nat.Primes) (n : A.X q) (y z : A.M.F) (R : ℕ), (A.natDegreeNeEval_2 q).integralIdentity n = 0 → 1 ≤ R →
      A.RangeStepCondition y → A.RangeStepCondition z →
    BinaryForms.IsIntegerStepWithin y R → BinaryForms.IsIntegerStepWithin z R → A.logInProof_2 q n (y ⊞₂ z) ≤
        A.logInProof_2 q n y + A.logInProof_2 q n z + c * R * Real.log (2 * R)
  fromColsBound : ∀ (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.SubGenBotBotMemCases S → A.SubGenBotBotMemCases T → 0 ≤
      A.B.boundConditionPrimesLog q S T ∧
    A.polynomialInProof_2 q n S + A.polynomialInProof_2 q n T + A.B.boundConditionPrimesLog q S T ≤ A.polynomialInProof_2 q n (S ⊔ T) + A.polynomialInProof_2 q n (S ⊓ T) + 4
  logPos : ∀ (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ), (A.natDegreeNeEval_2 q).integralIdentity n = 0 →
      A.RangeStepCondition y → BinaryForms.IsIntegerStepWithin y R →
    0 < L → A.FamIsClosedIInterData (R + L) (A.D y) (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) ∧
    radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).shiftByNegFirstMoment ≤ radius y.shiftByNegFirstMoment ∧
    (∀ P, A.resInProof P (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) =
        Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (A.resInProof P y)) ∧
    ∃ l : ℤ, a < l ∧ l ≤ a + L ∧
      A.logInProof_2 q n (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) - A.logInProof_2 q n y ≤ L * A.polynomialInProof_2 q n (y.step l)
  mvPolynomialEqLam : ∀ (q : Nat.Primes) (x Θ T : A.M.F), (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval x) + conePairing T.shiftByNegFirstMoment Θ.shiftByNegFirstMoment -
    radius T.shiftByNegFirstMoment * √(2 * A.B.matrixSupportMonomial q Θ x) ≤ (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval (x ⊞₂ Θ))
  cross : ∀ (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0), A.RangeStepCondition w → A.RangeStepCondition Θ →
      BinaryForms.IsIntegerStepWithin w R → BinaryForms.IsIntegerStepWithin Θ R →
    0 < N → A.B.matrixSupportMonomial q (m • Θ) (m • w) ≤
        m * (A.B.scalarColumnImage q ((N : ℝ≥0) • w) Θ + m * radius Θ.shiftByNegFirstMoment ^ 2 / (2 * N))

structure PrimesSubNormFinrankData : Prop where
  le : ∀ (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepConditionNorm q a U U' ∧ A.B.indepConditionNorm q a U U' ≤ normFinrank a * RealValuedLattice.rel U U'
  triImpl : ∀ (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepConditionNorm q a U hGt_10 ≤ A.B.indepConditionNorm q a U U' + A.B.indepConditionNorm q a U' hGt_10
  index : ∀ (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.indepConditionNorm q a (U ⊔ U') V ≤ A.B.indepConditionNorm q a U V + A.B.indepConditionNorm q a U' V + A.B.boundConditionPrimesLog q U U' ∧
    A.B.indepConditionNorm q a V (U ⊓ U') ≤ A.B.indepConditionNorm q a V U + A.B.indepConditionNorm q a V U' + A.B.boundConditionPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RealValuedLattice.rel U U' - A.B.indepConditionNorm q a U U' ≤ A.B.boundConditionPrimesLog q U U'

structure CardInjectiveSupportMonomialPrimes : Prop where
  cardInProof_4 : ∀ (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.RangeStepCondition (z v) ∧ BinaryForms.IsIntegerStepWithin (z v) R) → Nonempty (A.MvPolynomialPolynomialConstBallData k R H N z)
  height : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries), (∀ v, s ≠ N v) → A.FamIsClosedIInterData (k * R)
    (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * varLocalHeight s + 2 *
        (k * R) * logFinrank_2 A.F + logInProof_6 c k R H) (C.ringHomBound s)
  red : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z), ∃ (f : A.PrImpl → ℝ) (g : Nat.Primes → ℝ), A.BelowInProof f g ∧
    PrimePadicValNatCondition g (2 * (k * R) * (∑ v, A.D (z v) + logInProof_6 c k R H)) ∧ ∀ (P : A.PrImpl) (s : A.idealMvPowerSeries),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.resInProof P (C.ringHomBound s))
        (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v))
                 (onePointSubfield_2 (P.2 s))) ^ 2 ≤ 4 * (k * R) * f P
  mvPolynomialInProof_4 : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (u : ℕ), 0 < u → (∀ v, N v < 0) → A.D (C.ringHomBound u) ≤
      ∑ v, A.D (z v) +
    Real.log u * (radius (C.ringHomBound u).shiftByNegFirstMoment * (∑ v, radius (z v).shiftByNegFirstMoment - radius (C.ringHomBound u).shiftByNegFirstMoment)) +
        (k + 1) * logInProof_7 c k R H
  step : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z), 2 ≤ k → (∀ v, N v < 0) → ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCondition g (∑ v, A.D (z v) + logInProof_6 c k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.ringHomBound 0))
          ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.ringHomBound ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)
  level : ∀ {k R H N z} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (q : Nat.Primes) (s u : A.idealMvPowerSeries) (G L : ℕ) (a₀ : ℤ), 2 ≤
      k → s ≠ 0 → u ∣ s →
    (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepConditionNorm q (u ^ G) ((C.ringHomBound 0).step a) ((C.ringHomBound s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.ringHomBound 0) + logInProof_6 c k R H

structure ModelCondition : Prop where
  nonneg : 0 ≤ c
  box : BoxSupportMonomialScalarColumnData A c
  twist : PrimesSubgroupEquivPolynomialData A c
  len : PrimesSubNormFinrankData A
  aevalEqAlgebraMap : CardInjectiveSupportMonomialPrimes A c

def ModelConditionCondition_3 : Prop := ∀ A : SubmoduleMaskElimMaskData, ModelCondition A 2000

end Arithmetic.AllDegreesForm.GaussianGeometryMethod
