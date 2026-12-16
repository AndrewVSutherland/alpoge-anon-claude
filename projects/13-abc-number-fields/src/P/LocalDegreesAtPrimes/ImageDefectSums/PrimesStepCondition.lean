import P.NumberFieldHouses.GaussianGeometryEstimates.Below

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSubCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.indepConditionNorm q a U U' ∧ A.B.indepConditionNorm q a U U' ≤ normFinrank a * RealValuedLattice.rel U U'

def PrimesSubCondition_12 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' hGt_10 : A.M.Sub Unit), a ≠ 0 →
    A.B.indepConditionNorm q a U hGt_10 ≤ A.B.indepConditionNorm q a U U' + A.B.indepConditionNorm q a U' hGt_10

def PrimesSubCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (q : Nat.Primes) (a : A.idealMvPowerSeries) (U U' V : A.M.Sub Unit), a ≠ 0 → A.SubGenBotBotMemCases U → A.SubGenBotBotMemCases U' →
    A.B.indepConditionNorm q a (U ⊔ U') V ≤ A.B.indepConditionNorm q a U V + A.B.indepConditionNorm q a U' V + A.B.boundConditionPrimesLog q U U' ∧
    A.B.indepConditionNorm q a V (U ⊓ U') ≤ A.B.indepConditionNorm q a V U + A.B.indepConditionNorm q a V U' + A.B.boundConditionPrimesLog q U U' ∧
    normFinrankPadicValInt q a * RealValuedLattice.rel U U' - A.B.indepConditionNorm q a U U' ≤ A.B.boundConditionPrimesLog q U U'

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def InjectiveSupportMonomialCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (k R H : ℕ) (N : Fin k → ℤ) (z : Fin k → A.M.F), Function.Injective N →
      (∀ v, |N v| ≤ H) → 1 ≤ H →
    (∀ v, A.RangeStepCondition (z v) ∧ BinaryForms.IsIntegerStepWithin (z v) R) → Nonempty (A.MvPolynomialPolynomialConstBallData k R H N z)

def LogFinrankLogCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (s : A.idealMvPowerSeries),
      (∀ v, s ≠ N v) →
    A.FamIsClosedIInterData (k * R) (∑ v, A.D (z v) + 4 * (k * R : ℝ) ^ 2 * varLocalHeight s + 2 * (k * R) * logFinrank_2 A.F +
      logInProof_6 2000 k R H) (C.ringHomBound s)

def PrimesBelowCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z),
    ∃ (f : A.PrImpl → ℝ) (g : Nat.Primes → ℝ), A.BelowInProof f g ∧
    PrimePadicValNatCondition g (2 * (k * R) * (∑ v, A.D (z v) + logInProof_6 2000 k R H)) ∧ ∀ (P : A.PrImpl) (s : A.idealMvPowerSeries),
        2 * H < (P.1 : ℕ) →
      (∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1))) → dist (A.resInProof P (C.ringHomBound s))
        (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) (fun v => A.resInProof P (z v))
                 (onePointSubfield_2 (P.2 s))) ^ 2 ≤
          4 * (k * R) * f P

def LogCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z)
      (u : ℕ), 0 < u →
    (∀ v, N v < 0) → A.D (C.ringHomBound u) ≤ ∑ v, A.D (z v) +
      Real.log u * (radius (C.ringHomBound u).shiftByNegFirstMoment * (∑ v, radius (z v).shiftByNegFirstMoment - radius (C.ringHomBound u).shiftByNegFirstMoment)) +
          (k + 1) * logInProof_7 2000 k R H

def PrimesLogCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z), 2 ≤ k →
      (∀ v, N v < 0) →
    ∃ g : Nat.Primes → ℝ,
    PrimePadicValNatCondition g (∑ v, A.D (z v) + logInProof_6 2000 k R H) ∧ ∀ (q : Nat.Primes) (m : ℕ),
      dist ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.ringHomBound 0))
        ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • (k : ℝ≥0)⁻¹ • C.ringHomBound ((q : ℕ) ^ m))) ≤
        2 * m + √(m ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * g q / k)

def PrimesStepCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z)
      (q : Nat.Primes) (s u : A.idealMvPowerSeries)
    (G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 → u ∣ s → (∀ v, N v ≠ 0) → (∀ v, s ≠ N v) → 0 < L →
    ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
      L * A.B.indepConditionNorm q (u ^ G) ((C.ringHomBound 0).step a) ((C.ringHomBound s).step ((a : ℝ) - G * k)) ≤
        ∑ v, A.D (z v) - A.D (C.ringHomBound 0) + logInProof_6 2000 k R H

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

end

end
