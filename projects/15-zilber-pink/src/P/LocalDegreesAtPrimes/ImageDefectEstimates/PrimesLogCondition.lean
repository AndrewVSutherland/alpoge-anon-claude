import P.LocalDegreesAtPrimes.PadicLogBounds.RangeToReal

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def IocStepCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y : A.M.F) (R : ℕ), A.RangeStepCondition y → BinaryForms.IsIntegerStepWithin y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.asIdealEqP (y.step i)

def LogDegCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
    ∑ v, -A.D (E.z v) - 300 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)

def SubDegCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGaussianGeometry.IsStepGenerated S →
    A.dg.deg S + A.B.rankLeMinpoly (PadicValIntPureTheory.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap (intMatrixCast A.F (PadicValIntPureTheory.ev 0 e))) +
        A.dg.deg (S.map (intMatrixCast A.F (PadicValIntPureTheory.ev 0 e))) + 2 * lamBinEntropy (e + 1)

def SubDegCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGaussianGeometry.IsStepGenerated S →
    A.dg.deg (S.map (intMatrixCast A.F (PadicValIntPureTheory.renameLeAdd e))) ≤ A.dg.deg S + 2 * lamBinEntropy (2 * e + 1)

def PrimesToRealCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k), E.subalgebraMvPolynomial (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1)) + A.asIdealEqP ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEntropy (2 * e + 2)

def PrimesLogCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k), E.subalgebraMvPolynomial (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.ringHomBound (0, 1)) + 400 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
