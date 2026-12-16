import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesRelCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def toAffinePoint_18 {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.existsIsUnitFactorial v 0 0 * p.1 + E.existsIsUnitFactorial v 0 1 * p.2

def addLeCard (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (intMatrixCast A.F t)) +
    A.B.rankLeMinpoly t S

def IsCoprimeSupportMonomialCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.sumR →
    addLeCard A (E.sections (j + 1)) (BinaryForms.monomialRow p (j + 1)) ≤
      j * ht p * FiniteMassSubmoduleSystem.rank ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) + 3 * lamBinEntropy
          (4 * E.sumR + 1)

def SubIsCoprimeCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toGaussianGeometry.IsStepGenerated S →
    A.dg.deg (S.map (intMatrixCast A.F (BinaryForms.linearMulMatrix p.2 (-p.1) e))) ≤
        A.dg.deg S - FiniteMassSubmoduleSystem.rank S * ht p + 2 * lamBinEntropy (2 * e + 1)

def PrimesPadicValIntCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).firstMoment) * padicValInt ℓ (toAffinePoint_18 E v p) *
        FiniteMassSubmoduleSystem.rank ((E.sections e).map (intMatrixCast A.F (BinaryForms.monomialRow p e))) -
      A.B.grpOverPrimes ℓ ((E.sections e).map (intMatrixCast A.F (BinaryForms.monomialRow p e)))
        ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.relGrpOver ℓ (BinaryForms.monomialRow p e) (E.sections e)).toReal

def PrimesIsCoprimeCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (j + 1)) - A.dg.deg (E.sections j) + FiniteMassSubmoduleSystem.rank (E.sections j) * ht p - 2 * lamBinEntropy (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ) *
          FiniteMassSubmoduleSystem.rank ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.grpOverPrimes ℓ
            ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))
          ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        addLeCard A (E.sections (j + 1)) (BinaryForms.monomialRow p (j + 1)) ≤
      A.asIdealEqP ((E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).step ((E.sumR : ℝ) - j))

def PrimesIsCoprimeCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.subalgebraMvPolynomial ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.sections (2 * E.sumR)) + ht p * (radius (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.sumR ^ 2) +
        (E.sumR + (E.ringHomBound ((p.1 : A.F), (p.2 : A.F))).firstMoment) *
          ∑ v, (E.R v - (E.z v).firstMoment) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (toAffinePoint_18 E v p) * Real.log ℓ -
        200 * E.sumR ^ 2 * Real.log (2 * E.sumR) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.natDegreeNeEval_2 ℓ).b (E.ringHomBound ((p.1 : A.F), (p.2 : A.F)))
          ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ (toAffinePoint_18 E v p) : ℝ≥0) • E.z v)) -
        A.D (E.ringHomBound ((p.1 : A.F), (p.2 : A.F)))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
