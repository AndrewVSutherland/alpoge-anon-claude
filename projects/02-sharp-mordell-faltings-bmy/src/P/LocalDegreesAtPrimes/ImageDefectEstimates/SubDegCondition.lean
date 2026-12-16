import P.CellFunctionalCalculus.CellBoxCounting.SubBigOperators
import P.LocalDegreesAtPrimes.ImageDefectEstimates.RangeMatrixCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

def MatrixSubCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toGaussianGeometry.IsStepGenerated S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intMatrixCast A.F t)) +
      A.B.rankLeMinpoly t S ≤ FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast A.F t)) * Real.log q + 2 * lamBinEntropy (Fintype.card ι + Fintype.card κ)

def MatrixSubCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toGaussianGeometry.IsStepGenerated Λ →
    A.dg.deg (RedDisjointEmptyLeftTheory.evalDistinctEqComapSubmodule (intMatrixCast A.F t) Λ) ≤
      A.dg.deg (Λ.comap (intMatrixCast A.F t)) + lamBinEntropy (Fintype.card ι + Fintype.card κ)

def MatrixSubCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toGaussianGeometry.IsStepGenerated Λ → 1 ≤ N → maxEntryNatAbs t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).directSum Λ).map (intMatrixCast A.F (RedDisjointEmptyLeftTheory.evalDistinctElim t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.relGrpOver ℓ (RedDisjointEmptyLeftTheory.evalDistinctElim t) ((⊤ : A.M.Sub ι).directSum Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * lamBinEntropy (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.comap (intMatrixCast A.F t))

def DegLamCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k), A.dg.deg (RedDisjointEmptyLeftTheory.lam E.z E.R) = ∑ v, -A.D (E.z v)

def PrimesLogCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.sumR → e ≤ 2 * E.sumR + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.relGrpOver P (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))).toReal -
      90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)

def SubDegCondition_2 : Prop := ∀ (A : SubmoduleMaskElimMaskData) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def DegLogCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (s : A.idealMvPowerSeries), E.subalgebraMvPolynomial ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (subInProof_80 E s (e + 1)) ≤ A.dg.deg (subInProof_80 E s e) +
      A.asIdealEqP ((E.sections (e + 1)).map (monomialRow ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def SubDegCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (s : A.idealMvPowerSeries) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toGaussianGeometry.IsStepGenerated S →
    A.dg.deg S - e * (e * (Real.log 2 + varLocalHeight s) + logFinrank_2 A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (mvPolynomialFractionRing (symPowMatrix (matrixInProof_261 s) e)))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
