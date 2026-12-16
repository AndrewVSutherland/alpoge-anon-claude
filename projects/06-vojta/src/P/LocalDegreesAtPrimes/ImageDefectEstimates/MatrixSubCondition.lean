import P.LocalDegreesAtPrimes.ImageDefectEstimates.SubDegCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
open ArithmeticProofFramework NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def addLeCard (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (intMatrixCast A.F t)) +
    A.B.rankLeMinpoly t S

def PrimesMatrixCondition_3 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.grpOver ℓ (⊤ : A.M.Sub ι) = (A.natDegreeNeEval_2 ℓ).T.o.pow ι ∧ A.B.grpOver ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.grpOver ℓ (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F t) (⊥ : A.M.Sub κ)) = A.B.grpOver ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥ ∧
    (A.B.grpOver ℓ S).map t ≤ A.B.grpOver ℓ (S.map (intMatrixCast A.F t))

def PrimesMatrixCondition_11 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.relGrpOver ℓ (s * t) S + A.B.relGrpOver ℓ t (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.relGrpOver ℓ s (S.map (intMatrixCast A.F t)) + A.B.relGrpOver ℓ t S

def PrimesMatrixCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.relGrpOver ℓ (q • t) S =
      A.B.relGrpOver ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (S.map (intMatrixCast A.F t)))

def PrimesMatrixCondition_8 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.relGrpOver ℓ t S = 0

def PrimesMatrixCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → A.B.relGrpOver ℓ t S = A.B.relGrpOver ℓ t' S

def DegSubCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def MatrixSubCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toGaussianGeometry.IsStepGenerated S →
    addLeCard A S (s * t) + addLeCard A (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      addLeCard A S t + addLeCard A (S.map (intMatrixCast A.F t)) s

def MatrixSubCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toGaussianGeometry.IsStepGenerated S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    addLeCard A S g ≤ FiniteMassSubmoduleSystem.rank S * Real.log q + logRowSupportCost g

def SubMatrixCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toGaussianGeometry.IsStepGenerated X →
    addLeCard A X (projLeftMatrix ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def SubMatrixCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toGaussianGeometry.IsStepGenerated K → q ≠ 0 →
    addLeCard A K (q • inclRightMatrix κ ι) = FiniteMassSubmoduleSystem.rank K * Real.log |(q : ℝ)|

def MatrixSubCondition_6 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ SubmoduleSystem.Sub.comap (intMatrixCast A.F t - intMatrixCast A.F t') (⊥ : A.M.Sub κ) → addLeCard A S t = addLeCard A S t'

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory.ElimConditionValuationCondition
