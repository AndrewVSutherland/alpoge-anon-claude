import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldFinrank
import P.AbcRelativeForms.EtaleCharts.Regular

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.One (lead)
open Arithmetic.AllDegreesForm (cfInProof_2 NumberFieldAbcStatementCondition)
open AbcStatement (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s : ℕ}

def addSubgroupInProof_7 (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F) :
    Set (Fin s → F) :=
  {a | ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1}

def infinitePlaceInProof_2 (V : Matrix ι (Fin s) F) (a : Fin s → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (l : ι), w ((V *ᵥ a) l)

def InjectiveMulVecCondition (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (S : Finset (FinitePlace F)) : Prop :=
  Function.Injective V.mulVec ∧ ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1)

def DetAddSubgroupCondition (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
    (C : Matrix (Fin s) (Fin s) F) : Prop :=
  C.det ≠ 0 ∧ ∀ k, (fun i => C i k) ∈ addSubgroupInProof_7 V Φ ∧ ∀ a ∈ addSubgroupInProof_7 V Φ,
    a ∉ Submodule.span F ((fun k' i => C i k') '' {k' | k' < k}) →
      infinitePlaceInProof_2 V (fun i => C i k) ≤ infinitePlaceInProof_2 V a
end Defs

def NumberFieldMatrixCondition_7 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition V Φ S →
  ∃ N : ℕ, 0 < N ∧ ∀ a ∈ addSubgroupInProof_7 V Φ, ∀ k, IsIntegral ℤ ((N : F) * a k)

def NumberFieldMatrixCondition_56 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition V Φ S →
  ∀ R : ℝ, {a | a ∈ addSubgroupInProof_7 V Φ ∧ infinitePlaceInProof_2 V a ≤ R}.Finite

def NumberFieldMatrixCondition_53 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition V Φ S → ∃ C, DetAddSubgroupCondition V Φ C

def NumberFieldMatrixCondition_13 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (a : Fin s → F),
  (∀ (w : InfinitePlace F) l, w ((V *ᵥ a) l) ≤ infinitePlaceInProof_2 V a) ∧
    (Function.Injective V.mulVec → a ≠ 0 → 0 < infinitePlaceInProof_2 V a)

def NumberFieldMatrixCondition_21 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (C : Matrix (Fin s) (Fin s) F), DetAddSubgroupCondition V Φ C →
  Monotone fun k => infinitePlaceInProof_2 V (fun i => C i k)

def NumberFieldMatrixCondition_39 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition V Φ S → ∀ C, DetAddSubgroupCondition V Φ C → ∀ k,
  infinitePlaceInProof_2 V (fun i => C i k) ≤ Real.exp (∑ l, ∑ a, ht (V l a) + 2 * cfInProof_2 F)

def NumberFieldMatrixCondition_14 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition V Φ S → ∀ C, DetAddSubgroupCondition V Φ C →
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ, w (lead (Φ w * (V * C)) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead (V * C) τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, Real.log (infinitePlaceInProof_2 V (fun i => C i k)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfInProof_2 F)

def ArithmeticFixedDegreeCondition_5 : Prop := NumberFieldMatrixCondition_7 → NumberFieldMatrixCondition_56
def ArithmeticFixedDegreeCondition_11 : Prop := NumberFieldMatrixCondition_56 → NumberFieldMatrixCondition_53
def ArithmeticFixedDegreeCondition_15 : Prop := NumberFieldAbcStatementCondition → NumberFieldMatrixCondition_39

end Arithmetic.FixedDegree
