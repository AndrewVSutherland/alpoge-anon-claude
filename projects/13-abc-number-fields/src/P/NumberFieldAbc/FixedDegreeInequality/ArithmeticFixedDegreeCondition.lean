import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldFinrank
import P.NumberFieldAbc.RelativeForm.Regular
import P.NumberFieldAbc.FixedDegreeInequality.MvPolynomialIdeal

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

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.AllDegreesForm (cfInProof_2)
open Arithmetic.Roth.Subspace (mvPolynomialIdeal)
open Fintype (card)
open scoped Classical

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {s n : ℕ}

def matrixInProof_306 (V : Matrix ι (Fin s) F) (C : Matrix (Fin s) (Fin s) F) (j : Fin (s + 1)) :
    Matrix ι (Fin j) F :=
  (V * C).submatrix id (Fin.castLE j.is_le)

def SingleSubmoduleCondition_3 (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F) : Prop :=
  ∀ k : Fin n, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ ∧ ∀ a ∈ addSubgroupInProof_7 M Φ,
    a ∉ Submodule.span F ((fun k' => (Pi.single k' 1 : Fin n → F)) '' {k' | k' < k}) →
      infinitePlaceInProof_2 M (Pi.single k 1) ≤ infinitePlaceInProof_2 M a

def infinitePlaceInProof_3 (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (z : Fin n → F) : ℝ :=
  ⨆ (w : InfinitePlace F) (r : Fin n), w ((G w *ᵥ z) r)

def mixedEmbeddingIndex : mixedEmbedding.index F → InfinitePlace F
  | Sum.inl w => w.1
  | Sum.inr w => w.1.1

variable (F n) in
def addSubgroupInProof_13 : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, IsIntegral ℤ (a k)}
  add_mem' ha hb k := (ha k).add (hb k)
  zero_mem' _ := isIntegral_zero
  neg_mem' ha k := (ha k).neg

def defsInProof (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
    (T : Finset (FinitePlace F)) : Set (Fin n → F) :=
  {a | (∀ w ∈ T, ∀ l, w (((Φ w * M) *ᵥ a) l) ≤ 1) ∧ ∀ w ∉ T, ∀ k, w (a k) ≤ 1}
end Defs

def NumberFieldMatrixCondition_16 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)),
  (∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = addSubgroupInProof_7 M Φ) ∧
    ∃ G : AddSubgroup (Fin n → F), (G : Set (Fin n → F)) = defsInProof M Φ T

def NumberFieldMatrixCondition_25 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (s : ℕ) (V : Matrix ι (Fin s) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition V Φ S → ∀ C, DetAddSubgroupCondition V Φ C →
  ∀ j : Fin (s + 1), InjectiveMulVecCondition (matrixInProof_306 V C j) Φ S ∧ SingleSubmoduleCondition_3 (matrixInProof_306 V C j) Φ ∧
    ∀ k : Fin j, infinitePlaceInProof_2 (matrixInProof_306 V C j) (Pi.single k 1) =
      infinitePlaceInProof_2 V (fun i => C i (Fin.castLE j.is_le k))

def NumberFieldMatrixCondition_43 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition M Φ S → SingleSubmoduleCondition_3 M Φ →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ) (o' : InfinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) (τ : Fin n → ι), w (M.submatrix τ id).det ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k, Real.log (infinitePlaceInProof_2 M (Pi.single k 1)) ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * cfInProof_2 F)

def MatrixInjectiveCondition : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι] (n : ℕ)
  (M : Matrix ι (Fin n) L), Function.Injective M.mulVec →
  ∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0

def AbsoluteValueMatrixCondition_5 : Prop := ∀ (L ι : Type) [Field L] [Fintype ι] [DecidableEq ι]
  (w : AbsoluteValue L ℝ) (n : ℕ) (M : Matrix ι (Fin n) L),
  (∃ τ : Fin n → ι, (M.submatrix τ id).det ≠ 0) → ∃ τ : Fin n → ι,
    (M.submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w (M.submatrix τ' id).det ≤ w (M.submatrix τ id).det) ∧
    ∀ l, ∃ c : Fin n → L, (∀ r, w (c r) ≤ 1) ∧ ∀ k, M l k = ∑ r, c r * M (τ r) k

def NumberFieldInfinitePlaceCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixedEmbeddingIndex p = w → |(Ψ *ᵥ mvPolynomialIdeal F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def NumberFieldInfinitePlaceCondition_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (Λ : Set (Fin n → F))
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F) (x : Fin n → Fin n → F) (lam : Fin n → ℝ)
  (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L],
  0 < n → (∀ w, (G w).det ≠ 0) → LinearIndependent F x → Monotone lam → (∀ k, 0 ≤ lam k) →
  (∀ k, ∀ z ∈ Λ, z ∉ Submodule.span F (x '' {i | i < k}) → lam k ≤ infinitePlaceInProof_3 G z) →
  (∀ y ∈ L, ∃ z ∈ Λ, y = mvPolynomialIdeal F n z) →
  (∏ k, lam k / (2 * n * 2 ^ n)) ^ finrank ℚ F ≤
    (∏ w : InfinitePlace F, w (G w).det ^ w.mult) * ZLattice.covolume L

def NumberFieldMatrixCondition_51 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S : Finset (FinitePlace F)), InjectiveMulVecCondition M Φ S → (∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) →
  ∀ (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ),
    (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
    ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ addSubgroupInProof_7 M Φ, y = mvPolynomialIdeal F n z) ∧
      ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n * Real.exp (∑ w ∈ T, o w)

def NumberFieldAddSubgroupCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (Λ : AddSubgroup (Fin n → F)) (N : ℕ), 0 < N → addSubgroupInProof_13 F n ≤ Λ →
  (∀ a ∈ Λ, ∀ k, IsIntegral ℤ ((N : F) * a k)) →
  ∃ (L : Submodule ℤ (mixedEmbedding.index F × Fin n → ℝ)) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), (∀ y ∈ L, ∃ z ∈ Λ, y = mvPolynomialIdeal F n z) ∧
    ZLattice.covolume (E := mixedEmbedding.index F × Fin n → ℝ) L *
      ((addSubgroupInProof_13 F n).addSubgroupOf Λ).index ≤
      Real.sqrt |(NumberField.discr F : ℝ)| ^ n

def NumberFieldMatrixCondition_17 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (G : AddSubgroup (Fin n → F)) (w : FinitePlace F) (o : ℝ),
  (G : Set (Fin n → F)) = defsInProof M Φ {w} → Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) →
  (∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o)) →
  Real.exp (-o) ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G).index

def NumberFieldMatrixCondition_20 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (T : Finset (FinitePlace F)) (w : FinitePlace F) (G₁ G₂ G₃ : AddSubgroup (Fin n → F)),
  w ∉ T → (∀ v ∈ insert w T, ∀ i l, v ((Φ v * M) i l) ≤ 1) →
  (G₁ : Set (Fin n → F)) = defsInProof M Φ T → (G₂ : Set (Fin n → F)) = defsInProof M Φ {w} →
  (G₃ : Set (Fin n → F)) = defsInProof M Φ (insert w T) →
  ((addSubgroupInProof_13 F n).addSubgroupOf G₃).index ≠ 0 →
  ((addSubgroupInProof_13 F n).addSubgroupOf G₁).index * ((addSubgroupInProof_13 F n).addSubgroupOf G₂).index ≤
    ((addSubgroupInProof_13 F n).addSubgroupOf G₃).index

def NumberFieldMatrixCondition_18 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (S T : Finset (FinitePlace F)) (G G' : AddSubgroup (Fin n → F)),
  InjectiveMulVecCondition M Φ S → (∀ k, Pi.single k 1 ∈ addSubgroupInProof_7 M Φ) →
  (G : Set (Fin n → F)) = addSubgroupInProof_7 M Φ → (G' : Set (Fin n → F)) = defsInProof M Φ T →
  addSubgroupInProof_13 F n ≤ G' ∧ G' ≤ G ∧ ((addSubgroupInProof_13 F n).addSubgroupOf G).index ≠ 0

def NumberFieldLogCondition_18 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ), 0 < n → n ≤ m →
  n / 2 * Real.log |(NumberField.discr F : ℝ)| + finrank ℚ F * n * Real.log (2 * n * n * 2 ^ n) ≤
    finrank ℚ F * (2 * (m + 1) ^ 2 * cfInProof_2 F)

def ArithmeticFixedDegreeCondition_45 : Prop := NumberFieldMatrixCondition_25 → NumberFieldMatrixCondition_43 → NumberFieldMatrixCondition_14
def ArithmeticFixedDegreeCondition_48 : Prop := NumberFieldMatrixCondition_13 → MatrixInjectiveCondition → AbsoluteValueMatrixCondition_5 → NumberFieldInfinitePlaceCondition_30 →
  NumberFieldMatrixCondition_51 → NumberFieldLogCondition_18 → NumberFieldMatrixCondition_43
def ArithmeticFixedDegreeCondition_23 : Prop := NumberFieldInfinitePlaceCondition_19 → NumberFieldInfinitePlaceCondition_30
def ArithmeticFixedDegreeCondition_35 : Prop := NumberFieldMatrixCondition_7 → NumberFieldMatrixCondition_16 →
  NumberFieldMatrixCondition_18 → NumberFieldMatrixCondition_17 → NumberFieldMatrixCondition_20 → NumberFieldAddSubgroupCondition →
  NumberFieldMatrixCondition_51

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Module Matrix
open Arithmetic.Roth.Subspace (mvPolynomialIdeal)
open scoped Classical

section Defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (n) in
def addSubgroupInProof_17 (w : FinitePlace F) : AddSubgroup (Fin n → F) where
  carrier := {a | ∀ k, w (a k) ≤ 1}
  add_mem' ha hb k := (FinitePlace.add_le w _ _).trans (max_le (ha k) (hb k))
  zero_mem' k := by simp
  neg_mem' ha k := by simpa using ha k

def addSubgroupInProof_19 (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : AddSubgroup (Fin n → F) :=
  (addSubgroupInProof_17 n w).comap (Matrix.mulVecLin B).toAddMonoidHom

def equivFinInfinitePlace (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) : ℕ :=
  ((addSubgroupInProof_17 n w).addSubgroupOf (addSubgroupInProof_19 w B)).index

def DetCondition_4 (w : FinitePlace F) (U : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i k, w (U i k) ≤ 1) ∧ w U.det = 1

def matrixInProof_251 (d : F) (B : Matrix (Fin n) (Fin n) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (Fin.cons (Fin.cons d 0 : Fin (n + 1) → F)
    (fun i => (Fin.cons 0 (B i) : Fin (n + 1) → F)))
end Defs

def NumberFieldFinitePlaceCondition_16 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (x : F), ∃ a : F, w (x - a) ≤ 1 ∧ ∀ v : FinitePlace F, v ≠ w → v a ≤ 1

def NumberFieldFinitePlaceCondition_20 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F)
  (d : F), d ≠ 0 → w d ≤ 1 → (equivFinInfinitePlace w !![d] : ℝ) = (w d)⁻¹

def NumberFieldFinitePlaceCondition_17 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (U B : Matrix (Fin n) (Fin n) F), DetCondition_4 w U →
  equivFinInfinitePlace w (U * B) = equivFinInfinitePlace w B ∧ equivFinInfinitePlace w (B * U) = equivFinInfinitePlace w B

def NumberFieldFinitePlaceCondition_15 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (d : F) (B : Matrix (Fin n) (Fin n) F),
  equivFinInfinitePlace w (matrixInProof_251 d B) = equivFinInfinitePlace w !![d] * equivFinInfinitePlace w B

def CharZeroMvPolynomialCondition_14 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : FinitePlace F)
  (B : Matrix (Fin (n + 1)) (Fin (n + 1)) F), (∀ i k, w (B i k) ≤ 1) →
  ∃ (U V : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (d : F) (B' : Matrix (Fin n) (Fin n) F),
    DetCondition_4 w U ∧ DetCondition_4 w V ∧ U * B * V = matrixInProof_251 d B' ∧
      ∀ i k, w (B' i k) ≤ 1

def NumberFieldFinitePlaceCondition_51 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F), B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (equivFinInfinitePlace w B : ℝ) = (w B.det)⁻¹

def NumberFieldMatrixCondition_49 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (B : Matrix (Fin n) (Fin n) F) (w : FinitePlace F) (G : AddSubgroup (Fin n → F)),
  (G : Set (Fin n → F)) = {a | (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1} →
  B.det ≠ 0 → (∀ i k, w (B i k) ≤ 1) →
  (w B.det)⁻¹ ≤ ((addSubgroupInProof_13 F n).addSubgroupOf G).index

def NumberFieldMatrixCondition_48 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (n : ℕ) (M : Matrix ι (Fin n) F) (Φ : FinitePlace F → Matrix ι ι F)
  (w : FinitePlace F), Function.Injective M.mulVec → (Φ w).det ≠ 0 →
  (∀ i l, w ((Φ w * M) i l) ≤ 1) → ∃ τ : Fin n → ι,
    ((Φ w * M).submatrix τ id).det ≠ 0 ∧
    (∀ τ' : Fin n → ι, w ((Φ w * M).submatrix τ' id).det ≤ w ((Φ w * M).submatrix τ id).det) ∧
    defsInProof M Φ {w} =
      {a | (∀ r, w (((Φ w * M).submatrix τ id *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1}

def NumberFieldInfinitePlaceCondition_27 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ)
  (G : InfinitePlace F → Matrix (Fin n) (Fin n) F),
  ∃ Ψ : Matrix (mixedEmbedding.index F × Fin n) (mixedEmbedding.index F × Fin n) ℝ,
    |Ψ.det| ≤ ∏ w : InfinitePlace F, w (G w).det ^ w.mult ∧
    ((∀ w, (G w).det ≠ 0) → Ψ.det ≠ 0) ∧
    ∀ (z : Fin n → F) (w : InfinitePlace F) (r : Fin n) (ρ : ℝ),
      (∀ p : mixedEmbedding.index F, mixedEmbeddingIndex p = w → |(Ψ *ᵥ mvPolynomialIdeal F n z) (p, r)| < ρ) →
        w ((G w *ᵥ z) r) < 2 * ρ

def ArithmeticFixedDegreeCondition_49 : Prop := NumberFieldInfinitePlaceCondition_27 → NumberFieldInfinitePlaceCondition_30
def ArithmeticFixedDegreeCondition_25 : Prop := NumberFieldFinitePlaceCondition_20 → NumberFieldFinitePlaceCondition_17 → NumberFieldFinitePlaceCondition_15 →
  CharZeroMvPolynomialCondition_14 → NumberFieldFinitePlaceCondition_51
def ArithmeticFixedDegreeCondition_24 : Prop := NumberFieldFinitePlaceCondition_16 → NumberFieldFinitePlaceCondition_51 → NumberFieldMatrixCondition_49
def ArithmeticFixedDegreeCondition_20 : Prop := MatrixInjectiveCondition → AbsoluteValueMatrixCondition_5 → NumberFieldMatrixCondition_48
def ArithmeticFixedDegreeCondition_19 : Prop := NumberFieldMatrixCondition_48 → NumberFieldMatrixCondition_49 → NumberFieldMatrixCondition_17

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

theorem arithmeticFixedDegree_13 (hA : NumberFieldFinitePlaceCondition_16) (hP : NumberFieldFinitePlaceCondition_20)
    (hU : NumberFieldFinitePlaceCondition_17) (hB : NumberFieldFinitePlaceCondition_15) (hE : CharZeroMvPolynomialCondition_14)
    (locInProof_62 : ArithmeticFixedDegreeCondition_25) (hSqImpl : ArithmeticFixedDegreeCondition_24) (hIM : MatrixInjectiveCondition)
    (subfieldInvFun : AbsoluteValueMatrixCondition_5) (hBoundaryEqCanonicalHeights : ArithmeticFixedDegreeCondition_20) (hBallMembership : ArithmeticFixedDegreeCondition_19) :
    NumberFieldMatrixCondition_17 :=
  hBallMembership (hBoundaryEqCanonicalHeights hIM subfieldInvFun) (hSqImpl hA (locInProof_62 hP hU hB hE))

theorem arithmeticFixedDegree_20 (hF : NumberFieldInfinitePlaceCondition_27) (hB : ArithmeticFixedDegreeCondition_49) :
    ArithmeticFixedDegreeCondition_23 :=
  fun _ => hB hF

end Arithmetic.FixedDegree
