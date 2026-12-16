import P.EffectiveHeightBounds.SuccessiveMinima.ArithmeticFixedDegreeCondition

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
