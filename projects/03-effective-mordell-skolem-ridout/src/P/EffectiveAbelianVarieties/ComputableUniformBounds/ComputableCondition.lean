import P.EffectiveAbelianVarieties.ComputableUniformBounds.ComputableCondition2

namespace ExplicitAbelianVarieties

open NumberField Height Matrix Module GaloisIsCommMonObjOfIsProperOfTheory

variable {g : ℕ}

noncomputable def expInProof_5 (Ω : Matrix (Fin g) (Fin g) ℂ) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + (c.1 i : ℂ) / 8) ⬝ᵥ
    (Ω *ᵥ (fun i => n i + (c.1 i : ℂ) / 8) + fun i => (c.2 i : ℂ) / 4)))

def NumberFieldExpCondition_3 (H : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ (L : snocLast) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), expInProof_5 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ H ∧ mulHeight y ≤ H

def FoldrExpCondition (R : List (List ℤ)) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := ∀ c c', ∃ l ∈ R, (∃ a ∈ l, a ≠ 0) ∧
  l.foldr (fun (a : ℤ) s => a + expInProof_5 Ω c / expInProof_5 Ω c' * s) 0 = 0

def ComputableNumberFieldCondition_12 (P : ℕ → ℕ → Prop) : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ Pt A σ),
    P (dim A) (finrank ℚ K) → finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) → OpensSurjSurjectiveData (U := U) t u →
    ∃ (Ω : Matrix (Fin (8 * dim A)) (Fin (8 * dim A)) ℂ) (N : Matrix _ (Fin (dim A)) ℂ) (Q : Matrix _ _ ℂ),
      ThetaCharacteristics.K.subringMvPolynomial Ω ∧ (∀ z, u (Q *ᵥ N *ᵥ z) = u z) ∧
      (∀ m : _ ⊕ Fin (8 * dim A) → ℤ, u (Q *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ z, u z = 0 ↔ ∃ m : _ ⊕ Fin (8 * dim A) → ℤ, N *ᵥ z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      NumberFieldExpCondition_3 (H n) Ω ∧ FoldrExpCondition (R n) Ω

def ComputableNumberFieldCondition_9 : Prop := ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ (n : ℕ) (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ Pt A σ)
    (Ω N : Matrix (Fin (dim A)) (Fin (dim A)) ℂ), finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → dim A ≤ n →
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w), n < E.p → MvPolynomialSubtypeCondition A w) → OpensSurjSurjectiveData (U := U) t u → ThetaCharacteristics.K.subringMvPolynomial Ω → N.det ≠ 0 →
    (∀ z, u (N *ᵥ z) = 0 → ∃ m : _ ⊕ Fin (dim A) → ℤ, z = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim A) → ℤ, n.factorial • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    NumberFieldExpCondition_3 (H n) Ω ∧ FoldrExpCondition (R n) Ω

def ComputableCondition_96 : Prop :=
  (DimCondition_3 → ∀ g d, ComputableNumberFieldCondition_12 fun g' d' => g' = g ∧ d' ≤ d) ∧ (ComputableCondition_33 → ComputableNumberFieldCondition_12 fun _ _ => True) ∧
    ∀ M C, ComputableCondition_13 → Computable M → Computable₂ C → ComputableCondition_2 M C → ComputableNumberFieldCondition_9

end ExplicitAbelianVarieties
