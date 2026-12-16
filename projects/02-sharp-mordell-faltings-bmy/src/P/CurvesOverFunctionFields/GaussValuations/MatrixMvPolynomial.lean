import P.CurvesOverFunctionFields.GaussValuations.FoundationsLemmas

noncomputable section

namespace Arithmetic.Parshin.Val

namespace DetIsEmptyValZeroTheory

theorem leCiSupFiniteRangeLe_6 {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) (i : ι) (j : κ i) : f i j ≤ ⨆ (i : ι) (j : κ i), f i j :=
  (le_ciSup (Set.finite_range (f i)).bddAbove j).trans
    (le_ciSup (Set.finite_range fun i => ⨆ j, f i j).bddAbove i)

theorem iffISupLe {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)]
    (f : ∀ i, κ i → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (⨆ (i : ι) (j : κ i), f i j) ≤ a ↔ ∀ i j, f i j ≤ a := by
  constructor
  · intro h i j
    exact (leCiSupFiniteRangeLe_6 f i j).trans h
  · intro h
    exact Real.iSup_le (fun i => Real.iSup_le (h i) ha) ha

end DetIsEmptyValZeroTheory

open DetIsEmptyValZeroTheory in
theorem matrixMvPolynomial_21 : ArithmeticValCondition_6 := by
  intro k _ v s r b u n hvImpl h1
  set S := ⨆ (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)),
    v (Matrix.of fun i j => mvPolynomialInProof_3 b (u (σ.1 i)) (σ.2 j)).det with hSdef
  have valuationWithZero_4 : valuationEqOne_2 v b u n = Real.log S := rfl
  have hS1 : 1 ≤ S := by
    have h0 : ∀ σ : (Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s),
        v (Matrix.of fun i j => mvPolynomialInProof_3 b (u (σ.1 i)) (σ.2 j)).det = 1 := by
      intro σ
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      rw [Matrix.det_isEmpty, h1]
    have hNeInProof : Nonempty ((Fin ((0 : Fin (n + 1)) : ℕ) → Fin r) × (Fin ((0 : Fin (n + 1)) : ℕ) → Fin s × Fin s)) := by
      have : IsEmpty (Fin ((0 : Fin (n + 1)) : ℕ)) := by simp only [Fin.val_zero]; infer_instance
      infer_instance
    obtain ⟨hValueNonneg_29⟩ := hNeInProof
    rw [← h0 hValueNonneg_29]
    exact leCiSupFiniteRangeLe_6 (fun (q : Fin (n + 1)) (σ : (Fin q → Fin r) × (Fin q → Fin s × Fin s)) =>
      v (Matrix.of fun i j => mvPolynomialInProof_3 b (u (σ.1 i)) (σ.2 j)).det) 0 hValueNonneg_29
  have hS0 : 0 < S := lt_of_lt_of_le one_pos hS1
  refine ⟨valuationWithZero_4 ▸ Real.log_nonneg hS1, fun y => ?_⟩
  rw [valuationWithZero_4, Real.log_le_iff_le_exp hS0, hSdef, iffISupLe _ (Real.exp_pos y).le]
  constructor
  · intro h q hq σ τ
    exact h ⟨q, Nat.lt_succ_of_le hq⟩ (σ, τ)
  · intro h q σ
    exact h q.1 (Nat.lt_succ_iff.mp q.2) σ.1 σ.2

end Arithmetic.Parshin.Val
