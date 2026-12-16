module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition

public section

namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

namespace SubalgebraIsIntegrallyClosed

private theorem ncardLeOne {α : Type*} {s : Set α} (c : α) (h : ∀ x ∈ s, x = c) :
    (s.ncard : ℝ) ≤ 1 := by
  have hle := Set.ncard_le_ncard (show s ⊆ {c} from fun x hx => h x hx) (Set.finite_singleton c)
  rw [Set.ncard_singleton] at hle
  exact_mod_cast hle

private theorem powBoundInProof_1229 (hS : MatrixCastAddCondition) (d n : ℕ)
    (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (a : (Fin d → ℤ) → ℂ)
    (forward backward : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) × (Fin d → ℤ))
    (hMap_320 : ∀ p q r s, R p q r s → (r, s) = forward p q)
    (hMap_319 : ∀ p q r s, R p q r s → (p, q) = backward r s) :
    arithmeticInProof_49 d n R a ≤ arithmeticInProof_42 d n a ^ 2 := by
  have hbound := hS d n R 1 a
    (fun p _ q _ => ncardLeOne (forward p q) fun submoduleInProof_2 h => hMap_320 p q submoduleInProof_2.1 submoduleInProof_2.2 h.2.2)
    (fun r _ s _ => ncardLeOne (backward r s) fun natDegreeEqEval h => hMap_319 natDegreeEqEval.1 natDegreeEqEval.2 r s h.2.2)
  simpa using hbound

end SubalgebraIsIntegrallyClosed

open SubalgebraIsIntegrallyClosed in
theorem powBoundHswap (hS : MatrixCastAddCondition) (hQ : ArithmeticCondition_70) : SubalgebraIsIntegrallyClosed := by
  intro d n a
  have hValuationIff : arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄) a ≤ arithmeticInProof_42 d n a ^ 2 :=
    powBoundInProof_1229 hS d n _ a (fun p q => (p, q)) (fun r s => (r, s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hswap : arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃) a ≤ arithmeticInProof_42 d n a ^ 2 :=
    powBoundInProof_1229 hS d n _ a (fun p q => (q, p)) (fun r s => (s, r))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hneg : arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) a ≤ arithmeticInProof_42 d n a ^ 2 :=
    powBoundInProof_1229 hS d n _ a (fun p q => (-p, -q)) (fun r s => (-r, -s))
      (fun p q r s h => by simp [h.1, h.2]) (fun p q r s h => by simp [h.1, h.2])
  have hArithmeticIdentity_30 : arithmeticInProof_49 d n (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a ≤ arithmeticInProof_42 d n a ^ 2 :=
    (hQ d n (fun x₁ x₂ x₃ x₄ => x₃ = -x₁ ∧ x₄ = -x₂) (fun _ _ _ _ => False) a).2.2.trans_le hneg
  have hcover := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄))
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₃ ∧ x₂ = x₄) ∨ (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).1
    (by
      rintro x₁ x₂ x₃ x₄ ⟨hsum, h | h | h⟩
      · exact Or.inr (Or.inr ⟨by linear_combination h, by linear_combination h - hsum⟩)
      · exact Or.inl ⟨h, by linear_combination hsum - h⟩
      · exact Or.inr (Or.inl ⟨h, by linear_combination hsum - h⟩))
  have hOneBound_24 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₃ ∧ x₂ = x₄)
    (fun x₁ x₂ x₃ x₄ => (x₁ = x₄ ∧ x₂ = x₃) ∨ (x₂ = -x₁ ∧ x₄ = -x₃)) a).2.1
  have hOneBound_31 := (hQ d n (fun x₁ x₂ x₃ x₄ => x₁ = x₄ ∧ x₂ = x₃)
    (fun x₁ x₂ x₃ x₄ => x₂ = -x₁ ∧ x₄ = -x₃) a).2.1
  linarith

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
