import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl.EncodablePureTheory
open Arithmetic.EffectiveFormImpl MvPolynomial SearchHeights Encodable
open scoped Classical

variable {V : Type} {G : ℕ → ℕ}

theorem arithmeticEffectiveForm_9 {b b' : ℕ} {R : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (le : b ≤ b') : SearchProcedureEncodeCondition b' R := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE.trans le, h⟩

theorem arithmeticEffectiveForm_46 {b : ℕ} {R S : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (e : ∀ y, S y ↔ R y) : SearchProcedureEncodeCondition b S := by
  obtain ⟨E, v, hE, h⟩ := h
  exact ⟨E, v, hE, fun y => (e y).trans (h y)⟩

theorem addGt_43 (L : PureMvPolynomialPrimrecEncodeData G) {b : ℕ} {R S : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (h' : SearchProcedureEncodeCondition b S) :
    SearchProcedureEncodeCondition (G (b + 2)) fun y => R y ∧ S y := by
  refine arithmeticEffectiveForm_46 (L.all V Bool (fun j => cond j R S) (b + 2) ?_ fun j => ?_) fun y =>
    (⟨fun h j => ?_, fun h => ⟨h true, h false⟩⟩ : (R y ∧ S y) ↔ ∀ j, cond j R S y)
  · rw [Nat.card_eq_fintype_card, Fintype.card_bool]; omega
  · cases j
    · exact arithmeticEffectiveForm_9 h' (Nat.le_add_right _ _)
    · exact arithmeticEffectiveForm_9 h (Nat.le_add_right _ _)
  · cases j
    · exact h.2
    · exact h.1

theorem primrecMvPolynomial (L : PureMvPolynomialPrimrecEncodeData G) (u w : V) :
    SearchProcedureEncodeCondition (G (primrecInProof_2 (X true - X false : MvPolynomial Bool ℤ))) fun y : V → ℂ => y u = y w :=
  arithmeticEffectiveForm_46 ((L.zero Bool (X true - X false) _ le_rfl).supportEqAlgebraMap fun j => if j then u else w) fun y => by
    simp [sub_eq_zero]

def aevalEqRange {W : Type} (n : ℕ) (v : ℕ → Option (V ⊕ W)) (i : ℕ) : Option (V ⊕ Fin n) :=
  if hi : i < n then (v i).map (Sum.map id fun _ => ⟨i, hi⟩) else none

def ElimInlCondition_4 {W : Type} {n : ℕ} (v : ℕ → Option (V ⊕ W)) (T : W → (V ⊕ Unit → ℂ) → Prop) (i : Fin n)
    (y : V ⊕ Fin n → ℂ) : Prop :=
  (v i).elim True (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))

theorem elimIdentity_69 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {y : V → ℂ} {A : W → ℂ} {u : Fin n → ℂ} {i : ℕ}
    (hi : i < n) (h : ∀ j, v i = some (.inr j) → u ⟨i, hi⟩ = A j) :
    (aevalEqRange n v i).elim 0 (Sum.elim y u) = (v i).elim 0 (Sum.elim y A) := by
  unfold aevalEqRange
  rw [dif_pos hi]
  cases hvImpl : v i with
  | none => rfl
  | some s =>
    cases s with
    | inl k => rfl
    | inr j => exact h j hvImpl

theorem elimInl_15 (L : PureMvPolynomialPrimrecEncodeData G) {W : Type} {n b : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop}
    (hT : ∀ j, SearchProcedureEncodeCondition b (T j)) (hb : G 0 ≤ b) (i : Fin n) : SearchProcedureEncodeCondition b (ElimInlCondition_4 v T i) := by
  show SearchProcedureEncodeCondition b fun y => (v i).elim True
    (Sum.elim (fun _ => True) fun j => T j (y ∘ Sum.elim Sum.inl fun _ => Sum.inr i))
  cases v i with
  | none => exact arithmeticEffectiveForm_9 (L.pure _ True 0) hb
  | some s =>
    cases s with
    | inl k => exact arithmeticEffectiveForm_9 (L.pure _ True 0) hb
    | inr j => exact (hT j).supportEqAlgebraMap (Sum.elim Sum.inl fun _ => Sum.inr i)

theorem elimIff_9 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} {j : W} (hvImpl : v i = some (.inr j)) :
    ElimInlCondition_4 v T i (Sum.elim y u) ↔ T j (Sum.elim y fun _ => u i) := by
  have e : (Sum.elim y u ∘ Sum.elim Sum.inl fun _ => Sum.inr i : V ⊕ Unit → ℂ) = Sum.elim y fun _ => u i :=
    funext fun s => by cases s <;> rfl
  unfold ElimInlCondition_4
  rw [hvImpl]
  exact Iff.of_eq (congrArg (T j) e)

theorem elimInProof_106 {W : Type} {n : ℕ} {v : ℕ → Option (V ⊕ W)} {T : W → (V ⊕ Unit → ℂ) → Prop} {y : V → ℂ}
    {u : Fin n → ℂ} {i : Fin n} (h : ∀ j, v i = some (.inr j) → T j (Sum.elim y fun _ => u i)) :
    ElimInlCondition_4 v T i (Sum.elim y u) := by
  cases hvImpl : v i with
  | none => simp [ElimInlCondition_4, hvImpl]
  | some s =>
    cases s with
    | inl k => simp [ElimInlCondition_4, hvImpl]
    | inr j => exact (elimIff_9 hvImpl).2 (h j hvImpl)

end Arithmetic.EffectiveFormImpl.EncodablePureTheory
