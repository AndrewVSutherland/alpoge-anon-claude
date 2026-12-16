import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl.UniformCondition

open V.SchemeSetting SearchHeights Encodable

variable {α : Type} [Primcodable α]

theorem arithmeticEffectiveForm_15 {R S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) (e : ∀ a x, S a x ↔ R a x) :
    ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem notCongr_2 {R S : α → (ℕ → ℂ) → Prop} (h : MvPolynomialIdealCondition_2 R) (e : ∀ a x, S a x ↔ R a x) :
    MvPolynomialIdealCondition_2 S :=
  ⟨arithmeticEffectiveForm_15 h.1 e, arithmeticEffectiveForm_15 h.2 fun a x => not_congr (e a x)⟩

theorem aevalIff (T : BallEtaleSizedIteratesData) {φ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) : MvPolynomialIdealCondition_2 fun a x => φ a x = 0 :=
  notCongr_2 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem termVarGt (T : BallEtaleSizedIteratesData) {c : α → SearchProcedure} (hc : Computable c) : VarNatNegPairCases fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem addGt_51 (T : BallEtaleSizedIteratesData) {c : α → SearchProcedure} (hc : Computable c) :
    VarNatNegPairCases fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem addEqZ (z : ℕ → ℂ) : logGtRec (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem computablePrimrecGt (T : BallEtaleSizedIteratesData) {B : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition B) :
    ComputableEncodeBoundCondition fun a x => ∃ t, B a (logGtRec t x) := by
  have hvImpl : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.parInProof_3.comp h Computable.id hvImpl
  have h2 : ComputableEncodeBoundCondition fun a (z : ℕ → ℂ) => B a (logGtRec (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine arithmeticEffectiveForm_15 h1 fun a z => ?_
    have e : (logGtRec (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact arithmeticEffectiveForm_15 (T.parInProof_3.ex (R := fun a x y => B a (logGtRec (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def ArithmeticEffectiveFormCondition_18 (b : List SearchProcedure × SearchProcedure) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (logGtRec t x) ≠ 0) ∧ ((∀ t, ArithmeticSearchHeightsCondition b.1 (logGtRec t x) → b.2.val (logGtRec t x) = 0) ∨
    ∀ t, ¬ArithmeticSearchHeightsCondition b.1 (logGtRec t x) → b.2.val (logGtRec t x) = 0)

theorem searchProcedureGt (T : BallEtaleSizedIteratesData) (hC : NumberFieldMvPolynomialCondition_6) :
    ComputableEncodeBoundCondition fun (b : List SearchProcedure × SearchProcedure) x => ArithmeticEffectiveFormCondition_18 b x := by
  have hsh : ComputableEncodeBoundCondition fun (b : List SearchProcedure × SearchProcedure) (u : ℕ → ℂ) => ArithmeticSearchHeightsCondition b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have hNeInProof : ComputableEncodeBoundCondition fun (b : List SearchProcedure × SearchProcedure) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (aevalIff T (termVarGt T Computable.snd)).2
  have d1 := computablePrimrecGt T hNeInProof
  have d2 := hC _ _ (computablePrimrecGt T (T.parInProof_3.and hsh hNeInProof))
  have d3 := hC _ _ (computablePrimrecGt T (T.parInProof_3.and (hC _ _ hsh) hNeInProof))
  refine arithmeticEffectiveForm_15 (T.parInProof_3.and d1 (T.parInProof_3.or d2 d3)) fun b x => ?_
  simp only [ArithmeticEffectiveFormCondition_18, ne_eq, not_exists, not_and, not_not]

end Arithmetic.EffectiveFormImpl.UniformCondition
