import P.ArithmeticMiyaokaYau.EffectiveFormEncoding.ProjEncode
noncomputable section
namespace Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem arithmeticEffectiveForm_12 {R S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) (e : ∀ a x, S a x ↔ R a x) : ComputableEncodeBoundCondition S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem addIdentityHgEq {R S : α → (ℕ → ℂ) → Prop} (h : MvPolynomialIdealCondition_2 R) (e : ∀ a x, S a x ↔ R a x) :
    MvPolynomialIdealCondition_2 S :=
  ⟨arithmeticEffectiveForm_12 h.1 e, arithmeticEffectiveForm_12 h.2 fun a x => not_congr (e a x)⟩

theorem evalIdentity_37 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) (e : ∀ a x, ψ a x = φ a x) : VarNatNegPairCases ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem arithmeticEffectiveForm_57 (C : EffectiveFormImpl.NumberFieldMvPolynomialCondition_6) {R : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) : MvPolynomialIdealCondition_2 R :=
  ⟨h, C α R h⟩

theorem arithmeticEffectiveForm_19 (T : BallEtaleSizedIteratesData) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (hvImpl : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : ComputableEncodeBoundCondition S :=
  arithmeticEffectiveForm_12 (T.parInProof_3.comp h hf hvImpl) e

@[simp] theorem mulIdentity_58 (x y : ℕ → ℂ) (i : ℕ) : normLeBoundedContinuousFunction x y (2 * i) = x i := by
  simp [normLeBoundedContinuousFunction]

@[simp] theorem addIdentity_38 (x y : ℕ → ℂ) (i : ℕ) : normLeBoundedContinuousFunction x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [normLeBoundedContinuousFunction, this, Nat.add_mod]

@[simp] theorem mulIdentityEq_2 (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y 0 = x 0 := mulIdentity_58 x y 0

@[simp] theorem yIdentity (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y 1 = y 0 := addIdentity_38 x y 0

theorem addIdentity_179 (w : ℕ → ℂ) : normLeBoundedContinuousFunction (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem iffArithmeticEffectiveForm {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem addIdentityGt (T : BallEtaleSizedIteratesData) {R : α → (ℕ → ℂ) → Prop} (h : ComputableEncodeBoundCondition R) :
    ComputableEncodeBoundCondition fun a x => ∃ y, R a (normLeBoundedContinuousFunction x y) :=
  T.parInProof_3.ex (R := fun a x y => R a (normLeBoundedContinuousFunction x y)) (arithmeticEffectiveForm_12 h fun a z => by rw [addIdentity_179])

theorem searchProcedureGt_2 : ComputableEncodeBoundCondition fun (E : List SearchProcedure) x => ArithmeticSearchHeightsCondition E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem evalIdentityTermGt (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  evalIdentity_37 (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem evalIdentityTermGt_5 (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  evalIdentity_37 (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem evalIdentityTermGt_2 (T : BallEtaleSizedIteratesData) {n : α → ℕ} (hn : Computable n) : VarNatNegPairCases fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  evalIdentity_37 (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (evalIdentityTermGt_5 T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem evalIdentityTermGt_4 (T : BallEtaleSizedIteratesData) {φ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) : VarNatNegPairCases fun a x => (φ a x)⁻¹ :=
  evalIdentity_37 (T.term.div (evalIdentityTermGt_5 T) h) fun _ _ => by simp

theorem valueEqZero_353 (T : BallEtaleSizedIteratesData) {φ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) : MvPolynomialIdealCondition_2 fun a x => φ a x = 0 :=
  T.term.eq h (evalIdentityTermGt T)

theorem termNotGt (T : BallEtaleSizedIteratesData) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : VarNatNegPairCases φ) (h' : VarNatNegPairCases ψ) :
    MvPolynomialIdealCondition_2 fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem submonoidEndLeMatrix (T : BallEtaleSizedIteratesData) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : MvPolynomialIdealCondition_2 R) (hn : Computable n) :
    MvPolynomialIdealCondition_2 fun a x => ∀ i ≤ n a, R (a, i) x :=
  addIdentityHgEq (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem aIdentity_35 {R : Type} (a : R) (x : ℕ → R) : logGtRec a x 0 = a := rfl

@[simp] theorem addIdentity_157 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : logGtRec a x (i + 1) = x i := rfl

theorem subIdentity_220 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : logGtRec a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [logGtRec]

theorem primrecPredEqZero : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem evalIdentityTermGt_3 (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (k : ℕ) x => logGtRec 1 x k :=
  evalIdentity_37 (T.term.ite primrecPredEqZero.computablePred (evalIdentityTermGt_5 T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => subIdentity_220 1 x k

theorem effectiveFormGt (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (p : ℕ × ℕ) x => EffectiveFormImpl.aevalEqRange p.1 x p.2 :=
  evalIdentity_37 (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (evalIdentityTermGt T)) fun _ _ => rfl

theorem effectiveFormGt_4 (T : BallEtaleSizedIteratesData) : VarNatNegPairCases fun (p : ℕ × ℕ) x => logGtRec 1 (EffectiveFormImpl.aevalEqRange p.1 x) p.2 :=
  evalIdentity_37 (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (primrecPredEqZero.comp Primrec.snd).computablePred
    (evalIdentityTermGt_5 T) (T.term.comp (effectiveFormGt T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => subIdentity_220 1 _ p.2

def searchProcedure_3 (N : ℕ) : List SearchProcedure := (List.range (N + 1)).filterMap (decode₂ SearchProcedure)

theorem searchProcedureIffEncode {N : ℕ} {q : SearchProcedure} : q ∈ searchProcedure_3 N ↔ encode q ≤ N := by
  rw [searchProcedure_3, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem computableSearchProcedure : Computable searchProcedure_3 :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem effectiveFormGt_2 (T : BallEtaleSizedIteratesData) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : VarNatNegPairCases y) (hz : VarNatNegPairCases z) :
    MvPolynomialIdealCondition_2 fun a x => EffectiveFormImpl.MonicCondition (N a) (y a x) fun u => z (a, u) x := by
  have hy' : VarNatNegPairCases fun (b : (α × ℕ) × SearchProcedure) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × SearchProcedure => b.1.1) (v := fun p : ((α × ℕ) × SearchProcedure) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : VarNatNegPairCases fun (b : (α × ℕ) × SearchProcedure) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (evalIdentityTermGt_2 T (n := fun b : (α × ℕ) × SearchProcedure => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : VarNatNegPairCases fun (q : ((α × ℕ) × SearchProcedure) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × SearchProcedure) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × SearchProcedure) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : VarNatNegPairCases fun (q : ((α × ℕ) × SearchProcedure) × ℕ) x => logGtRec (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × SearchProcedure) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × SearchProcedure) × ℕ) x => z (q.1.1.1, q.2) x) (evalIdentityTermGt_4 T hy') hz'
  have hr : VarNatNegPairCases fun (b : (α × ℕ) × SearchProcedure) x => b.2.val (logGtRec (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × SearchProcedure => b.2) Computable.snd hc
  have hq := (T.term.computableInProof_7 (l := fun a' : α × ℕ => searchProcedure_3 (N a'.1)) (T.term.eq hl hr)
    (computableSearchProcedure.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine addIdentityHgEq hm fun a x => ?_
  simp only [EffectiveFormImpl.MonicCondition, Nat.lt_succ_iff, searchProcedureIffEncode]

end Arithmetic.EffectiveFormImpl.ComputablePredEncodableTheory
