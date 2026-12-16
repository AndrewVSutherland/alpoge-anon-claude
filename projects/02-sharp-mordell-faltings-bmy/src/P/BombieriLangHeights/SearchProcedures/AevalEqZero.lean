import P.BombieriLangHeights.SearchProcedures.SearchProcedure2

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting Encodable ArithmeticSearchHeightsCondition_2

namespace ArithmeticSearchHeightsCondition_4

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem mulIdentityEq_2 (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y 0 = x 0 := mulIdentity_58 x y 0

theorem addIdentityEq_2 (x y : ℕ → ℂ) : normLeBoundedContinuousFunction x y 3 = y 1 := addIdentity_38 x y 1

theorem encodeEqOne : encode true = 1 := rfl

theorem encodeEqZero : encode false = 0 := rfl

theorem encodeEqN (n : ℕ) : encode n = n := rfl

theorem evalIdentity_37 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (h : ∀ a x, φ a x = ψ a x) : VarNatNegPairCases ψ :=
  encodeInProof_2 hφ fun a x => by rw [h]

theorem encodeIff {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem qMemV {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : PrimcodableComputablePureREPredData)
include D

theorem hvComputableGt {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : VarNatNegPairCases φ) (hf : Computable f)
    (hvImpl : Computable v) : VarNatNegPairCases fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact encodeInProof_2 (D.comp hφ hf hv') fun a x => by simp

theorem addGt_191 {φ : β → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) : VarNatNegPairCases fun b x => φ b fun i => x (i + 1) :=
  hvComputableGt D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem computableGt_107 {φ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) : VarNatNegPairCases fun (p : α × Unit) x => φ p.1 x :=
  hvComputableGt D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem andPureGt {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) : VarNatNegPairCases fun a x => if b a then φ a x else ψ a x := by
  refine encodeInProof_2 (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem bifGt {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hψ : VarNatNegPairCases ψ) :
    VarNatNegPairCases fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine evalIdentity_37 (andPureGt D (b := fun p : α × Bool => p.2 = true)
    (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity Computable.snd (Computable.const true))
    (hvComputableGt D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (hvComputableGt D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem sMemEval {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : VarNatNegPairCases φ)
    (hl : Computable l) (hQ : ComputableEncodeBoundCondition Q) :
    ComputableEncodeBoundCondition fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (normLeBoundedContinuousFunction x y) := by
  have hvImpl : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    ComputableAlgebraicNumbers.affineHeightIdeal.computableGt_2 (ComputableAlgebraicNumbers.affineHeightIdeal.computablePredIdentity Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : ComputableEncodeBoundCondition fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    encodeInProof_2 (D.comp (f := id) hφ Computable.id hvImpl) fun p z => by simp
  have h2 : ComputableEncodeBoundCondition fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (normLeBoundedContinuousFunction x y))
    (encodeInProof_2 h2 fun a z => ?_)
  rw [addIdentity_179]

theorem addGt_93 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : VarNatNegPairCases φ) (hl : Computable l) (hQ : ComputableEncodeBoundCondition Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (normLeBoundedContinuousFunction x y)) : VarNatNegPairCases ψ :=
  encodeInProof_2 (sMemEval D (addGt_191 D hφ) hl hQ) fun a x => (h a x).symm

theorem valueEqZero_681 {P : α → SearchProcedure} (hP : Computable P) : ComputableEncodeBoundCondition fun a z => (P a).val z = 0 :=
  encodeInProof_2 (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [polynomialIdentity_19]

theorem aevalEqZero_36 (extInProof_5 : SearchProcedureMvPolynomialCondition) (P : MvPolynomial ℕ ℤ) : ComputableEncodeBoundCondition fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (extInProof_5 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem aevalEqZero_39 (extInProof_5 : SearchProcedureMvPolynomialCondition) (P : MvPolynomial ℕ ℤ) :
    ComputableEncodeBoundCondition fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (extInProof_5 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end ArithmeticSearchHeightsCondition_4

end Arithmetic.SearchHeights
