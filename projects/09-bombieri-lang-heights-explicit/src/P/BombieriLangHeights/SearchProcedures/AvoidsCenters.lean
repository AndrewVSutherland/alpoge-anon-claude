import P.BombieriLangHeights.SearchProcedures.SearchProcedure
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

noncomputable section

namespace Arithmetic.SearchHeights

open MvPolynomial V.SchemeSetting V.EffectiveForm

variable {α β : Type} [Primcodable α] [Primcodable β]

def SearchProcedureComputableCondition (p : α → MvPolynomial ℕ ℤ) : Prop := ∃ c : α → SearchProcedure, Computable c ∧ ∀ a, (c a).val X = p a

def normLeBoundedContinuousFunction (x y : ℕ → ℂ) (i : ℕ) : ℂ := if i % 2 = 0 then x (i / 2) else y (i / 2)

def ArithmeticSearchHeightsCondition (E : List SearchProcedure) (x : ℕ → ℂ) : Prop := ∃ y, ∀ c ∈ E, c.val (normLeBoundedContinuousFunction x y) = 0

def ComputableEncodeBoundCondition (R : α → (ℕ → ℂ) → Prop) : Prop := ∃ E : α → List SearchProcedure, Computable E ∧ ∀ a x, R a x ↔ ArithmeticSearchHeightsCondition (E a) x

def MvPolynomialIdealCondition_2 (R : α → (ℕ → ℂ) → Prop) : Prop := ComputableEncodeBoundCondition R ∧ ComputableEncodeBoundCondition fun a x => ¬ R a x

def VarNatNegPairCases (φ : α → (ℕ → ℂ) → ℂ) : Prop := ComputableEncodeBoundCondition fun a x => x 0 = φ a fun i => x (i + 1)

def ComputableMultisetCondition {ι : α → Type} [∀ a, Fintype (ι a)] (enc : ∀ a, ι a → β) : Prop :=
  ∃ l : α → List β, Computable l ∧ ∀ a, (l a : Multiset β) = Finset.univ.val.map (enc a)

def size (c : SearchProcedure) : ℕ := (c.map fun m => m.2.length + 1).sum

def logGtRec {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : R := i.casesOn a x

def comapEqValuation {R : Type} [Zero R] (T : List ℕ) (x : ℕ → R) (l : ℕ) : R := (T.map x).getD l 0

def FilterCondition (T : List ℕ) (x : ℕ → ℂ) : Prop := AlgebraicIndependent ℚ fun l : Fin T.length => x (T.get l)

structure PrimcodableComputableVarREPredData : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {p : β → _} {f : α → β} : SearchProcedureComputableCondition p → Computable f → SearchProcedureComputableCondition fun a => p (f a)
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → SearchProcedureComputableCondition fun a => X (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → SearchProcedureComputableCondition fun a => (f a : MvPolynomial ℕ ℤ)
  add {α : Type} [Primcodable α] {p q : α → _} : SearchProcedureComputableCondition p → SearchProcedureComputableCondition q → SearchProcedureComputableCondition fun a => p a + q a
  sub {α : Type} [Primcodable α] {p q : α → _} : SearchProcedureComputableCondition p → SearchProcedureComputableCondition q → SearchProcedureComputableCondition fun a => p a - q a
  mul {α : Type} [Primcodable α] {p q : α → _} : SearchProcedureComputableCondition p → SearchProcedureComputableCondition q → SearchProcedureComputableCondition fun a => p a * q a
  ite {α : Type} [Primcodable α] {p q : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → SearchProcedureComputableCondition p → SearchProcedureComputableCondition q →
    SearchProcedureComputableCondition fun a => if b a then p a else q a
  sum {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → SearchProcedureComputableCondition p →
    SearchProcedureComputableCondition fun a => ∑ i ∈ Finset.range (n a), p (a, i)
  prod {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ → _} : Computable n → SearchProcedureComputableCondition p →
    SearchProcedureComputableCondition fun a => ∏ i ∈ Finset.range (n a), p (a, i)
  subst {α : Type} [Primcodable α] {p : α → _} {q : α × ℕ → _} : SearchProcedureComputableCondition p → SearchProcedureComputableCondition q →
    SearchProcedureComputableCondition fun a => aeval (fun i => q (a, i)) (p a)
  det {α : Type} [Primcodable α] {n : α → ℕ} {p : α × ℕ × ℕ → _} : Computable n → SearchProcedureComputableCondition p →
    SearchProcedureComputableCondition fun a => (Matrix.of fun i j : Fin (n a) => p (a, i, j)).det
  isZero {α : Type} [Primcodable α] {p : α → _} : SearchProcedureComputableCondition p → ComputablePred fun a => p a = 0
  deriv : Computable₂ SearchProcedure.tendstoBound
  size : Computable size
  bounded {τ : Type} (c : SearchProcedure) (v : ℕ → MvPolynomial τ ℤ) : (∀ i, v i = 0 ∨ ∃ t, v i = X t) → Bounded (SearchHeights.size c) (c.val v)
  enumerate : ∃ l : ℕ → List SearchProcedure, Computable l ∧ ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded s H →
    ∃ c ∈ l s, c.val X = rename Fin.val H

structure PrimcodableREPredComputableData : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {P : β → Prop} {f : α → β} : REPred P → Computable f →
    REPred fun a => P (f a)
  and {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∧ Q a
  or {α : Type} [Primcodable α] {P Q : α → Prop} : REPred P → REPred Q → REPred fun a => P a ∨ Q a
  ex {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → REPred fun a => ∃ b, P (a, b)
  all {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} {l : α → List β} : REPred P → Computable l →
    REPred fun a => ∀ b ∈ l a, P (a, b)
  rEPredComputable {α : Type} [Primcodable α] {P : α × ℕ → Prop} {n : α → ℕ} : REPred P → Computable n →
    REPred fun a => ∀ i < n a, P (a, i)
  choice {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → ∃ f : α →. β, Partrec f ∧
    ∀ a, (∀ b ∈ f a, P (a, b)) ∧ ((∃ b, P (a, b)) → (f a).Dom)
  rEPred {α β : Type} [Primcodable α] [Primcodable β] {P : α × β → Prop} : REPred P → (∀ a, ∃ b, P (a, b)) →
    ∃ f : α → β, Computable f ∧ ∀ a, P (a, f a)
  flatMapInProof {β : Type} [Primcodable β] : ∃ t : List β × ℕ → List (List β), Computable t ∧
    ∀ l n w, w ∈ t (l, n) ↔ w.length = n ∧ ∀ b ∈ w, b ∈ l

structure FinPrimcodableComputableREPredData : Prop where
  fin {α : Type} [Primcodable α] {n : α → ℕ} : Computable n → ComputableMultisetCondition fun a (i : Fin (n a)) => (i : ℕ)
  prod {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι κ : α → Type} [∀ a, Fintype (ι a)]
    [∀ a, Fintype (κ a)] {e : ∀ a, ι a → β} {e' : ∀ a, κ a → γ} : ComputableMultisetCondition e → ComputableMultisetCondition e' →
      ComputableMultisetCondition fun a (p : ι a × κ a) => (e a p.1, e' a p.2)
  pi {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {n : α → ℕ} :
    Computable n → ComputableMultisetCondition e → ComputableMultisetCondition fun a (f : Fin (n a) → ι a) => List.ofFn fun i => e a (f i)
  comp {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {f : γ → α} : ComputableMultisetCondition e → Computable f → ComputableMultisetCondition fun c => e (f c)

structure PrimcodableComputablePureREPredData : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {R : β → _} {f : α → β} {v : α × ℕ → ℕ} : ComputableEncodeBoundCondition R → Computable f →
    Computable v → ComputableEncodeBoundCondition fun a x => R (f a) fun i => x (v (a, i))
  pure {α : Type} [Primcodable α] {P : α → Prop} : ComputablePred P → ComputableEncodeBoundCondition fun a _ => P a
  zero {α : Type} [Primcodable α] {p : α → _} : SearchProcedureComputableCondition p → MvPolynomialIdealCondition_2 fun a x => aeval x (p a) = 0
  and {α : Type} [Primcodable α] {R S : α → _} : ComputableEncodeBoundCondition R → ComputableEncodeBoundCondition S → ComputableEncodeBoundCondition fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : ComputableEncodeBoundCondition R → ComputableEncodeBoundCondition S → ComputableEncodeBoundCondition fun a x => R a x ∨ S a x
  all {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : ComputableEncodeBoundCondition R → Computable l →
    ComputableEncodeBoundCondition fun a x => ∀ b ∈ l a, R (a, b) x
  any {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : ComputableEncodeBoundCondition R → Computable l →
    ComputableEncodeBoundCondition fun a x => ∃ b ∈ l a, R (a, b) x
  ex {α : Type} [Primcodable α] {R : α → (ℕ → ℂ) → (ℕ → ℂ) → Prop} :
    (ComputableEncodeBoundCondition fun a z => R a (fun i => z (2 * i)) fun i => z (2 * i + 1)) → ComputableEncodeBoundCondition fun a x => ∃ y, R a x y
  map {α : Type} [Primcodable α] {R : α → _} : ComputableEncodeBoundCondition R → ∀ a x (σ : ℂ →+* ℂ), R a x → R a (σ ∘ x)

structure PrimcodableComputableVarREPredData_2 : Prop where
  comp {α β : Type} [Primcodable α] [Primcodable β] {φ : β → _} {f : α → β} {v : α × ℕ → ℕ} : VarNatNegPairCases φ → Computable f →
    Computable v → VarNatNegPairCases fun a x => φ (f a) fun i => x (v (a, i))
  var {α : Type} [Primcodable α] {f : α → ℕ} : Computable f → VarNatNegPairCases fun a x => x (f a)
  int {α : Type} [Primcodable α] {f : α → ℤ} : Computable f → VarNatNegPairCases fun a _ => f a
  val {α : Type} [Primcodable α] {c : α → SearchProcedure} {φ : α × ℕ → _} : Computable c → VarNatNegPairCases φ →
    VarNatNegPairCases fun a x => (c a).val fun i => φ (a, i) x
  add {α : Type} [Primcodable α] {φ ψ : α → _} : VarNatNegPairCases φ → VarNatNegPairCases ψ → VarNatNegPairCases fun a x => φ a x + ψ a x
  sub {α : Type} [Primcodable α] {φ ψ : α → _} : VarNatNegPairCases φ → VarNatNegPairCases ψ → VarNatNegPairCases fun a x => φ a x - ψ a x
  mul {α : Type} [Primcodable α] {φ ψ : α → _} : VarNatNegPairCases φ → VarNatNegPairCases ψ → VarNatNegPairCases fun a x => φ a x * ψ a x
  div {α : Type} [Primcodable α] {φ ψ : α → _} : VarNatNegPairCases φ → VarNatNegPairCases ψ → VarNatNegPairCases fun a x => φ a x / ψ a x
  pow {α : Type} [Primcodable α] {φ : α → _} {n : α → ℕ} : VarNatNegPairCases φ → Computable n → VarNatNegPairCases fun a x => φ a x ^ n a
  ite {α : Type} [Primcodable α] {φ ψ : α → _} {b : α → Prop} [DecidablePred b] : ComputablePred b → VarNatNegPairCases φ → VarNatNegPairCases ψ →
    VarNatNegPairCases fun a x => if b a then φ a x else ψ a x
  cons {α : Type} [Primcodable α] {φ : α → _} {ψ : α × ℕ → _} : VarNatNegPairCases φ → VarNatNegPairCases ψ →
    VarNatNegPairCases fun (p : α × ℕ) x => logGtRec (φ p.1 x) (fun i => ψ (p.1, i) x) p.2
  pick {α : Type} [Primcodable α] {T : α → List ℕ} {ψ : α × ℕ → _} : Computable T → VarNatNegPairCases ψ →
    VarNatNegPairCases fun (p : α × ℕ) x => comapEqValuation (T p.1) (fun i => ψ (p.1, i) x) p.2
  sum {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : VarNatNegPairCases φ → Computable l →
    VarNatNegPairCases fun a x => ((l a).map fun b => φ (a, b) x).sum
  prod {α β : Type} [Primcodable α] [Primcodable β] {φ : α × β → _} {l : α → List β} : VarNatNegPairCases φ → Computable l →
    VarNatNegPairCases fun a x => ((l a).map fun b => φ (a, b) x).prod
  det {α : Type} [Primcodable α] {n : α → ℕ} {φ : α × ℕ × ℕ → _} : Computable n → VarNatNegPairCases φ →
    VarNatNegPairCases fun a x => (Matrix.of fun i j : Fin (n a) => φ (a, i, j) x).det
  polynomialMvPolynomial_10 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {φ : α × β → _} : ComputableMultisetCondition e → VarNatNegPairCases φ →
      (VarNatNegPairCases fun a x => ∑ i, φ (a, e a i) x) ∧ VarNatNegPairCases fun a x => ∏ i, φ (a, e a i) x
  eq {α : Type} [Primcodable α] {φ ψ : α → _} : VarNatNegPairCases φ → VarNatNegPairCases ψ → MvPolynomialIdealCondition_2 fun a x => φ a x = ψ a x
  not {α : Type} [Primcodable α] {R : α → _} : MvPolynomialIdealCondition_2 R → MvPolynomialIdealCondition_2 fun a x => ¬ R a x
  and {α : Type} [Primcodable α] {R S : α → _} : MvPolynomialIdealCondition_2 R → MvPolynomialIdealCondition_2 S → MvPolynomialIdealCondition_2 fun a x => R a x ∧ S a x
  or {α : Type} [Primcodable α] {R S : α → _} : MvPolynomialIdealCondition_2 R → MvPolynomialIdealCondition_2 S → MvPolynomialIdealCondition_2 fun a x => R a x ∨ S a x
  computableInProof_7 {α β : Type} [Primcodable α] [Primcodable β] {R : α × β → _} {l : α → List β} : MvPolynomialIdealCondition_2 R → Computable l →
    (MvPolynomialIdealCondition_2 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ MvPolynomialIdealCondition_2 fun a x => ∃ b ∈ l a, R (a, b) x
  below {α : Type} [Primcodable α] {R : α × ℕ → _} {n : α → ℕ} : MvPolynomialIdealCondition_2 R → Computable n →
    (MvPolynomialIdealCondition_2 fun a x => ∀ i < n a, R (a, i) x) ∧ MvPolynomialIdealCondition_2 fun a x => ∃ i < n a, R (a, i) x
  hMap_203 {α β : Type} [Primcodable α] [Primcodable β] {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β}
    {R : α × β → _} : ComputableMultisetCondition e → ComputableEncodeBoundCondition R →
      (ComputableEncodeBoundCondition fun a x => ∀ i, R (a, e a i) x) ∧ ComputableEncodeBoundCondition fun a x => ∃ i, R (a, e a i) x

def AvoidsCenters : Prop := ∀ (E : List SearchProcedure) (T : List ℕ), (∀ x, ArithmeticSearchHeightsCondition E x → ¬ FilterCondition T x) →
  ∃ D : SearchProcedure, D.val (comapEqValuation (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 ∧ ∀ x, ArithmeticSearchHeightsCondition E x → D.val (comapEqValuation T x) = 0

def PrimcodableREPredCondition : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), ComputableEncodeBoundCondition R →
  (REPred fun a => ∀ x, ¬ R a x) ∧ ∀ T : α → List ℕ, Computable T → REPred fun a => ∀ x, R a x → ¬ FilterCondition (T a) x

def ArithmeticSearchHeightsCondition_3 : Prop := SearchProcedureMvPolynomialCondition → PrimcodableREPredComputableData → PrimcodableComputableVarREPredData

def ArithmeticSearchHeightsCondition_2 : Prop := SearchProcedureMvPolynomialCondition → PrimcodableComputableVarREPredData → PrimcodableComputablePureREPredData

def ArithmeticSearchHeightsCondition_4 : Prop := SearchProcedureMvPolynomialCondition → PrimcodableComputableVarREPredData → PrimcodableComputablePureREPredData → PrimcodableComputableVarREPredData_2

def AvoidsCentersCondition : Prop := SearchProcedureMvPolynomialCondition → AvoidsCenters

def AvoidsCentersCondition_3 : Prop := SearchProcedureMvPolynomialCondition → PrimcodableComputableVarREPredData → PrimcodableREPredComputableData → PrimcodableComputablePureREPredData → PrimcodableComputableVarREPredData_2 → AvoidsCenters → PrimcodableREPredCondition

end Arithmetic.SearchHeights
