import P.BombieriLangHeights.SearchProcedures.ParId

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

def SearchProcedureCondition : Prop := ∀ E : ℕ → List SearchProcedure, (∀ N, ∃ x, ∀ i ≤ N, ArithmeticSearchHeightsCondition (E i) x) → ∃ x, ∀ i, ArithmeticSearchHeightsCondition (E i) x

structure TopCondition_2 : Prop where
  embed (ι k : Type) [Countable ι] [Field k] [CharZero k] (x : ι → k) : ∃ x' : ι → ℂ, ReadCondition x x'
  shadow (E : List SearchProcedure) (x x' : ℕ → ℂ) : ReadCondition x x' → ArithmeticSearchHeightsCondition E x → ArithmeticSearchHeightsCondition E x'
  witness (E : List SearchProcedure) (x : ℕ → ℂ) : ArithmeticSearchHeightsCondition E x → ∃ y, (∀ c ∈ E, c.val (normLeBoundedContinuousFunction x y) = 0) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) (y i)
  free (x x' : ℕ → ℂ) (t t' : ℂ) : ReadCondition x x' → Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t →
    Transcendental (IntermediateField.adjoin ℚ (Set.range x')) t' → ReadCondition (logGtRec t x) (logGtRec t' x')
  relation (x : ℕ → ℂ) (t : ℂ) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range x)) t ↔
    ∃ p : SearchProcedure, p.val (logGtRec t x) = 0 ∧ ∃ t', p.val (logGtRec t' x) ≠ 0
  avoid (ι : Type) [Countable ι] (x : ι → ℂ) (Z : Set ℂ) : Z.Countable →
    ∃ t ∉ Z, Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

def SearchProcedureCondition_2 : Prop := ∀ (E : List SearchProcedure) (x : ℕ → ℂ), ¬ArithmeticSearchHeightsCondition E x → ∃ (A : List SearchProcedure) (d : SearchProcedure),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x', (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ¬ArithmeticSearchHeightsCondition E x'

def RealRangeCondition : Prop := ∀ (E : List SearchProcedure) (x : ℕ → ℂ), ArithmeticSearchHeightsCondition E x → ∃ (A w r : List SearchProcedure) (d : SearchProcedure) (n : ℕ),
  (∀ c ∈ A, c.val x = 0) ∧ d.val x ≠ 0 ∧ ∀ x' : ℕ → ℂ, (∀ c ∈ A, c.val x' = 0) → d.val x' ≠ 0 → ∀ θ : ℂ,
    d.val x' * θ ^ (n + 1) + ((List.range (n + 1)).map fun i => (w.getD i []).val x' * θ ^ i).sum = 0 →
      ∀ c ∈ E, c.val (normLeBoundedContinuousFunction x' fun i => (r.getD i []).val (logGtRec θ x') / d.val x') = 0

def NumberFieldMvPolynomialCondition_6 : Prop := ∀ (α : Type) [Primcodable α] (R : α → (ℕ → ℂ) → Prop), ComputableEncodeBoundCondition R →
  ComputableEncodeBoundCondition fun a x => ¬R a x

def ComputableConditionCondition : Prop := ∀ (α : Type) [Primcodable α] (S : α × ℕ → (ℕ → ℂ) → Prop), ComputableEncodeBoundCondition S →
  (∀ a x, ∃ c, S (a, c) x) → ∃ N : α → ℕ, Computable N ∧ ∀ a x, ∃ c ≤ N a, S (a, c) x

def IsAlgClosedCharZeroCondition : Prop := ∃ W : ℕ → ℕ, lamInProof W ∧ ∀ (E : List SearchProcedure) (x : ℕ → ℂ), ∃ p : SearchProcedure, encode p ≤ W (encode E) ∧
  (∃ t, p.val (logGtRec t x) ≠ 0) ∧ ((∀ t, ArithmeticSearchHeightsCondition E (logGtRec t x) → p.val (logGtRec t x) = 0) ∨
    ∀ t, ¬ArithmeticSearchHeightsCondition E (logGtRec t x) → p.val (logGtRec t x) = 0)

structure AddSubmonoidCoeffCondition : Prop where
  encodeBound (E : List SearchProcedure) : E.length ≤ encode E ∧ ∀ c ∈ E, encode c ≤ encode E
  code (c : SearchProcedure) : c.length ≤ encode c ∧ ∀ m ∈ c, m.2.length ≤ encode c ∧ ∀ i ∈ m.2, i < encode c
  list : ∃ G : ℕ → ℕ, lamInProof G ∧ ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
    (∀ a ∈ l, encode a ≤ b) → encode l ≤ G b
  prog (α β : Type) [Primcodable α] [Primcodable β] (f : α → β) : Computable f →
    ∃ G : ℕ → ℕ, lamInProof G ∧ ∀ a b, encode a ≤ b → encode (f a) ≤ G b
  isOpenMemTarget (E : List SearchProcedure) (x x' : ℕ → ℂ) : (∀ i < encode E, x i = x' i) → ArithmeticSearchHeightsCondition E x → ArithmeticSearchHeightsCondition E x'
  primrecInProof_2 (V : Type) (c : SearchProcedure) (v : ℕ → Option V) : primrecInProof_2 (c.val fun i => (v i).elim 0 (X : V → MvPolynomial V ℤ)) ≤
    2 * encode c

structure PureMvPolynomialPrimrecEncodeData (G : ℕ → ℕ) : Prop where
  pure (V : Type) (p : Prop) (b : ℕ) : SearchProcedureEncodeCondition (G b) fun _ : V → ℂ => p
  zero (V : Type) (p : MvPolynomial V ℤ) (b : ℕ) : primrecInProof_2 p ≤ b → SearchProcedureEncodeCondition (G b) fun y : V → ℂ => aeval y p = 0
  not (V : Type) (R : (V → ℂ) → Prop) (b : ℕ) : SearchProcedureEncodeCondition b R → SearchProcedureEncodeCondition (G b) fun y => ¬R y
  all (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) : Nat.card J ≤ b → (∀ j, SearchProcedureEncodeCondition b (R j)) →
    SearchProcedureEncodeCondition (G b) fun y => ∀ j, R j y
  ex (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) : SearchProcedureEncodeCondition b R → SearchProcedureEncodeCondition (G b) fun y => ∃ a, R (Sum.elim y a)
  order (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) : SearchProcedureEncodeCondition b R → (∀ v, e v ≤ b) →
    ∃ E : List SearchProcedure, encode E ≤ G b ∧ ∀ x : ℕ → ℂ, R (x ∘ e) ↔ ArithmeticSearchHeightsCondition E x

def LamCondition_26 : Prop := ∃ G : ℕ → ℕ, lamInProof G ∧ PureMvPolynomialPrimrecEncodeData G

structure PureEtaleCoordinatesSubmoduleData : Prop where
  pure {Γ : EtaleCoordinates} (p : Γ.P → Prop) : submoduleInProof_43 Γ fun π _ => p π
  not {Γ R} : submoduleInProof_43 Γ R → submoduleInProof_43 Γ fun π x => ¬R π x
  and {Γ R S} : submoduleInProof_43 Γ R → submoduleInProof_43 Γ S → submoduleInProof_43 Γ fun π x => R π x ∧ S π x
  or {Γ R S} : submoduleInProof_43 Γ R → submoduleInProof_43 Γ S → submoduleInProof_43 Γ fun π x => R π x ∨ S π x
  imp {Γ R S} : submoduleInProof_43 Γ R → submoduleInProof_43 Γ S → submoduleInProof_43 Γ fun π x => R π x → S π x
  iff {Γ R S} : submoduleInProof_43 Γ R → submoduleInProof_43 Γ S → submoduleInProof_43 Γ fun π x => R π x ↔ S π x
  encodeInProof {Γ : EtaleCoordinates} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : FormsNcardCondition J → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → submoduleInProof_43 Γ fun π x => ∀ j, R π x j
  encodeInProof_5 {Γ : EtaleCoordinates} {J : Γ.P → Type} {R : ∀ π, Γ.X π → J π → Prop} : FormsNcardCondition J → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : ∀ π, J (ρ.par π)), submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → submoduleInProof_43 Γ fun π x => ∃ j, R π x j
  encodeInProof_8 {Γ : EtaleCoordinates} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : lamInProof n → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), lamInProof j → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → submoduleInProof_43 Γ fun π x => ∀ j ≤ n π, R π x j
  encodeInProof_7 {Γ : EtaleCoordinates} {n : Γ.P → ℕ} {R : ∀ π, Γ.X π → ℕ → Prop} : lamInProof n → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : Γ'.P → ℕ), lamInProof j → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (j π)) → submoduleInProof_43 Γ fun π x => ∃ j ≤ n π, R π x j
  hSubmoduleGt {Γ : EtaleCoordinates} {Y W r h} {R : ∀ π x, Y π x → Prop} : (submoduleInProof_43 (Γ.ackBound W) fun π x => ∃ a, r π x.1 a x.2) →
    (submoduleInProof_43 (Γ.ext Y W r h) fun π x => R π x.1 x.2) → submoduleInProof_43 Γ fun π x => ∃ a, R π x a
  complexInProof_4 {Γ : EtaleCoordinates} {Y W r h} {R : ∀ π x, Y π x → Prop} {R' : ∀ π, Γ.X π → (W π → ℂ) → Prop} :
    (submoduleInProof_43 (Γ.ackBound W) fun π x => R' π x.1 x.2) → (∀ π x a y, r π x a y → (R π x a ↔ R' π x y)) →
      submoduleInProof_43 (Γ.ext Y W r h) fun π x => R π x.1 x.2
  encodeInProof_4 {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), ComapDistinctCondition Γ' (fun π => W (ρ.par π)) a →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → submoduleInProof_43 Γ fun π x => ∃ a, R π x a
  encodeInProof_3 {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} : (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (a : ∀ π, Γ'.X π → W (ρ.par π) → ℂ), ComapDistinctCondition Γ' (fun π => W (ρ.par π)) a →
      submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → submoduleInProof_43 Γ fun π x => ∀ a, R π x a
  complexInProof_2 {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), SubmoduleAckBoundCondition Γ' a →
    submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → submoduleInProof_43 Γ fun π x => ∃ a, R π x a
  complexInProof {Γ : EtaleCoordinates} {R : ∀ π, Γ.X π → ℂ → Prop} : (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), SubmoduleAckBoundCondition Γ' a →
    submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → submoduleInProof_43 Γ fun π x => ∀ a, R π x a
  given {Γ : EtaleCoordinates} {R} {S : ∀ π x, R π x → Prop} : submoduleInProof_43 Γ R → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (h : ∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)), submoduleInProof_43 Γ' fun π x => S (ρ.par π) (ρ.pt x) (h π x)) →
      submoduleInProof_43 Γ fun π x => ∃ h, S π x h
  encodeInProof_6 {Γ : EtaleCoordinates} {R S : ∀ π, Γ.X π → Prop} : submoduleInProof_43 Γ R → (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ),
    (∀ π (x : Γ'.X π), R (ρ.par π) (ρ.pt x)) → submoduleInProof_43 Γ' fun π x => S (ρ.par π) (ρ.pt x)) → submoduleInProof_43 Γ fun π x => R π x ∧ S π x
  var {Γ : EtaleCoordinates} (W : Γ.P → Type) : ComapDistinctCondition (Γ.ackBound W) W fun _ x => x.2
  zero {Γ : EtaleCoordinates} {W : Γ.P → Type} (p : ∀ π, MvPolynomial (W π) ℤ) : (lamInProof fun π => primrecInProof_2 (p π)) →
    submoduleInProof_43 (Γ.ackBound W) fun π x => aeval x.2 (p π) = 0
  subst {Γ : EtaleCoordinates} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop} {a} :
    (submoduleInProof_43 (Γ.ackBound W) fun π x => R π x.1 x.2) → ComapDistinctCondition Γ W a → submoduleInProof_43 Γ fun π x => R π x (a π x)
  statement_eq_proof_type {P : Type} [CardNatAbsCondition P] {V : P → Type} {R} : SubmoduleEtaleCoordinatesCondition V R → ∀ π y y', ReadCondition y y' → R π y → R π y'

structure GraphEtaleCoordinatesSubmoduleData : Prop where
  graph {Γ : EtaleCoordinates} {φ : ∀ π, Γ.X π → ℂ} : (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (a : ∀ π, Γ'.X π → ℂ), SubmoduleAckBoundCondition Γ' a →
    submoduleInProof_43 Γ' fun π x => a π x = φ (ρ.par π) (ρ.pt x)) → SubmoduleAckBoundCondition Γ φ
  eq {Γ φ ψ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ → submoduleInProof_43 Γ fun π x => φ π x = ψ π x
  ne {Γ φ ψ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ → submoduleInProof_43 Γ fun π x => φ π x ≠ ψ π x
  zero {Γ} : SubmoduleAckBoundCondition Γ fun _ _ => 0
  one {Γ} : SubmoduleAckBoundCondition Γ fun _ _ => 1
  nat {Γ : EtaleCoordinates} {n : Γ.P → ℕ} : lamInProof n → SubmoduleAckBoundCondition Γ fun π _ => n π
  int {Γ : EtaleCoordinates} {n : Γ.P → ℤ} : lamInProof n → SubmoduleAckBoundCondition Γ fun π _ => n π
  add {Γ φ ψ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ → SubmoduleAckBoundCondition Γ fun π x => φ π x + ψ π x
  sub {Γ φ ψ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ → SubmoduleAckBoundCondition Γ fun π x => φ π x - ψ π x
  neg {Γ φ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ fun π x => -φ π x
  mul {Γ φ ψ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ → SubmoduleAckBoundCondition Γ fun π x => φ π x * ψ π x
  inv {Γ φ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ fun π x => (φ π x)⁻¹
  div {Γ φ ψ} : SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ → SubmoduleAckBoundCondition Γ fun π x => φ π x / ψ π x
  pow {Γ : EtaleCoordinates} {φ} {n : Γ.P → ℕ} : SubmoduleAckBoundCondition Γ φ → lamInProof n → SubmoduleAckBoundCondition Γ fun π x => φ π x ^ n π
  ite {Γ R φ ψ} [∀ π x, Decidable (R π x)] : submoduleInProof_43 Γ R → SubmoduleAckBoundCondition Γ φ → SubmoduleAckBoundCondition Γ ψ →
    SubmoduleAckBoundCondition Γ fun π x => if R π x then φ π x else ψ π x
  sum {Γ : EtaleCoordinates} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (lamInProof fun π => (s π).card) →
    (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → SubmoduleAckBoundCondition Γ fun π x => ∑ j ∈ s π, φ π x j
  prod {Γ : EtaleCoordinates} {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} : (lamInProof fun π => (s π).card) →
    (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) → SubmoduleAckBoundCondition Γ fun π x => ∏ j ∈ s π, φ π x j
  det {Γ : EtaleCoordinates} {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} : lamInProof n →
    (ComapDistinctCondition Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) → SubmoduleAckBoundCondition Γ fun π x => (M π x).det
  aeval {Γ : EtaleCoordinates} {W : Γ.P → Type} {a} (p : ∀ π, MvPolynomial (W π) ℤ) : (lamInProof fun π => primrecInProof_2 (p π)) → ComapDistinctCondition Γ W a →
    SubmoduleAckBoundCondition Γ fun π x => aeval (a π x) (p π)
  elim {Γ : EtaleCoordinates} {W W' : Γ.P → Type} {a a'} : ComapDistinctCondition Γ W a → ComapDistinctCondition Γ W' a' →
    ComapDistinctCondition Γ (fun π => W π ⊕ W' π) fun π x => Sum.elim (a π x) (a' π x)
  indep {Γ : EtaleCoordinates} {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} : FormsNcardCondition I → FormsNcardCondition J →
    (ComapDistinctCondition Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) → submoduleInProof_43 Γ fun π x => LinearIndependent ℂ (a π x)

def EtaleCoordinatesSubmoduleCondition : Prop := ∀ (Γ : EtaleCoordinates) (R : ∀ π, Γ.X π → ℂ → Prop), (∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
  (a : ∀ π, Γ'.X π → ℂ), SubmoduleAckBoundCondition Γ' a → submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) (a π x)) → ∃ c : Γ.P → ℕ, lamInProof c ∧
    ∀ π x, {t | R π x t}.Countable → {t | R π x t}.Finite ∧ {t | R π x t}.ncard ≤ c π

def LamCountableCondition : Prop := ∀ (P : Type) [CardNatAbsCondition P] (V κ : P → Type) (a : ∀ π, κ π → V π) (R : ∀ π, (V π → ℂ) → Prop), FormsNcardCondition κ →
  SubmoduleEtaleCoordinatesCondition V R → ∃ c : P → ℕ, lamInProof c ∧ ∀ π (y : V π → ℂ) (v : V π), R π y →
    {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}.Countable → ∃ p : MvPolynomial (Option (κ π)) ℤ, primrecInProof_2 p ≤ c π ∧
      aeval (fun o : Option (κ π) => o.elim (y v) (y ∘ a π)) p = 0 ∧
        ∃ t, aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) p ≠ 0

def TopConditionRothConditionCondition_2 : Prop := BallEtaleSizedIteratesData → TopCondition_2 → SearchProcedureCondition
def TopConditionRothConditionCondition_3 : Prop := BallEtaleSizedIteratesData → TopCondition_2
def TopConditionRothConditionCondition : Prop := BallEtaleSizedIteratesData → TopCondition_2 → SearchProcedureCondition → SearchProcedureCondition_2
def GroundAvoidsCentersCondition_2 : Prop := BallEtaleSizedIteratesData → TopCondition_2 → SearchProcedureCondition_2 → RealRangeCondition
def ArithmeticCondition_71 : Prop := BallEtaleSizedIteratesData → SearchProcedureCondition → SearchProcedureCondition_2 → RealRangeCondition → NumberFieldMvPolynomialCondition_6
def RothConditionUniformCondition : Prop := BallEtaleSizedIteratesData → SearchProcedureCondition → NumberFieldMvPolynomialCondition_6 → ComputableConditionCondition
def RothCondition_2 : Prop := BallEtaleSizedIteratesData → AddSubmonoidCoeffCondition
def UniformCondition : Prop := BallEtaleSizedIteratesData → TopCondition_2 → AddSubmonoidCoeffCondition → SearchProcedureCondition → NumberFieldMvPolynomialCondition_6 → ComputableConditionCondition → IsAlgClosedCharZeroCondition
def LamConditionTopConditionCondition : Prop := BallEtaleSizedIteratesData → AddSubmonoidCoeffCondition → NumberFieldMvPolynomialCondition_6 → LamCondition_26
def TopConditionLamConditionCondition : Prop := TopCondition_2 → AddSubmonoidCoeffCondition → LamCondition_26 → PureEtaleCoordinatesSubmoduleData
def LamConditionCondition_7 : Prop := BallEtaleSizedIteratesData → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData
def LamConditionCondition_6 : Prop := BallEtaleSizedIteratesData → AddSubmonoidCoeffCondition → IsAlgClosedCharZeroCondition → LamCondition_26 → PureEtaleCoordinatesSubmoduleData → EtaleCoordinatesSubmoduleCondition
def LamConditionCondition_2 : Prop := BallEtaleSizedIteratesData → AddSubmonoidCoeffCondition → IsAlgClosedCharZeroCondition → LamCondition_26 → PureEtaleCoordinatesSubmoduleData → GraphEtaleCoordinatesSubmoduleData → LamCountableCondition

end Arithmetic.EffectiveFormImpl
