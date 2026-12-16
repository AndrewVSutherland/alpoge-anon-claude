import P.BombieriLangHeights.SearchProcedures.AvoidsCenters
import P.BombieriLangHeights.SearchProcedures.Option

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial V.SchemeSetting SearchHeights Encodable

structure BallEtaleSizedIteratesData : Prop where
  code : SearchProcedureMvPolynomialCondition
  parInProof_18 : PrimcodableComputableVarREPredData
  enum : PrimcodableREPredComputableData
  polynomialMvPolynomial_10 : FinPrimcodableComputableREPredData
  parInProof_3 : PrimcodableComputablePureREPredData
  term : PrimcodableComputableVarREPredData_2
  empty : PrimcodableREPredCondition
  bounded : V.EffectiveForm.MvPolynomialBoundedDegreeCondition

def ReadCondition {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def SearchProcedureEncodeCondition {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List SearchProcedure) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ ArithmeticSearchHeightsCondition E fun i => (v i).elim 0 y

structure EtaleCoordinates : Type 2 where
  P : Type
  [size : CardNatAbsCondition P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] EtaleCoordinates.size

structure Hom (Γ' Γ : EtaleCoordinates) : Type 1 where
  par : Γ'.P → Γ.P
  powDvdIdeal : lamInProof par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace EtaleCoordinates

abbrev algebraMapIdentity (P : Type) [CardNatAbsCondition P] : EtaleCoordinates := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : EtaleCoordinates)

abbrev comapDistinct (J : Γ.P → Type) : EtaleCoordinates :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev contDiffAtEqFderiv_2 : EtaleCoordinates := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev ackBound (W : Γ.P → Type) : EtaleCoordinates := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : EtaleCoordinates := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end EtaleCoordinates

namespace Hom
variable {Γ Γ' Γ'' : EtaleCoordinates}

def reflImpl (Γ : EtaleCoordinates) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.powDvdIdeal.comp ρ'.powDvdIdeal,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def comapDistinct_2 (Γ : EtaleCoordinates) (J : Γ.P → Type) : Hom (Γ.comapDistinct J) Γ :=
  ⟨fun p => p.1, .matrixGt_2 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def ofNatGt (Γ : EtaleCoordinates) : Hom Γ.contDiffAtEqFderiv_2 Γ := ⟨fun p => p.1, .computableGt .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def ackBound_11 (Γ : EtaleCoordinates) (W : Γ.P → Type) : Hom (Γ.ackBound W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def idInl (Γ : EtaleCoordinates) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def toCardZModCondition (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.comapDistinct J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.powDvdIdeal.lamGt_5 j, ρ.pt, ρ.var, ρ.rep⟩

def computableGtToNat (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : lamInProof n) : Hom Γ' Γ.contDiffAtEqFderiv_2 :=
  ⟨fun π => (ρ.par π, n π), ρ.powDvdIdeal.evalEqZero h, ρ.pt, ρ.var, ρ.rep⟩

def comapDistinct (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.comapDistinct fun π => J (ρ.par π)) (Γ.comapDistinct J) :=
  ((comapDistinct_2 Γ' _).trans ρ).toCardZModCondition fun p => p.2

def contDiffAtEqFderiv_2 (ρ : Hom Γ' Γ) : Hom Γ'.contDiffAtEqFderiv_2 Γ.contDiffAtEqFderiv_2 := ((ofNatGt Γ').trans ρ).computableGtToNat (n := fun p => p.2) (.snd .id')

def ackBound (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.ackBound fun π => W (ρ.par π)) (Γ.ackBound W) :=
  ⟨ρ.par, ρ.powDvdIdeal, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : EtaleCoordinates)

def submoduleInProof_43 (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, lamInProof c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, SearchProcedureEncodeCondition (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def SubmoduleAckBoundCondition (φ : ∀ π, Γ.X π → ℂ) : Prop := submoduleInProof_43 (Γ.ackBound fun _ => Unit) fun π x => x.2 () = φ π x.1

def ComapDistinctCondition (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := SubmoduleAckBoundCondition (Γ.comapDistinct W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : EtaleCoordinates}

theorem SearchProcedureEncodeCondition.supportEqAlgebraMap {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : SearchProcedureEncodeCondition b R) (e : V → V') :
    SearchProcedureEncodeCondition b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem submoduleInProof_43.pull {R} (h : submoduleInProof_43 Γ R) (ρ : Hom Γ' Γ) : submoduleInProof_43 Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.powDvdIdeal, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.supportEqAlgebraMap (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem submoduleInProof_43.congr {R S} (h : submoduleInProof_43 Γ R) (e : ∀ π x, S π x ↔ R π x) : submoduleInProof_43 Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem SubmoduleAckBoundCondition.pull {φ} (h : SubmoduleAckBoundCondition Γ φ) (ρ : Hom Γ' Γ) : SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  submoduleInProof_43.pull h (ρ.ackBound _)

theorem SubmoduleAckBoundCondition.congr {φ ψ} (h : SubmoduleAckBoundCondition Γ φ) (e : ∀ π x, ψ π x = φ π x) : SubmoduleAckBoundCondition Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem ComapDistinctCondition.pull {W φ} (h : ComapDistinctCondition Γ W φ) (ρ : Hom Γ' Γ) :
    ComapDistinctCondition Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := SubmoduleAckBoundCondition.pull h (ρ.comapDistinct W)

theorem ComapDistinctCondition.denumerableIdentity {W φ} (h : ComapDistinctCondition Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := SubmoduleAckBoundCondition.pull h (ρ.toCardZModCondition j)

theorem ComapDistinctCondition.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), SubmoduleAckBoundCondition Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : ComapDistinctCondition Γ W φ :=
  h _ (.comapDistinct_2 Γ W) fun p => p.2

def SubmoduleEtaleCoordinatesCondition {P : Type} [CardNatAbsCondition P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  submoduleInProof_43 ((EtaleCoordinates.algebraMapIdentity P).ackBound V) fun π x => R π x.2

end Arithmetic.EffectiveFormImpl
