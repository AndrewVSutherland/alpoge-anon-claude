import P.ArithmeticMiyaokaYau.SearchProcedure.LamConditionCondition
import P.CurvesOverFunctionFields.PlacesAndReductionData.CardInjectiveSupportMonomialPrimes

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open MvPolynomial FunctionFieldCurves

structure FieldAlgTopParData : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [aevalEqAlgebraMap : IrreducibleSubmoduleCondition ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] FieldAlgTopParData.field FieldAlgTopParData.alg FieldAlgTopParData.aevalEqAlgebraMap

def toNatInProof (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (evalLePow k f).sumMax.toNat

def mNePolynomial (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace FieldAlgTopParData
variable (C : FieldAlgTopParData)

def TotalDegreeTopCondition (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def subringInProof_3 (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def analyticAtIdentity (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (mNePolynomial D fun m => y (true, m)) / aeval C.z (mNePolynomial D fun m => y (false, m))

end FieldAlgTopParData

variable (Γ : EtaleCoordinates) (C : ∀ π, Γ.X π → FieldAlgTopParData)

def submonoidEnd : Prop := (∃ n : Γ.P → ℕ, lamInProof n ∧ ∀ π x, (C π x).TotalDegreeTopCondition (n π)) ∧
  submoduleInProof_43 (Γ.ackBound fun _ => Fin 2) fun π x => (C π x.1).subringInProof_3 x.2

def LamToNatCondition (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, lamInProof e ∧ ∀ π x, toNatInProof ℂ (φ π x) ≤ e π) ∧
  submoduleInProof_43 (Γ.contDiffAtEqFderiv_2.ackBound fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).analyticAtIdentity p.2 x.2

def SubmoduleAckBoundCondition_2 (Q : ∀ π x, PlaceImpl ℂ (C π x).K) : Prop :=
  submoduleInProof_43 (Γ.contDiffAtEqFderiv_2.ackBound fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).oneLeFinrank 1 ((C p.1 x.1).analyticAtIdentity p.2 x.2)

def ComapDistinctCondition_2 (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  LamToNatCondition (Γ.comapDistinct W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def ComapDistinctCondition_3 (W : Γ.P → Type) (Q : ∀ π x, W π → PlaceImpl ℂ (C π x).K) : Prop :=
  SubmoduleAckBoundCondition_2 (Γ.comapDistinct W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : EtaleCoordinates}

abbrev Hom.expMemC (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → FieldAlgTopParData) : ∀ π, Γ'.X π → FieldAlgTopParData := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem submonoidEnd.pull (h : submonoidEnd Γ C) (ρ : Hom Γ' Γ) : submonoidEnd Γ' (ρ.expMemC C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.powDvdIdeal, fun _ _ => d _ _⟩, h.pull (ρ.ackBound _)⟩

theorem LamToNatCondition.pull {φ} (h : LamToNatCondition Γ C φ) (ρ : Hom Γ' Γ) : LamToNatCondition Γ' (ρ.expMemC C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.powDvdIdeal, fun _ _ => d _ _⟩, h.pull (ρ.contDiffAtEqFderiv_2.ackBound _)⟩

theorem SubmoduleAckBoundCondition_2.pull {Q} (h : SubmoduleAckBoundCondition_2 Γ C Q) (ρ : Hom Γ' Γ) : SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  submoduleInProof_43.pull h (ρ.contDiffAtEqFderiv_2.ackBound _)

theorem LamToNatCondition.congr {φ ψ} (h : LamToNatCondition Γ C φ) (e : ∀ π x, ψ π x = φ π x) : LamToNatCondition Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem ComapDistinctCondition_2.pull {W φ} (h : ComapDistinctCondition_2 Γ C W φ) (ρ : Hom Γ' Γ) :
    ComapDistinctCondition_2 Γ' (ρ.expMemC C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := LamToNatCondition.pull h (ρ.comapDistinct W)

theorem ComapDistinctCondition_3.pull {W Q} (h : ComapDistinctCondition_3 Γ C W Q) (ρ : Hom Γ' Γ) :
    ComapDistinctCondition_3 Γ' (ρ.expMemC C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := SubmoduleAckBoundCondition_2.pull h (ρ.comapDistinct W)

theorem ComapDistinctCondition_2.denumerableIdentity {W φ} (h : ComapDistinctCondition_2 Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    LamToNatCondition Γ' (ρ.expMemC C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := LamToNatCondition.pull h (ρ.toCardZModCondition j)

theorem ComapDistinctCondition_3.denumerableIdentity {W Q} (h : ComapDistinctCondition_3 Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := SubmoduleAckBoundCondition_2.pull h (ρ.toCardZModCondition j)

theorem ComapDistinctCondition_2.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), LamToNatCondition Γ' (ρ.expMemC C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : ComapDistinctCondition_2 Γ C W φ :=
  h _ (.comapDistinct_2 Γ W) fun p => p.2

theorem ComapDistinctCondition_3.intro {W : Γ.P → Type} {Q : ∀ π x, W π → PlaceImpl ℂ (C π x).K} (h : ∀ (Γ' : EtaleCoordinates) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), SubmoduleAckBoundCondition_2 Γ' (ρ.expMemC C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : ComapDistinctCondition_3 Γ C W Q :=
  h _ (.comapDistinct_2 Γ W) fun p => p.2

end Arithmetic.EffectiveFormImpl
