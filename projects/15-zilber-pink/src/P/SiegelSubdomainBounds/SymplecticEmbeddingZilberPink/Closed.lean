import Mathlib

set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.ColIdentityBallData

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (subMembershipSubalgebra : Set A → Prop)

def Closed (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def Subvariety (W : Set A) : Prop :=
  Closed X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed X 𝓕 Y → Closed X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chains (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, Subvariety X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (chains X 𝓕 W)
def defect (W : Set A) : ℤ := (sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def Optimal (V W : Set A) : Prop := Subvariety X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', Subvariety X 𝓕 W' → W ⊂ W' → W' ⊆ V → defect X 𝓕 subMembershipSubalgebra W < defect X 𝓕 subMembershipSubalgebra W'
def Atypical (S V W : Set A) : Prop :=
  ∃ T, subMembershipSubalgebra T ∧ T ⊆ S ∧ Maximal (fun Y => Subvariety X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def ClosedConditionCondition_2 : Prop := ∀ V, Subvariety X 𝓕 V → {W | Optimal X 𝓕 subMembershipSubalgebra V W}.Finite
def AtypFinite : Prop :=
  ∀ S V, subMembershipSubalgebra S → Subvariety X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, Atypical X 𝓕 subMembershipSubalgebra S V Q) ∧ ∀ W, Atypical X 𝓕 subMembershipSubalgebra S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def isGaloisLeFinrank (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def ZilberPinkHolds (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, Subvariety X 𝓕 (isGaloisLeFinrank R {p})) ∧ (∀ W, Closed X 𝓕 W → isGaloisLeFinrank R W = W) ∧
    (∀ S, subMembershipSubalgebra S → Subvariety X 𝓕 S) ∧ IsGreatest (chains X 𝓕 X) N ∧
    ∀ W, Subvariety X 𝓕 W → ∃ S, IsLeast {S | subMembershipSubalgebra S ∧ W ⊆ S} S) ∧
  ClosedConditionCondition_2 X 𝓕 subMembershipSubalgebra ∧ AtypFinite X 𝓕 subMembershipSubalgebra
end

end SubdomainZilberPink.ColIdentityBallData
