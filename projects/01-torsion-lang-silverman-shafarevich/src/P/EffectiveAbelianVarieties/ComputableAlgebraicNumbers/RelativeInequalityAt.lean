import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Valid
import P.EffectiveAbelianVarieties.ComputableAlgebraicNumbers.Reindex

namespace ComputableAlgebraicNumbers

open ComputableAlgebraicNumbers.K MvPolynomial

abbrev subringInProof_16 : Type := integralClosure ℤ AlgebraicNumbers

def ComputableCondition_4 {α β : Type} [Primcodable α] (d : α → β) (P : β → Prop) : Prop :=
  ∃ T : α → Prop, REPred T ∧ (∃ a, T a) ∧ ∀ a, T a → P (d a)

section
variable {α β : Type} [Primcodable α] {d : α → β} {P Q : β → Prop}

theorem ComputableCondition_4.matrixAckMembership (h : ComputableCondition_4 d P) : ∃ b, P b :=
  let ⟨_, _, ⟨a, h₁⟩, h₂⟩ := h
  ⟨d a, h₂ a h₁⟩

theorem ComputableCondition_4.mono (h : ComputableCondition_4 d P) (k : ∀ b, P b → Q b) : ComputableCondition_4 d Q :=
  let ⟨T, h₁, h₂, h₃⟩ := h
  ⟨T, h₁, h₂, fun a t => k _ (h₃ a t)⟩

theorem ComputableCondition_4.existsEncArr (h : REPred fun a => P (d a)) (k : ∃ a, P (d a)) : ComputableCondition_4 d P :=
  ⟨_, h, k, fun _ => id⟩

theorem ComputableCondition_4.val (a : α) (h : P (d a)) : ComputableCondition_4 d P :=
  ⟨(· = a), (affineHeightIdeal.computablePredIdentity Computable.id (Computable.const a)).to_re, ⟨a, rfl⟩, fun _ e => e ▸ h⟩

end

variable [Primcodable AlgebraicNumbers]

class AlgebraicNumbersSurjSurjectiveClass (R : Type) [CommRing R] [Algebra R AlgebraicNumbers] where
  supportEqUpdate : ℕ → R
  surj : Function.Surjective supportEqUpdate
  comp : Computable fun n => algebraMap R AlgebraicNumbers (supportEqUpdate n)
  inj : Function.Injective (algebraMap R AlgebraicNumbers)

export AlgebraicNumbersSurjSurjectiveClass (supportEqUpdate)

noncomputable instance : AlgebraicNumbersSurjSurjectiveClass AlgebraicNumbers where
  supportEqUpdate n := (Encodable.decode n).getD 0
  surj x := ⟨Encodable.encode x, by simp⟩
  comp := Computable.option_getD Computable.decode (Computable.const 0)
  inj := fun _ _ h => h

variable {R : Type} [CommRing R] [Algebra R AlgebraicNumbers] [AlgebraicNumbersSurjSurjectiveClass R]

def powLeDist_2 {Ω : Type} [Field Ω] (e : R →+* Ω) (v : ℕ → Ω) (i : ℕ) : Ω :=
  if i % 2 = 0 then v (i / 2) else e (supportEqUpdate (i / 2))

section
variable {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] (e : ∀ i, R →+* Ω i) {A ι : Type}
  [Primcodable A]

def subringInProof_7 (F : A → ∀ i, (ℕ → Ω i) → Ω i) : Prop :=
  ∃ t : A → VarNatNegPairCases, Computable (fun a => (t a).encodeBound_2) ∧ ∀ a i v, F a i v = (t a).eval (powLeDist_2 (e i) v)

def frameInProof (P : A → ∀ i, (ℕ → Ω i) → Prop) : Prop :=
  ∃ φ : A → BaseIntNotPairCases, Computable (fun a => (φ a).encodeBound_2) ∧
    ∀ a i v, P a i v ↔ (φ a).ValuationConditionConjCondition ∅ ∅ (powLeDist_2 (e i) v)

def matrixInProof_24 (F : A → ∀ i, (ι → Ω i) → Ω i) : Prop :=
  ∀ n : ι → ℕ, subringInProof_7 e fun a i v => F a i fun k => v (n k)

def IsHomogeneousCondition (P : A → ∀ i, (ι → Ω i) → Prop) : Prop :=
  ∀ n : ι → ℕ, frameInProof e fun a i v => P a i fun k => v (n k)

end

abbrev SingletonEmbeddingFamily {Ω : Type} [Field Ω] (e : R →+* Ω) : ∀ _ : PUnit.{2}, R →+* Ω := fun _ => e

abbrev commuteInProof {Ω ι : Type} [Field Ω] (e : R →+* Ω) (Z : (ι → Ω) → Prop) : Prop :=
  IsHomogeneousCondition (Ω := fun _ => Ω) (SingletonEmbeddingFamily e) fun (_ : Unit) _ x => Z x

variable (R) in
structure subringMvPolynomial_2 : Type 1 where
  Ω : Type
  [detIdentity_2 : Field Ω]
  [cl : IsAlgClosed Ω]
  e : R →+* Ω

attribute [instance] subringMvPolynomial_2.detIdentity_2 subringMvPolynomial_2.cl

abbrev idealInProof_3 : Type := List (List ℕ × ℕ)

variable (R) (σ : Type) [Fintype σ]

noncomputable def inrGt_3 (k : ℕ) : MvPolynomial σ R :=
  if h : k < Fintype.card σ then X ((Fintype.equivFin σ).symm ⟨k, h⟩) else 1

noncomputable def mNePolynomial (m : idealInProof_3) : MvPolynomial σ R :=
  (m.map fun t => C (supportEqUpdate t.2) * (t.1.map (inrGt_3 R σ)).prod).sum

open Classical in
noncomputable def aMembership_13 (L : List idealInProof_3) : Finset (MvPolynomial σ R) := (L.map (mNePolynomial R σ)).toFinset

variable {R σ}

def CoeffSupportCondition {A : Type} [Primcodable A] (S : A → Finset (MvPolynomial σ R)) : Prop :=
  ∃ L : A → List idealInProof_3, Computable L ∧ ∀ a, S a = aMembership_13 R σ (L a)

end ComputableAlgebraicNumbers
