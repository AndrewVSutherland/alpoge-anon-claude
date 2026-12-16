import P.MixedShimuraVarieties.MixedShimuraData.Datum

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura

variable {n : ℕ} (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def SubmoduleSubmoduleCondition_3 (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ hermitianDomain D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ ofRealIdentity_3 ℂ x ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (Fin n → ℚ))) ∧
    S = OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) {μ ∈ hermitianDomain D μ₀ | μ - μ₁ ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (Fin n → ℚ))}

def subringEqOver (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ hermitianDomain D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ existsSurjectiveMapRingHom D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (D.u : Set (Fin n → ℚ))}

def SubmoduleElimCondition_4 (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) {μ ∈ hermitianDomain D μ₀ | Sum.elim a μ ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def SubgroupPtsCondition : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ pts D → DimCondition D μ₀ Γ → ∀ a ∈ hermitianDomain D μ₀,
    OptimalSubvarieties.ZilberPinkHolds (hermitianDomain D μ₀) (forms D μ₀ Γ) (SubmoduleElimCondition_4 D μ₀ Γ a) (Eqv D Γ) (complexDimension D μ₀ - Module.finrank ℚ D.u)

def CardDimCondition : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ pts D → DimCondition D μ₀ Γ →
    ∀ V, OptimalSubvarieties.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Γ) V → {Q | Maximal (fun S => Special D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, Special D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => Special D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def SubgroupPtsCondition_4 : Prop :=
  ∀ (n : ℕ) (D : Datum n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ pts D → DimCondition D μ₀ Γ →
    ∀ V μ, OptimalSubvarieties.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Γ) V →
      (∀ F ∈ forms D μ₀ Γ, (∀ p ∈ V ∩ subringEqOver D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → SubmoduleSubmoduleCondition_3 D μ₀ Γ V

end MixedShimura
