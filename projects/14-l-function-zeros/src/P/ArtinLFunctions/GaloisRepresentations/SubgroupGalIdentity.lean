module

public import P.ArtinLFunctions.GaloisRepresentations.SubgroupGal

@[expose] public section

namespace ArtinLSeries.RestrictMapQTheory

variable {G : Type*} [Group G]

theorem submoduleBound_54 {H H' : Subgroup G} (h : H ≤ H') : submoduleInProof_209 H' ≤ submoduleInProof_209 H :=
  fun f hf x hx g => hf x (h hx) g

theorem submoduleIdentity_156 (H₁ H₂ : Subgroup G) :
    submoduleInProof_209 H₁ ⊓ submoduleInProof_209 H₂ = submoduleInProof_209 (H₁ ⊔ H₂) := by
  ext f
  rw [Submodule.mem_inf]
  constructor
  · rintro ⟨h₁, h₂⟩ h hh g
    let S : Subgroup G :=
      { carrier := {h | ∀ g, f (h * g) = f g}
        mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
        one_mem' := fun g => by rw [one_mul]
        inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
    have hS : H₁ ⊔ H₂ ≤ S := sup_le (fun x hx => h₁ x hx) (fun x hx => h₂ x hx)
    exact hS hh g
  · intro hf
    exact ⟨submoduleBound_54 le_sup_left hf, submoduleBound_54 le_sup_right hf⟩

theorem submoduleMembership_107 (H : Subgroup G) (g : G) : ∀ f ∈ submoduleInProof_209 H, representationInProof_2 g f ∈ submoduleInProof_209 H := by
  intro f hf h hh x
  show f (h * x * g) = f (x * g)
  rw [mul_assoc]
  exact hf h hh _

theorem fMemSubmodule_6 (H : Subgroup G) {f : G → ℂ} (hf : ∀ x, representationInProof_2 x f = f) :
    f ∈ submoduleInProof_209 H := by
  intro h _ g
  have h1 : f (g * (g⁻¹ * h * g)) = f g := congrFun (hf _) g
  simpa [mul_assoc] using h1

theorem algebraMapAlgebraMapApplyLe {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    subgroupGal L M ≤ subgroupGal K M := by
  intro σ hσ
  show ∀ x : K, σ (algebraMap K M x) = algebraMap K M x
  intro x
  rw [IsScalarTower.algebraMap_apply K L M]
  exact hσ _

theorem subgroupGalIdentity {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] (K : IntermediateField ℚ M₀) : subgroupGal K M = subgroupGal_2 K M := by
  ext σ
  exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩

end ArtinLSeries.RestrictMapQTheory
