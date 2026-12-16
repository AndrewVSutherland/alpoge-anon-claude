module

public import P.ArtinLFunctions.BrauerInduction.NontrivialSubmoduleCondition

@[expose] public section

namespace ArtinLSeries

open scoped Classical

open Module


variable {G : Type*} [Group G] [Fintype G]

theorem subgroupConditionGt_2 : SubgroupCondition_5 (fun _ : G => (0 : ℂ)) :=
  ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, Empty.elim, fun g => by simp⟩

theorem SubgroupCondition_5.add {f f' : G → ℂ} (hf : SubgroupCondition_5 f) (hf' : SubgroupCondition_5 f') :
    SubgroupCondition_5 (fun g => f g + f' g) := by
  obtain ⟨ι, _, H, ψ, n, hn⟩ := hf
  obtain ⟨ι', _, H', ψ', n', hn'⟩ := hf'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim H H', fun i => match i with
    | .inl i => ψ i
    | .inr i => ψ' i, Sum.elim n n', fun g => ?_⟩
  show f g + f' g = _
  rw [Fintype.sum_sum_type, hn g, hn' g]
  rfl

theorem SubgroupCondition_5.castMatrix_2 (n : ℤ) {f : G → ℂ} (hf : SubgroupCondition_5 f) : SubgroupCondition_5 (fun g => (n : ℂ) * f g) := by
  obtain ⟨ι, _, H, ψ, m, hm⟩ := hf
  refine ⟨ι, inferInstance, H, ψ, fun i => n * m i, fun g => ?_⟩
  simp only [hm g, Finset.mul_sum, Int.cast_mul, mul_assoc]

theorem SubgroupCondition_5.subgroupConditionGtSum {ι : Type*} (s : Finset ι) (f : ι → G → ℂ)
    (hf : ∀ i ∈ s, SubgroupCondition_5 (f i)) : SubgroupCondition_5 (fun g => ∑ i ∈ s, f i g) := by
  induction s using Finset.induction_on with
  | empty => simpa using (subgroupConditionGt_2 (G := G))
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

theorem subgroupCondition_11 (H : Subgroup G) (ψ : H →* ℂˣ) : SubgroupCondition_5 (artinLSeries_3 H ψ) :=
  ⟨Unit, inferInstance, fun _ => H, fun _ => ψ, fun _ => 1, fun g => by simp⟩

theorem subgroupConditionGt_3 (ψ : G →* ℂˣ) : SubgroupCondition_5 (fun g => (ψ g : ℂ)) := by
  have hc : ∀ g x : G, ψ (x⁻¹ * g * x) = ψ g := fun g x => by
    rw [map_mul, map_mul, map_inv, mul_comm (ψ x)⁻¹ (ψ g), inv_mul_cancel_right]
  have h : ∀ g, artinLSeries_3 (⊤ : Subgroup G) (ψ.comp (⊤ : Subgroup G).subtype) g = ψ g := by
    intro g
    have hNeInProof : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [artinLSeries_3, subtypeToMonoidHom, hc, Nat.card_eq_fintype_card, hNeInProof]
  rw [show (fun g => (ψ g : ℂ)) = artinLSeries_3 ⊤ (ψ.comp (⊤ : Subgroup G).subtype) from
    funext fun g => (h g).symm]
  exact subgroupCondition_11 _ _

end ArtinLSeries
