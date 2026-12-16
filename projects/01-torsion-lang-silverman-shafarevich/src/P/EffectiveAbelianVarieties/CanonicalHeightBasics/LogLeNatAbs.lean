import P.EffectiveAbelianVarieties.CanonicalHeightBasics.CutOutInWeight
import P.EffectiveAbelianVarieties.CanonicalHeightBasics.Top
set_option autoImplicit false

theorem CanonicalHeights.P.logLeNatAbs (he : CanonicalHeights.supportMonomial_2) : CanonicalHeights.LogCondition_5 := by
  intro ι κ μ _ _ _ x y z Δ a b C hAevalGt hy hz C0 h
  obtain ⟨F, _, hF⟩ := CanonicalHeights.P.submoduleInProof_23.detIdentity_2 (insert Δ (Set.range x ∪ Set.range y ∪ Set.range z))
    ((((Set.finite_range x).union (Set.finite_range y)).union (Set.finite_range z)).insert Δ)
  obtain ⟨x, rfl⟩ : ∃ x' : ι → F, x = algebraMap F CanonicalHeights.Q ∘ x' := ⟨fun i => ⟨x i, hF _ (Or.inr (Or.inl (Or.inl ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : κ → F, y = algebraMap F CanonicalHeights.Q ∘ y' := ⟨fun i => ⟨y i, hF _ (Or.inr (Or.inl (Or.inr ⟨i, rfl⟩)))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : μ → F, z = algebraMap F CanonicalHeights.Q ∘ z' := ⟨fun i => ⟨z i, hF _ (Or.inr (Or.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨Δ, rfl⟩ : ∃ d : F, Δ = algebraMap F CanonicalHeights.Q d := ⟨⟨Δ, hF _ (Or.inl rfl)⟩, rfl⟩
  rw [he ι F _ x, he κ F _ y, he μ F _ z]
  exact CanonicalHeights.P.submoduleInProof_23.rangeEqIdeal (L := CanonicalHeights.Q) x a b C (fun e => hAevalGt (by rw [e, map_zero])) (fun e => hy (by rw [e]; exact funext fun _ => map_zero _))
    (fun e => hz (by rw [e]; exact funext fun _ => map_zero _)) C0 h
