import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ProjectiveVarieties.Hodge

namespace hMap_51
variable {n : ℕ} {Z₀ Z Y₀ Y : submonoidInProof_2 n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (tagInProof_10 : EtaleCoordinates n Y₀.M) (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M) : EtaleCoordinates n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (tagInProof_10.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem mulIdentity_229 (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (tagInProof_10 : EtaleCoordinates n Y₀.M) (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M) (y : Y.M) :
    up Φ Ψ tagInProof_10 c₀ c y = c (Φ (c₀.symm (tagInProof_10 (Ψ.symm y)))) := rfl

theorem sourceIff (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (tagInProof_10 : EtaleCoordinates n Y₀.M) (c₀ : EtaleCoordinates n Z₀.M) (c : EtaleCoordinates n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ tagInProof_10 c₀ c).source ↔ Ψ.symm y ∈ tagInProof_10.source ∧ tagInProof_10 (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (tagInProof_10 (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem addIdentity_22 {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {tagInProof_10 : EtaleCoordinates n Y₀.M} {c₀ : EtaleCoordinates n Z₀.M} (c : EtaleCoordinates n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : mvPolynomialInProof_6 π₀ tagInProof_10 c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : mvPolynomialInProof_6 π (up Φ Ψ tagInProof_10 c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (sourceIff Φ Ψ tagInProof_10 c₀ c y).1 hy
  have e : Φ (c₀.symm (tagInProof_10 (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [mulIdentity_229, e]
  exact ⟨e ▸ h3, rfl⟩

end hMap_51

theorem hOClsMap : MvPolynomialEvalCondition_2 → ContinuousSurjectiveCondition → SubmonoidConditionSubmonoidCondition_2 → IsOpenCondition := by
  intro _ w2Impl submoduleInProof_20 n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h hO' => ⟨hO', fun x s hs => ?_, fun t => hm.cls _, fun _ mvPowerSeriesPderiv => absurd mvPowerSeriesPderiv (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (hO'.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.sourceInProof_4, fun t => L.differentiableAtGtTop _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.elimGt ⟨t.1, h t.2⟩ y v hq.1, fun _ mvPowerSeriesPderiv => absurd mvPowerSeriesPderiv (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ targetInProof evalEqFderiv hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (submoduleInProof_20 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (evalEqFderiv t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) targetInProof (hΨ t)).2.1 (hm.cls t),
    fun _ mvPowerSeriesPderiv => absurd mvPowerSeriesPderiv (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := w2Impl n a Z₀ Γ₀ Y₀ π₀ Ω₀ targetInProof
  obtain ⟨tagInProof_10, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (w2Impl n a (Z t) (Γ t) (Y t) (π t) (Ω t) (evalEqFderiv t t.2)).2.2.2.1 _ _ (hMap_51.addIdentity_22 (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' tagInProof_10.target →
      Ψ t (tagInProof_10.symm y) ∈ (hMap_51.up (Φ t) (Ψ t) tagInProof_10 c₀ (c t)).source ∧
        hMap_51.up (Φ t) (Ψ t) tagInProof_10 c₀ (c t) (Ψ t (tagInProof_10.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ tagInProof_10.target := hq.2
    rw [hMap_51.sourceIff, hMap_51.mulIdentity_229, (Ψ t).symm_apply_apply, tagInProof_10.right_inv hy]
    exact ⟨⟨tagInProof_10.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' tagInProof_10.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (hMap_51.up (Φ t) (Ψ t) tagInProof_10 c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' tagInProof_10.target, tagInProof_10, fun t => hMap_51.up (Φ t) (Ψ t) tagInProof_10 c₀ (c t), φ,
    ⟨L.isOpen.inter (tagInProof_10.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.sourceInProof_4, fun t => (l t).1 (L.differentiableAtGtTop t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ mvPowerSeriesPderiv => absurd mvPowerSeriesPderiv (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, tagInProof_10.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold pullToP
    rw [h2, (evalEqFderiv t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.elimGt t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold chartAtToP
    rw [h2, h3, Function.comp_apply, h1]

end ProjectiveVarieties.Hodge
