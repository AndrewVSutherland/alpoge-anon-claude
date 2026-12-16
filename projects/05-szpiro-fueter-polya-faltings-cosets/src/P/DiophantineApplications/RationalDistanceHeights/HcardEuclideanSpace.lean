module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open Complex HeightOneSpectrumIsDedekindDomainTheory

private def euclideanSpace_6 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem euclideanSpace_5 {Γ : Set ℂ} (h : MetricSphereCondition Γ) :
    IsLineOrCircle (euclideanSpace_6 ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [affineLine, corollariesInProof_33, euclideanSpace_6]
  · refine Or.inr ⟨euclideanSpace_6.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← euclideanSpace_6.dist_map,
      euclideanSpace_6.apply_symm_apply]

private theorem memImageOfMemCompApply {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : AnchorDistHeightLE b (euclideanSpace_6 '' T) (euclideanSpace_6 ∘ p)) : AnchorDistHeightLE b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, euclideanSpace_6.dist_map] at hd⟩

private theorem collinearInProof {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, hvImpl⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := hvImpl p hp
  exact ⟨r, by simp⟩

private theorem euclideanSpaceCollinear {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : IsAnchoredDistanceSet g S p) :
    CorollariesCondition_6 (euclideanSpace_6 '' S) ∧
      IsAnchorFamily g (euclideanSpace_6 '' S) (euclideanSpace_6 ∘ p) ∧
      ¬ Collinear ℝ {(euclideanSpace_6 ∘ p) 0, (euclideanSpace_6 ∘ p) 1, (euclideanSpace_6 ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨euclideanSpace_6.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, euclideanSpace_6.dist_map, hd]⟩
  · have := collinearInProof euclideanSpace_6.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem inlInr_87 : CollinearConditionCondition := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := euclideanSpaceCollinear h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (memImageOfMemCompApply hN)
    · refine Or.inr ⟨_, euclideanSpace_5 hΓ, ⟨e, fun k ↦ he k⟩, memImageOfMemCompApply ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, hMInProof_3⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, hMInProof_3⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := euclideanSpaceCollinear h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, euclideanSpace_5 hΓ, ?_⟩
      rw [← euclideanSpace_6.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, hMInProof_3⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, hMInProof_3⟩
    · exact Or.inr (memImageOfMemCompApply hN)

theorem hcardEuclideanSpace : CorollariesCondition_434 := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := euclideanSpaceCollinear h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : euclideanSpace_6 '' (S \ euclideanSpace_6 ⁻¹' Γ) ⊆ euclideanSpace_6 '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, hMInProof_3⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, hMInProof_3⟩
    refine Or.inl ⟨_, euclideanSpace_5 hΓ, ?_, memImageOfMemCompApply fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← euclideanSpace_6.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (memImageOfMemCompApply hN)

end Corollaries.EffectiveNumberFieldBounds
