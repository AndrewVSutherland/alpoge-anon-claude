module
public import P.DiophantineApplications.RationalDistanceHeights.LiftCondition

@[expose] public section

namespace Corollaries.EffectiveNumberFieldBounds

open Complex HeightOneSpectrumIsDedekindDomainTheory

private theorem distConditionIff {α β : Type} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (e : α ≃ᵢ β) {g : ℕ} {p q : α} : RationalDistHeightLE g (e p) (e q) ↔ RationalDistHeightLE g p q := by
  simp only [RationalDistHeightLE, e.dist_eq]

private theorem hbaseInjective {α β : Type} [PseudoMetricSpace α]
    [PseudoMetricSpace β] (e : α ≃ᵢ β) {n g b : ℕ} {S Γ : Set β}
    (h : InjectiveRangeCondition_6 n g b (e ⁻¹' S) (e ⁻¹' Γ)) : InjectiveRangeCondition_6 n g b S Γ := by
  rintro u w ⟨hu, hPMemS, hugImpl⟩ hw hwS hwu z hz i
  have hbase : IsAnchorFamily g (e ⁻¹' S ∩ e ⁻¹' Γ) (e.symm ∘ u) :=
    ⟨e.symm.injective.comp hu, fun i ↦ by simpa using hPMemS i,
      fun i j ↦ by simpa [distConditionIff] using (distConditionIff e.symm).2 (hugImpl i j)⟩
  have valuationAlgebraMap_5 : AnchorDistHeightLE g (Set.range (e.symm ∘ w)) (e.symm ∘ u) := by
    rintro _ ⟨j, rfl⟩ i
    exact (distConditionIff e.symm).2 (hwu (w j) ⟨j, rfl⟩ i)
  have key := h (e.symm ∘ u) (e.symm ∘ w) hbase (e.symm.injective.comp hw)
    (fun j ↦ by simpa using hwS j) valuationAlgebraMap_5 (e.symm z) (by simpa using hz) i
  simpa using (distConditionIff e.symm).1 key

theorem euclideanSpaceOrthonormalBasisOneI : CorollariesCondition_459 := by
  intro G
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr.toIsometryEquiv
  have hS {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsRationalDistanceSet S) :
      CorollariesCondition_6 (e ⁻¹' S) := by
    intro z hz w hw
    obtain ⟨t, ht⟩ := hS _ hz _ hw
    exact ⟨t, by rw [← dist_eq_norm, ← e.dist_eq, ht]⟩
  refine ⟨fun hL g S hRS a b c hab ↦ ?_, fun hC g S hRS c r hr ↦ ?_⟩
  · have hLogBound_36 : e ⁻¹' affineLine a b c = corollariesInProof_33 a b c := by
      ext z
      simp [affineLine, corollariesInProof_33, e]
    exact hbaseInjective e (hLogBound_36 ▸ hL g _ (hS hRS) a b c hab)
  · have hMetricIdentity_6 : e ⁻¹' Metric.sphere c r = Metric.sphere (e.symm c) r := by
      ext z
      rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← e.dist_eq,
        e.apply_symm_apply]
    exact hbaseInjective e (hMetricIdentity_6 ▸ hC g _ (hS hRS) (e.symm c) r hr)

end Corollaries.EffectiveNumberFieldBounds
