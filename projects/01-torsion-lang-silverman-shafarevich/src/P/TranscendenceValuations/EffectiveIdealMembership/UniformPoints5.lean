import P.TranscendenceValuations.EffectiveIdealMembership.UniformCmpCondition

set_option autoImplicit false
namespace UniformPoints.PowersetMapsToTheory
open MvPolynomial IntermediateField Set

theorem subMembership {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : GenElimCondition σ k K) : GenElimCondition σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem aevalEqRange {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds.GeneralPosition.CutOutInWeight δ X) : UniformBounds.GeneralPosition.CutOutInWeight δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem mvPolynomialEqAdjoin {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : UniformPoints.DominatesImpl δ X) : UniformPoints.DominatesImpl (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, h6Impl⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, subMembership l h6Impl⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (h2 j).trans l
    · rw [Fin.append_right, totalDegree_zero]
      exact Nat.zero_le _
  · exact adjoin.mono _ _ _ (range_subset_iff.2 fun j => ⟨Fin.castAdd σ j, by simp only [Fin.append_left]⟩)
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact subset_adjoin _ _ ⟨j, rfl⟩
    · rw [Fin.append_right, map_zero, zero_div]
      exact IntermediateField.zero_mem _

theorem uniformPoints_10 : UniformPoints.UniformUniformBoundsCondition := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ elimConditionIff_2
  obtain ⟨G', computableInProof_144, comapIffValuation⟩ := elimConditionIff_2 c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', computableInProof_144, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (aevalEqRange l hX) (mvPolynomialEqAdjoin σ (bne σ k N hN X hX on))
  · obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := comapIffValuation k σ N hN t ht K hK X hX
    refine ⟨Z, z1Impl, z2Impl, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := powMemAddSubmonoid Y hY
    refine ⟨i, aevalEqRange l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, subMembership l' v⟩)
end UniformPoints.PowersetMapsToTheory
