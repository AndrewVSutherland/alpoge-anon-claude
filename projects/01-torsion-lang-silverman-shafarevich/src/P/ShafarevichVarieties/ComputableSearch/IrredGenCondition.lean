import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableSearch.MvPolynomialIffEval

set_option autoImplicit false
noncomputable section

open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.E.NiceSpanSubsetSpanTheory
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → AddSubmonoidSubmoduleCarrier N k} {G' : J' → AddSubmonoidSubmoduleCarrier N k}
omit [Fintype J] [Fintype J'] in
theorem genBound (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (AddSubmonoidSubmoduleCarrier N k) _ (e (Submodule.subset_span hf))
theorem existsSubmoduleSubalgebra (o : CramerGeneratesSolutionsGlobalData) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : GenInrBoundCondition n d a b G) : GenInrBoundCondition n d a b G' := by
  have g : gen G' = gen G := le_antisymm (genBound e.le) (genBound e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end ProjectiveVarieties.E.NiceSpanSubsetSpanTheory

namespace ProjectiveVarieties.E
open NiceSpanSubsetSpanTheory
theorem irredGenCondition_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → IrredImpl → GenElimCondition → ProjectiveVarietiesCondition_6 → GenIsHomogeneousCondition → GenCondition → IsHomogeneousCondition_2 := by
  intro o _ vanishingIdealEqIdeal subMembership subringCarrier_2 subMembership_55 subMembership_54 s N n d a b G hG
  obtain ⟨p1, p2, p3Impl, primrecGtPair, -⟩ := o.inrGt_2 s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (valueEqZero_11 d (inrGt_2 G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 p3Impl)
  have eq : inrGt_2 G ≠ 0 → Submodule.span ℂ (Set.range (valueEqZero_11 d (inrGt_2 G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (primrecGtPair α j)))
  have matrixInProof_8 := (o.aevalInProof s N ℂ (inrGt_2 G)).2.2.2.2.2.2.1
  constructor
  · intro aMemIntermediateField e
    obtain ⟨⟨-, smImpl, e₀, γ, cn⟩, nm⟩ := existsSubmoduleSubalgebra o (eq aMemIntermediateField.ne).symm hG aMemIntermediateField.nice
    have minpolyIdentity := vanishingIdealEqIdeal s N n d a b ℂ _ aMemIntermediateField
    rw [colLeSpan, le_antisymm (genBound le) (genBound (eq aMemIntermediateField.ne).ge)] at minpolyIdentity
    obtain ⟨x, hx⟩ : ∃ x, subringInProof_3 (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 aMemIntermediateField.ne
      have := (Finset.mem_filter.1 (aMemIntermediateField.valueEqZero_17 hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne aMemIntermediateField.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨aMemIntermediateField.pos, nN⟩, hG, fun Y z => ?_, (subringCarrier_2 N d ℂ _ G hG _).1 smImpl e, (subMembership_55 N d ℂ _ G hG _ smImpl).2 nm e,
      fun h => (subMembership_54 N d ℂ _ G hG n a b e nN smImpl).2 (subMembership N n d a b ℂ _ G hG minpolyIdentity e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := aMemIntermediateField.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (matrixInProof_8 Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : inrGt_2 G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [instMulActionInProof])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have smImpl := (subringCarrier_2 N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (elimInProof_7 (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.hYEqZero N ℂ _ ℂ (elimInProof_7 (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (elimInProof_7 (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := smImpl K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (subMembership_54 N d ℂ _ G hG n a b e nN smImpl).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, q1Impl, q2Impl⟩ := ((o.gen N ℂ _ (elimInProof_7 (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(q1Impl j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, q2Impl⟩)
    refine ⟨d0, ne, p1, p2, ?_, existsSubmoduleSubalgebra o (eq ne) (((o.valueEqZero_11 s N d).2 ℂ _ p1).1) ⟨⟨hG, smImpl, e, cn⟩, (subMembership_55 N d ℂ _ G hG _ smImpl).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine mvPolynomialIffEval (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (inrGt_2 G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (matrixInProof_8 _ (fun _ => α) r).trans (hy α))) r.1) r.2
end ProjectiveVarieties.E
