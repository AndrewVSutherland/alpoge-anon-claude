import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion
import P.ShafarevichVarieties.HarmonicForms.CenterInvariant2

open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge

theorem strTopIdentityMap : ProjectiveVarietiesCondition_7 → GrpOverSubmoduleCondition → SubmoduleCompletionGrpOverCondition → SubmoduleCompletionGrpOverCondition_2 → CompletionFinrankCondition := by
  intro inlEqX subringEqMatrix str bindEqAdd S _ _ P hP r b ⟨hb, sp⟩
  obtain ⟨isNonarchimedeanFactorial, e, e', -, -, -, heightLeExp, -, -, -, -, -, -, -, -, ad, -⟩ := subringEqMatrix S P hP.1
  obtain ⟨s1, s2⟩ := str S P hP
  have topIdentity_2 := bindEqAdd S P hP
  have ddImpl : InrInlCondition_2 P.d P.d' := fun u v => by
    rw [e', LinearMap.add_apply, inner_add_right, ← isNonarchimedeanFactorial.kahlerInProof_2 u v, ← isNonarchimedeanFactorial.adj u v, ← inner_add_left]
    exact congrArg (⟪·, v⟫_ℂ) (LinearMap.congr_fun e u)
  have submoduleInProof_8 : ∀ y ∈ P.vanishingIdealIff, ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b) := fun y m i =>
    sp.ge (s2 y m _ (sp.le (Submodule.subset_span ⟨i, rfl⟩)))
  have mu := fun y (m : y ∈ P.vanishingIdealIff) => (ad y m).elim fun y' h => SubmoduleSpanCondition_5.mul hb (y := y) (y' := y') h.2.symm (submoduleInProof_8 y m) (submoduleInProof_8 y' h.1) (matrixInProof_100 b) fun _ => rfl
  have m1 : matrixInProof_100 b 1 = 1 := Matrix.ext fun i j => (congrArg (⟪b i, ·⟫_ℂ) (SubmoduleSpanCondition_5.completionEqU_2 (b j))).trans (orthonormal_iff_ite.1 hb i j)
  have subsetAdjoinInlMem : P.N ∈ P.vanishingIdealIff := Algebra.subset_adjoin (Or.inl rfl)
  have matrixInProof_89 : P.L ∈ P.vanishingIdealIff := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hSubsetAdjoinIdentity_3 : P.Λ ∈ P.vanishingIdealIff := Algebra.subset_adjoin (Or.inr (Or.inr rfl))
  have idealMvPolynomial_4 := (SubmoduleSpanCondition_5.starRingEndEqPadicAlgCl (matrixInProof_100 b) m1 (T := P.T) fun x => ((mu _ (add_mem subsetAdjoinInlMem (P.vanishingIdealIff.smul_mem (sub_mem matrixInProof_89 hSubsetAdjoinIdentity_3) _))).1 x).2).2
  have wt : ∀ X c, submoduleInProof_3 P.h X c → submoduleInProof_3 (matrixInProof_100 b P.h) (matrixInProof_100 b X) c := fun X c h => by
    unfold submoduleInProof_3 at h ⊢
    rw [← ((mu _ heightLeExp).1 X).1, ← ((mu _ heightLeExp).1 X).2, ← map_sub, h, map_smul]
  have st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧
      (Tendsto (fun j => P.endInProof_2 (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.endInProof_11 (s j)) atTop (𝓝 0)) ∧
        Tendsto (fun j => P.grpOver (s j)) atTop (𝓝 0) ∧ Tendsto (fun j => P.endInProof_8 (s j)) atTop (𝓝 0) := fun k m => by
    obtain ⟨s, h1, h2⟩ := (s1 k).1.1 (sp.le m)
    exact ⟨s, h1, ⟨h2 _ (by simp), h2 _ (by simp)⟩, h2 _ (by simp), h2 _ (by simp)⟩
  have mvPolynomialInProof_9 : ∀ X ∈ [(P.d, P.d'), (P.endInProof_2, P.endInProof_11), (P.grpOver, P.endInProof_8)], ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, NormedAddCommGroupInnerProductData.NegZeroBoxCondition X.2 a →
      ∃ s : ℕ → S, Tendsto (fun j => ((X.1 (s j) : S) : Completion S)) atTop (𝓝 a) := fun X m a measureInProof_2 p => by
    obtain ⟨u, -, s, -, h⟩ := topIdentity_2 a (sp ▸ measureInProof_2) X m p
    exact ⟨s, h⟩
  refine ⟨?_, m1, mu, fun x x' h => Matrix.ext fun i j => (SubmoduleSpanCondition_5.completionIdentity_6 h (b i) (b j)).symm.trans (inner_conj_symm _ _).symm, ?_, ?_,
    ⟨?_, wt _ _ hP.1.sl.hL, wt _ _ hP.1.sl.hΛ, ?_⟩, fun u => ?_, fun x β => SubmoduleSpanCondition_5.bound hb _ _ (SubmoduleSpanCondition_5.completionLeNorm x) β, ?_, fun s z t => ⟨SubmoduleSpanCondition_5.completionEqZero ddImpl ?_, SubmoduleSpanCondition_5.completionEqZero ddImpl.symm z⟩⟩
  · rw [← sp, finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]
  · exact (idealMvPolynomial_4 _).symm.trans ((congrArg (matrixInProof_100 b) hP.1.grImpl).trans (map_zero _))
  · exact (map_sum (matrixInProof_100 b) _ _).trans (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (idealMvPolynomial_4 _)))
  · rw [← ((mu _ matrixInProof_89).1 _).1, ← ((mu _ matrixInProof_89).1 _).2, ← map_sub, hP.1.sl.hMulEqH]
  · obtain ⟨n, hn⟩ := hP.1.sl.nil
    exact ⟨n, by rw [← (SubmoduleSpanCondition_5.starRingEndEqPadicAlgCl (matrixInProof_100 b) m1 fun x => ((mu _ hSubsetAdjoinIdentity_3).1 x).2).1, hn, map_zero]⟩
  · rw [← sp]
    exact ⟨(SubmoduleSpanCondition_5.size hb u).1, (SubmoduleSpanCondition_5.size hb u).2, SubmoduleSpanCondition_5.submoduleIff_40 u⟩
  · refine List.forall_mem_cons.2 ⟨SubmoduleSpanCondition_5.aevalIdentity_8 hb ddImpl (fun k m => (st k m).imp fun s h => ⟨h.1, ?_, ?_⟩) (mvPolynomialInProof_9 (P.d, P.d') (.head _)), List.forall_mem_cons.2
      ⟨SubmoduleSpanCondition_5.aevalIdentity_8 hb isNonarchimedeanFactorial.kahlerInProof_2 (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.1⟩) (mvPolynomialInProof_9 (P.endInProof_2, P.endInProof_11) (.tail _ (.head _))), List.forall_mem_singleton.2
        (SubmoduleSpanCondition_5.aevalIdentity_8 hb isNonarchimedeanFactorial.adj (fun k m => (st k m).imp fun s h => ⟨h.1, h.2.2⟩) (mvPolynomialInProof_9 (P.grpOver, P.endInProof_8) (.tail _ (.tail _ (.head _)))))⟩⟩
    · have := h.2.1.1.add h.2.2.1
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e _).symm
    · have := h.2.1.2.add h.2.2.2
      rw [add_zero] at this
      exact this.congr fun j => (LinearMap.congr_fun e' _).symm
  · have : P.σ s = (-1 : ℂ) ^ 0 • s := ((inlEqX _ P.n P.T).2.2.2 S SubmoduleSpanCondition_5.matrixZMod 0 s (Nat.zero_le _) (t.trans (by simp [existsIdealMvPolynomial]))).2
    show -(P.σ (P.d (P.σ s))) = 0
    rw [this, map_smul, z, smul_zero, map_zero, neg_zero]

end ProjectiveVarieties.Hodge
