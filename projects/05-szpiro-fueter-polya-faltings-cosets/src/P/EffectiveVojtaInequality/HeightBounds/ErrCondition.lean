import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities
import P.EffectiveVojtaInequality.HeightBounds.Aeval

noncomputable section
namespace Arithmetic.TangentFormHeights
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module V V.valuationInProof V.valuationInProof.FramesImpl

theorem errCondition_4 : ErrCondition_6 := by
  intro 𝒟 err hFV S lead M ε hε
  classical
  obtain ⟨G₀, hG₀⟩ := hFV M.P
    {k : S.Frame // (∀ i, imLmEqReLm M k i ≠ 0) ∧ M.P.matrixDet (imLmEqReLm M k) ≠ 0} (fun k => imLmEqReLm M k.1)
    (fun k => k.2.1) (fun k => k.2.2) ε hε
  refine ⟨G₀ ∪ Finset.univ.image (fun l => (M.X l)⁻¹) ∪
    Finset.univ.image (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aevalEqPolynomial p.1 (M.X p.2)) ∪
    Finset.univ.image (fun p : S.Frame × Fin M.P.n => (imLmEqReLm M p.1 p.2)⁻¹), fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d hd
  refine ⟨C, ?_⟩
  intro F _ _ hHcoordEachIdentity x v z hx _ hG hq hX a b ha hb
  have hXv : ∀ l, FramesCondition z (M.X l) (x l) := hX
  have hinv : ∀ l, (M.X l)⁻¹ ∈ z.A := fun l => hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))))
  have hValuationIff_2 : ∀ j l, M.P.aevalEqPolynomial j (M.X l) ∈ z.A := fun j l => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun p : Fin M.P.n × (S.σ ⊕ S.ν) => M.P.aevalEqPolynomial p.1 (M.X p.2)) (Finset.mem_univ (j, l)))))
  have hUinv : ∀ k i, (imLmEqReLm M k i)⁻¹ ∈ z.A := fun k i => hG _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun p : S.Frame × Fin M.P.n => (imLmEqReLm M p.1 p.2)⁻¹) (Finset.mem_univ (k, i))))
  have hderImpl : ∀ j l, FramesCondition z (M.P.aevalEqPolynomial j (M.X l)) (v (M.free j).1 l) := by
    intro j
    have hw : (fun l => z.φ ⟨_, hValuationIff_2 j l⟩) = v (M.free j).1 := by
      refine inlIdentity_27 S hx _ _ (fun t => ?_) (fun i => ?_)
      · have e := M.dual j t
        by_cases h : (M.free j).1 = t
        · rw [if_pos h] at e
          have e' : (⟨_, hValuationIff_2 j (.inl t)⟩ : z.A) = 1 := Subtype.ext e
          simp only [e', map_one, if_pos h]
        · rw [if_neg h] at e
          have e' : (⟨_, hValuationIff_2 j (.inl t)⟩ : z.A) = 0 := Subtype.ext e
          simp only [e', map_zero, if_neg h]
      · have hvImpl := FramesCondition.mprInProof Finset.univ fun l =>
          (FramesCondition.aeval hXv (pderiv l (S.ρ i))).mul (FramesCondition.totalDegreeEqC (z := z) ⟨_, hValuationIff_2 j l⟩)
        rw [← mvPolynomialIdentity_9, M.zero i, map_zero] at hvImpl
        rw [← hvImpl.aEqZero]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    exact fun l => ⟨hValuationIff_2 j l, congrFun hw l⟩
  have hU : ∀ k i, FramesCondition z (imLmEqReLm M k i) (S.inlInProof_8 lead x k (M.free i)) := by
    intro k i
    simp only [imLmEqReLm, System.inlInProof_8, div_eq_mul_inv]
    exact ((hXv _).mul ((hXv _).fderivIdentity (hinv _))).add (FramesCondition.natCast _)
  have hJImpl : ∀ k, FramesCondition z (M.P.matrixDet (imLmEqReLm M k)) (S.matrixLead lead x v k) := by
    intro k
    have h := FramesCondition.det (z := z) (M := Matrix.of fun i j => M.P.aevalEqPolynomial j (imLmEqReLm M k i) / imLmEqReLm M k i)
      fun i j => huDivEqMulInv (M.P.aevalEqPolynomial j) (k.2.2 (M.free i) : ℕ) (hXv _) (hXv _) (hinv _) (hderImpl j _)
        (hderImpl j _) (hUinv k i)
    refine h.yInProof ?_
    rw [System.matrixLead, ← Matrix.det_submatrix_equiv_self M.free, ← Matrix.det_transpose]
    rfl
  have hLeadDistinct : ∀ k, (S.matrixLead lead x v k ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x k t ≠ 0) →
      (∀ i, imLmEqReLm M k i ≠ 0) ∧ M.P.matrixDet (imLmEqReLm M k) ≠ 0 := by
    rintro k ⟨hj, hu⟩
    refine ⟨fun i h0 => hu (M.free i) ?_, fun h0 => hj ?_⟩
    · have h := hU k i
      rw [h0] at h
      exact h.aEqZero
    · have h := hJImpl k
      rw [h0] at h
      exact h.aEqZero
  have key := hC F hHcoordEachIdentity z (fun g hg => hG g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ hg)))) hq (fun w => ⟨a w, hLeadDistinct _ (ha w)⟩) (fun w => ⟨b w, hLeadDistinct _ (hb w)⟩)
  refine le_trans (le_of_eq ?_) key
  unfold infinitePlaceMult
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · exact Finset.sum_congr rfl fun w _ => by dsimp only; rw [(hJImpl (a w)).aevalEqC]
  · refine finsum_congr fun w => ?_
    dsimp only
    have hiff : (∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1) ↔ ∃ i, w (z.val (imLmEqReLm M (b w) i)) ≠ 1 := by
      have hvImpl : ∀ i, z.val (imLmEqReLm M (b w) i) = S.inlInProof_8 lead x (b w) (M.free i) := fun i => (hU (b w) i).aevalEqC
      simp only [hvImpl]
      exact ⟨fun ⟨t, h⟩ => ⟨M.free.symm t, by simpa using h⟩, fun ⟨i, h⟩ => ⟨_, h⟩⟩
    rw [(hJImpl (b w)).aevalEqC]
    by_cases h : ∃ t, w (S.inlInProof_8 lead x (b w) t) ≠ 1
    · rw [if_pos h, if_pos (hiff.1 h)]
    · rw [if_neg h, if_neg (mt hiff.2 h)]

end Arithmetic.TangentFormHeights
