import P.EffectiveHeightBounds.SkolemAndPositivity.ClassDichotomyEffectivePositivity

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem iMemDominantIndices {i : Fin s}
    (hi : β i = (dominantModulus β : ℂ)) : i ∈ dominantIndices β := by
  have hρ : 0 ≤ dominantModulus β := NNReal.coe_nonneg _
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  rw [hi, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

theorem starRingEndDistinct (hinj : Function.Injective β)
    (hq : ArithmeticRothCondition β) {i₀ i : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (hi : i ∈ dominantIndices β) (hNeInProof : i ≠ i₀) : starRingEnd ℂ (β i) ≠ β i := by
  intro h
  have hρ : (dominantModulus β : ℂ) ≠ 0 := hi₀ ▸ hq.1 i₀
  have hnorm : ‖β i‖ = dominantModulus β := (Finset.mem_filter.1 hi).2
  have kInProof : 0 ≤ dominantModulus β := hnorm ▸ norm_nonneg _
  have himImpl : (β i).im = 0 := by
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hx : β i = ((β i).re : ℂ) := Complex.ext (by simp) (by simp [himImpl])
  rw [hx, Complex.norm_real, Real.norm_eq_abs] at hnorm
  rcases (abs_eq kInProof).1 hnorm with h1 | h1
  · exact hNeInProof (hinj (by rw [hx, hi₀, h1]))
  · refine hq.2 i i₀ hNeInProof 2 two_pos ?_
    rw [hx, hi₀, h1, Complex.ofReal_neg, neg_div, div_self hρ]
    norm_num

theorem dominantDegreeLeDominantCount (hinj : Function.Injective β)
    (hq : ArithmeticRothCondition β)
    (hclImpl : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (starRingEndInProof_7 : (Q i₀).natDegree = dominantDegree β Q) (hj : j ∈ dominantIndices β)
    (hMulLeAdd : β j ≠ (dominantModulus β : ℂ)) (starRingEndInProof_8 : (Q j).natDegree = dominantDegree β Q) :
    3 * dominantDegree β Q + 3 ≤ dominantCount β Q ∧
      Even (dominantCount β Q - (dominantDegree β Q + 1)) := by
  classical
  choose g hg using hclImpl
  set T := (dominantIndices β).erase i₀
  have hdegImpl : ∀ i, (Q (g i)).natDegree = (Q i).natDegree := fun i => by
    rw [(hg i).2]
    exact natDegree_map_eq_of_injective (starRingEnd ℂ).injective _
  have hgg : ∀ i, g (g i) = i := fun i => hinj (by rw [(hg _).1, (hg i).1]; simp)
  have hmem : ∀ i ∈ T, g i ∈ T := by
    intro i hi
    obtain ⟨hNeInProof, hidImpl⟩ := Finset.mem_erase.1 hi
    refine Finset.mem_erase.2 ⟨fun h => hNeInProof (hinj ?_), ?_⟩
    · have h1 : starRingEnd ℂ (β i) = β i₀ := by rw [← (hg i).1, h]
      have h2 := congrArg (starRingEnd ℂ) h1
      rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
      rw [h2, hi₀]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [(hg i).1, Complex.norm_conj]
      exact (Finset.mem_filter.1 hidImpl).2
  have hfix : ∀ i ∈ T, g i ≠ i := by
    intro i hi h
    obtain ⟨hNeInProof, hidImpl⟩ := Finset.mem_erase.1 hi
    exact starRingEndDistinct hinj hq hi₀ hidImpl hNeInProof (by rw [← (hg i).1, h])
  have hDominantIndicesIdentity : i₀ ∈ dominantIndices β := iMemDominantIndices hi₀
  have hsplit : dominantCount β Q = ((Q i₀).natDegree + 1) + ∑ i ∈ T, ((Q i).natDegree + 1) :=
    (Finset.add_sum_erase _ _ hDominantIndicesIdentity).symm
  have hjT : j ∈ T := Finset.mem_erase.2 ⟨fun h => hMulLeAdd (h ▸ hi₀), hj⟩
  have pairInProof_27 : 2 * (dominantDegree β Q + 1) ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := by
    have hsub : ({j, g j} : Finset (Fin s)) ⊆ T := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact hjT
      · rw [Finset.mem_singleton.1 hi]; exact hmem j hjT
    calc 2 * (dominantDegree β Q + 1)
        = ∑ i ∈ ({j, g j} : Finset (Fin s)), ((Q i).natDegree + 1) := by
          rw [Finset.sum_pair (hfix j hjT).symm, hdegImpl, starRingEndInProof_8]; ring
      _ ≤ ∑ i ∈ T, ((Q i).natDegree + 1) := Finset.sum_le_sum_of_subset hsub
  have heven : Even (∑ i ∈ T, ((Q i).natDegree + 1)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, Nat.cast_sum]
    refine Finset.sum_involution (fun i _ => g i) (fun i _ => ?_) (fun i hi _ => hfix i hi)
      (fun i hi => hmem i hi) (fun i _ => hgg i)
    rw [hdegImpl]
    exact CharTwo.add_self_eq_zero _
  rw [hsplit, starRingEndInProof_7]
  refine ⟨by omega, ?_⟩
  rwa [Nat.add_sub_cancel_left]

theorem hformObt : ArithmeticRothCondition_36 := by
  intro hcan oneLeExpExp pairInProof_27 k H a u hrec r hr s β Q hform hs hst hLdNonneg
  obtain ⟨-, hq, hclImpl⟩ := hcan k H a u hrec r hr s β Q hform
  obtain ⟨i₀, hi₀, starRingEndInProof_7⟩ := oneLeExpExp k H a u hrec r hr s β Q hform hs hLdNonneg
  obtain ⟨he, j, hj, hMulLeAdd, starRingEndInProof_8⟩ := pairInProof_27 k H a u hrec r hr s β Q hform hs hst hLdNonneg
  obtain ⟨hgeImpl, t, ht⟩ :=
    dominantDegreeLeDominantCount hform.1 hq hclImpl hi₀ starRingEndInProof_7 hj hMulLeAdd starRingEndInProof_8
  omega

end Arithmetic.Roth.Positivity
