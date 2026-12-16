module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCurvesCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ι : Type} [Fintype ι]

theorem CorollariesCurvesCondition_5.natDegreeLeD_8
    (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hcard : Fintype.card ι = finrank k⟮t⟯ K) {ω : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω)
    (c : ι → k[X]) {D : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (c l) * ω l) * t⁻¹ ^ D))
    (l : ι) (hl : c l ≠ 0) : (c l).natDegree + isIntegralAdjoin_3 k t (ω l) ≤ D := by
  classical
  have ht0Impl := valueNeZero_28 ht
  have hω := hminImpl.1
  obtain ⟨d, hd⟩ : ∃ d : ι → ℕ, d = fun l => isIntegralAdjoin_3 k t (ω l) := ⟨_, rfl⟩
  have hdl : ∀ l, isIntegralAdjoin_3 k t (ω l) = d l := fun l => by rw [hd]
  rw [hdl]
  by_contra hcon
  push Not at hcon
  let T := univ.filter fun l => c l ≠ 0
  obtain ⟨M, hMdefImpl⟩ : ∃ M, M = T.sup fun l => (c l).natDegree + d l := ⟨_, rfl⟩
  have hLogBound_42 : l ∈ T := mem_filter.2 ⟨mem_univ l, hl⟩
  have hM : ∀ l ∈ T, (c l).natDegree + d l ≤ M := fun l hl => by
    rw [hMdefImpl]
    exact le_sup (f := fun l => (c l).natDegree + d l) hl
  have hclosedInProof_2 : D < M := lt_of_lt_of_le hcon (hM l hLogBound_42)
  obtain ⟨l1, hExistsMemEqSupNatDegree, hExistsMemEqSupNatDegree_2⟩ := exists_mem_eq_sup T ⟨l, hLogBound_42⟩ fun l => (c l).natDegree + d l
  let S := T.filter fun l => (c l).natDegree + d l = M
  have hMemFilterIdentity_19 : l1 ∈ S := mem_filter.2 ⟨hExistsMemEqSupNatDegree, (hMdefImpl.trans hExistsMemEqSupNatDegree_2).symm⟩
  obtain ⟨analyticAtInProof, hAnalyticAtRange, hAnalyticAtExistsMaxImage⟩ := S.exists_max_image d ⟨l1, hMemFilterIdentity_19⟩
  have hS : ∀ l ∈ S, c l ≠ 0 ∧ (c l).natDegree + d l = M := fun l hl => by
    simp only [S, T, mem_filter] at hl
    exact ⟨hl.1.2, hl.2⟩
  let lc : ι → k := fun l => (c l).leadingCoeff
  let g : K := ∑ l, if l ∈ S then algebraMap k K (lc l) * t ^ (M - d l) * ω l else 0
  let r : ι → k[X] := fun l => c l - if l ∈ S then C (lc l) * X ^ (M - d l) else 0
  have hr : ∀ l, IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t (r l) * ω l * t⁻¹ ^ (M - 1)) := by
    intro l
    by_cases hr0 : r l = 0
    · rw [hr0, map_zero, zero_mul, zero_mul]
      exact isIntegral_zero
    refine isIntegralAdjoin_14 ht0Impl (hω.integral l) ?_
    rw [hdl]
    by_cases hLogBound_44 : l ∈ S
    · obtain ⟨hc0, hcM⟩ := hS l hLogBound_44
      have hreImpl : r l = (c l).eraseLead := by
        simp only [r, hLogBound_44, ↓reduceIte]
        rw [show M - d l = (c l).natDegree by omega]
        exact sub_eq_of_eq_add (eraseLead_add_C_mul_X_pow (c l)).symm
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero (c l) with hlt | h0
      · rw [hreImpl]
        omega
      · exact absurd (hreImpl.trans h0) hr0
    · have hrc : r l = c l := by simp [r, hLogBound_44]
      by_cases hclImpl : c l = 0
      · exact absurd (hrc.trans hclImpl) hr0
      have hMemFilterIdentity_16 : l ∈ T := mem_filter.2 ⟨mem_univ l, hclImpl⟩
      have hNeInProof : (c l).natDegree + d l ≠ M := fun he => hLogBound_44 (mem_filter.2 ⟨hMemFilterIdentity_16, he⟩)
      have := hM l hMemFilterIdentity_16
      rw [hrc]
      omega
  have hsplit : ∑ l, aeval t (c l) * ω l = g + ∑ l, aeval t (r l) * ω l := by
    simp only [g, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases hLogBound_44 : l ∈ S
    · simp only [r, hLogBound_44, ↓reduceIte, map_sub, map_mul, aeval_C, map_pow, aeval_X]
      ring
    · simp [r, hLogBound_44]
  have hg : IsIntegral (Algebra.adjoin k {t⁻¹}) (g * t⁻¹ ^ (M - 1)) := by
    have h1 := isIntegralAdjoin_26 h (show D ≤ M - 1 by omega)
    have h2 : IsIntegral (Algebra.adjoin k {t⁻¹}) ((∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1)) := by
      rw [sum_mul]
      exact IsIntegral.sum _ fun l _ => hr l
    have hgeImpl : g * t⁻¹ ^ (M - 1) = (∑ l, aeval t (c l) * ω l) * t⁻¹ ^ (M - 1) -
        (∑ l, aeval t (r l) * ω l) * t⁻¹ ^ (M - 1) := by
      rw [hsplit]
      ring
    rw [hgeImpl]
    exact h1.sub h2
  have hLeadingCoeffNeLeadingCoeffNeZero : lc analyticAtInProof ≠ 0 := leadingCoeff_ne_zero.2 (hS analyticAtInProof hAnalyticAtRange).1
  let q : ι → k[X] := fun l => if l ∈ S then C (lc l / lc analyticAtInProof) * X ^ (d analyticAtInProof - d l) else 0
  let e : K := algebraMap k K 1 * ω analyticAtInProof + ∑ l ∈ univ.erase analyticAtInProof, aeval t (q l) * ω l
  have hScIdentity_4 : SubringFormLatticeActionData k t (Function.update ω analyticAtInProof e) := hω.updateMemUniv analyticAtInProof one_ne_zero q
  have hAnalyticAtEqBy_11 : d analyticAtInProof ≤ M := by
    have := (hS analyticAtInProof hAnalyticAtRange).2
    omega
  have hM1 : 1 ≤ M := by omega
  have hAlgebraMapNeMapNeZeroIff : algebraMap k K (lc analyticAtInProof) ≠ 0 := (map_ne_zero_iff _ (algebraMap k K).injective).2 hLeadingCoeffNeLeadingCoeffNeZero
  have he : e * (algebraMap k K (lc analyticAtInProof) * t ^ (M - d analyticAtInProof)) = g := by
    simp only [e, g, map_one, one_mul, add_mul, sum_mul]
    rw [← add_sum_erase _ _ (mem_univ analyticAtInProof)]
    simp only [hAnalyticAtRange, ↓reduceIte]
    congr 1
    · ring
    · refine sum_congr rfl fun l _ => ?_
      by_cases hLogBound_44 : l ∈ S
      · have hle : d l ≤ d analyticAtInProof := hAnalyticAtExistsMaxImage l hLogBound_44
        simp only [q, hLogBound_44, ↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, map_div₀]
        rw [show M - d l = (d analyticAtInProof - d l) + (M - d analyticAtInProof) by omega, pow_add]
        field_simp
      · simp [q, hLogBound_44]
  have hkeyImpl : e * t * t⁻¹ ^ d analyticAtInProof = algebraMap k K (lc analyticAtInProof)⁻¹ * (g * t⁻¹ ^ (M - 1)) := by
    rw [← he, map_inv₀]
    obtain ⟨a, ha⟩ : ∃ a, M - d analyticAtInProof = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, M - 1 = b := ⟨_, rfl⟩
    have hab : a + d analyticAtInProof = b + 1 := by omega
    have h1 : ∀ n : ℕ, t ^ n * t⁻¹ ^ n = 1 := fun n => by
      rw [← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow]
    have hpowImpl : t * t⁻¹ ^ d analyticAtInProof = t ^ a * t⁻¹ ^ b := by
      calc t * t⁻¹ ^ d analyticAtInProof = t ^ (b + 1) * t⁻¹ ^ b * t⁻¹ ^ d analyticAtInProof := by
            rw [pow_succ, mul_comm (t ^ b) t, mul_assoc t, h1, mul_one]
        _ = t ^ a * t⁻¹ ^ b * (t ^ d analyticAtInProof * t⁻¹ ^ d analyticAtInProof) := by
            rw [← hab, pow_add]
            ring
        _ = t ^ a * t⁻¹ ^ b := by rw [h1, mul_one]
    rw [ha, hb, mul_assoc e t, hpowImpl]
    field_simp
  have hint : IsIntegral (Algebra.adjoin k {t⁻¹}) (e * t * t⁻¹ ^ d analyticAtInProof) := by
    rw [hkeyImpl]
    exact (isIntegralAdjoin_19 (Subalgebra.algebraMap_mem _ _)).mul hg
  have germInProof_15 : IsIntegral (Algebra.adjoin k {t}) e := by
    simpa using hScIdentity_4.integral analyticAtInProof
  have he0 : e ≠ 0 := by
    simpa using (hScIdentity_4.linearIndependentGtPow hcard).ne_zero analyticAtInProof
  rcases Nat.eq_zero_or_pos (d analyticAtInProof) with h0 | hpos
  · apply he0
    refine fEqZero_15 hK ht germInProof_15 ?_
    simpa [h0] using hint
  · have hle : isIntegralAdjoin_3 k t e ≤ d analyticAtInProof - 1 := by
      apply dBound_5
      obtain ⟨j, hj⟩ : ∃ j, d analyticAtInProof = j + 1 := ⟨d analyticAtInProof - 1, by omega⟩
      have hej : e * t * t⁻¹ ^ d analyticAtInProof = e * t⁻¹ ^ (d analyticAtInProof - 1) := by
        rw [hj, pow_succ, Nat.add_sub_cancel]
        field_simp
      rw [← hej]
      exact hint
    have hsum := hminImpl.2 _ hScIdentity_4
    simp only [hdl] at hsum
    have hupd : ∑ l, isIntegralAdjoin_3 k t (Function.update ω analyticAtInProof e l) + d analyticAtInProof =
        ∑ l, d l + isIntegralAdjoin_3 k t e := by
      rw [← add_sum_erase _ _ (mem_univ analyticAtInProof), ← add_sum_erase _ _ (mem_univ analyticAtInProof)]
      have hrestImpl : ∑ x ∈ univ.erase analyticAtInProof, isIntegralAdjoin_3 k t (Function.update ω analyticAtInProof e x) =
          ∑ x ∈ univ.erase analyticAtInProof, d x :=
        sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx), hdl]
      rw [hrestImpl, Function.update_self]
      omega
    omega

end Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
