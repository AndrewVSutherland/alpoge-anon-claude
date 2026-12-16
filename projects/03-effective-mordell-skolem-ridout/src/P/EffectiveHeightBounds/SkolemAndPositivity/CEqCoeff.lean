import P.EffectiveHeightBounds.SkolemAndPositivity.CosNonneg
import P.EffectiveHeightBounds.SkolemAndPositivity.HformObt

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem starRingEndIdentity_21 (hinj : Function.Injective β)
    (hq : ArithmeticRothCondition β)
    (hclImpl : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (starRingEndInProof_7 : (Q i₀).natDegree = dominantDegree β Q) (hj : j ∈ dominantIndices β)
    (hMulLeAdd : β j ≠ (dominantModulus β : ℂ)) (starRingEndInProof_8 : (Q j).natDegree = dominantDegree β Q)
    (he : 1 ≤ dominantDegree β Q) (hD : dominantCount β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ dominantIndices β = {i₀, j, j'} ∧ dominantDegree β Q = 1 := by
  classical
  obtain ⟨hgeImpl, -⟩ :=
    dominantDegreeLeDominantCount hinj hq hclImpl hi₀ starRingEndInProof_7 hj hMulLeAdd starRingEndInProof_8
  have he1 : dominantDegree β Q = 1 := by omega
  obtain ⟨j', hStarRingEndIdentity_11, hEqInProof_72⟩ := hclImpl j
  have hji : j ≠ i₀ := fun h => hMulLeAdd (h ▸ hi₀)
  have hNeInProof_10 : j' ≠ i₀ := by
    intro h
    apply hMulLeAdd
    have h2 := congrArg (starRingEnd ℂ) (hStarRingEndIdentity_11.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have hJDistinct : j' ≠ j := fun h =>
    starRingEndDistinct hinj hq hi₀ hj hji (by rw [← hStarRingEndIdentity_11, h])
  have hArithmeticActionIdentity_3 : j' ∈ dominantIndices β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [hStarRingEndIdentity_11, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have hDominantIndicesIdentity := iMemDominantIndices hi₀
  have coeffInProof_54 : (Q j').natDegree = (Q j).natDegree := by
    rw [hEqInProof_72, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ dominantIndices β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [hDominantIndicesIdentity, hj, hArithmeticActionIdentity_3]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, hNeInProof_10.symm]), Finset.sum_pair hJDistinct.symm, coeffInProof_54]
    omega
  have heq : dominantIndices β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        dominantCount β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', hStarRingEndIdentity_11, hEqInProof_72, hji, hNeInProof_10, hJDistinct, heq, he1⟩

theorem sumEqAdd_9 {i₀ j j' : Fin s} (hji : j ≠ i₀) (hNeInProof_10 : j' ≠ i₀) (hJDistinct : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, hNeInProof_10.symm]), Finset.sum_pair hJDistinct.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem evalEqCoeff_17 {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem dominantPartEqDominantModulus {i₀ j j' : Fin s} (hρ : dominantModulus β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus β : ℂ)) (hStarRingEndIdentity_11 : β j' = starRingEnd ℂ (β j))
    (hEqInProof_72 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (hNeInProof_10 : j' ≠ i₀) (hJDistinct : j' ≠ j)
    (hdom : dominantIndices β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    dominantPart β Q x m = dominantModulus β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / dominantModulus β) ^ m).re)) := by
  set ρ := dominantModulus β with hMaxSqrtEqMax
  have continuousInProof_99 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have hMulDivCancelIdentity : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ continuousInProof_99]
  have hHahnSeriesIdentity_8 : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hCoeffEqStarRingEnd : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [hEqInProof_72, hStarRingEndIdentity_11, evalEqCoeff_17 hHahnSeriesIdentity_8, evalEqCoeff_17 hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold dominantPart
  rw [hdom]
  refine (sumEqAdd_9 hji hNeInProof_10 hJDistinct (fun i => (Q i).eval (x : ℂ) * β i ^ m) hCoeffEqStarRingEnd).trans ?_
  simp only [hi₀, hMulDivCancelIdentity, evalEqCoeff_17 h₀, evalEqCoeff_17 hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dominantLeadEqDominantModulus {i₀ j j' : Fin s} (hρ : dominantModulus β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus β : ℂ)) (hStarRingEndIdentity_11 : β j' = starRingEnd ℂ (β j))
    (hEqInProof_72 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (hNeInProof_10 : j' ≠ i₀) (hJDistinct : j' ≠ j)
    (hdom : dominantIndices β = {i₀, j, j'}) (he1 : dominantDegree β Q = 1) (m : ℕ) :
    dominantLead β Q m = dominantModulus β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus β) ^ m).re) := by
  set ρ := dominantModulus β with hMaxSqrtEqMax
  have continuousInProof_99 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have hMulDivCancelIdentity : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ continuousInProof_99]
  have hCoeffEqStarRingEnd : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [hEqInProof_72, hStarRingEndIdentity_11, coeff_map, map_mul, map_pow]
  unfold dominantLead
  rw [hdom, he1]
  refine (sumEqAdd_9 hji hNeInProof_10 hJDistinct (fun i => (Q i).coeff 1 * β i ^ m) hCoeffEqStarRingEnd).trans ?_
  simp only [hi₀, hMulDivCancelIdentity, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem cEqCoeff (hinj : Function.Injective β) (hq : ArithmeticRothCondition β)
    (hclImpl : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus β : ℂ))
    (starRingEndInProof_7 : (Q i₀).natDegree = dominantDegree β Q) (hj : j ∈ dominantIndices β)
    (hMulLeAdd : β j ≠ (dominantModulus β : ℂ)) (starRingEndInProof_8 : (Q j).natDegree = dominantDegree β Q)
    (he : 1 ≤ dominantDegree β Q) (hD : dominantCount β Q = 6)
    (hcrit : ¬IsCriticalClass 7 β Q) (hst : ¬IsStableClass β Q) (hLdNonneg : ¬IsOscillatingClass β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / dominantModulus β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / dominantModulus β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = dominantModulus β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / dominantModulus β) ^ m / z).re) +
            -2 * c.im * ((β j / dominantModulus β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', hStarRingEndIdentity_11, hEqInProof_72, hji, hNeInProof_10, hJDistinct, hdom, he1⟩ :=
    starRingEndIdentity_21 hinj hq hclImpl hi₀ starRingEndInProof_7 hj hMulLeAdd starRingEndInProof_8 he hD
  have kInProof : dominantModulus β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have hDominantModulusEqLtOfLeOfNe : 0 < dominantModulus β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm kInProof)
  have hformula := dominantPartEqDominantModulus kInProof hi₀ hStarRingEndIdentity_11 hEqInProof_72 hji hNeInProof_10 hJDistinct hdom
    (starRingEndInProof_7.trans he1).le (starRingEndInProof_8.trans he1).le
  have hlead := dominantLeadEqDominantModulus kInProof hi₀ hStarRingEndIdentity_11 hEqInProof_72 hji hNeInProof_10 hJDistinct hdom he1
  set ρ := dominantModulus β with hMaxSqrtEqMax
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', hStarRingEnd_11, hStarRingEnd_10⟩ := hclImpl i₀
  have hi' : i' = i₀ := hinj (by rw [hStarRingEnd_11, hi₀, Complex.conj_ofReal])
  have hRealEqTrue : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← hStarRingEnd_10, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have hQj : (Q j).natDegree = 1 := starRingEndInProof_8.trans he1
    have hCoeffNePolynomial : Q j ≠ 0 := fun h => by simp [h] at hQj
    have h1 := leadingCoeff_ne_zero.mpr hCoeffNePolynomial
    rwa [leadingCoeff, hQj] at h1
  have hl1Impl : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hDominantModulusEqLtOfLeOfNe, div_self kInProof]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ dominantLead β Q m := not_lt.mp fun h => hLdNonneg ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos hDominantModulusEqLtOfLeOfNe m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (normLeA hl1Impl hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := powNonneg_11 (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) hl1Impl (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [hformula x m]
      exact mul_nonneg (pow_nonneg hDominantModulusEqLtOfLeOfNe.le m) (hX x hx m)⟩
  refine ⟨j', hStarRingEndIdentity_11, hEqInProof_72, hRealEqTrue, hb1, hA, hl1Impl, hlr, fun A z c hAEqAdd hz hc => ?_⟩
  have hbnImpl : ‖(Q j).coeff 1‖ = A / 2 := by rw [hAEqAdd, hA]; ring
  have hToRealEqENNReal : 0 < A := by
    rw [hAEqAdd, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have hasCompactSupportInProof_5 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hToRealEqENNReal.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have hz1Impl : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hToRealEqENNReal, hbnImpl]
    field_simp
  have hz0Impl : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1Impl; exact zero_ne_one hz1Impl
  have hbbImpl : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', hbnImpl, Complex.ofReal_pow]
  have hCoeffIdentity_48 : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [hbbImpl]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff hasCompactSupportInProof_5]
          push_cast
          ring
  have hshapeImpl : ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [hformula x m, e1, e0, hCoeffIdentity_48, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← hAEqAdd]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, hl1Impl, one_pow, hz1Impl, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := cosNonneg (C := -2 * c.re) hToRealEqENNReal hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have sinInProof_5 := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos sinInProof_5
    rw [hshapeImpl x m]
    refine mul_nonneg (pow_nonneg hDominantModulusEqLtOfLeOfNe.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, sinInProof_5] at h1
  refine ⟨hz1Impl, hToRealEqENNReal, ?_, hshapeImpl⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact hcrit ⟨l, z, A, -2 * c.im, -2 * c.re, hl1Impl, hz1Impl, hToRealEqENNReal, abs_pos.mpr hB, h7,
        fun x m => by rw [hshapeImpl x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end Arithmetic.Roth.Positivity
