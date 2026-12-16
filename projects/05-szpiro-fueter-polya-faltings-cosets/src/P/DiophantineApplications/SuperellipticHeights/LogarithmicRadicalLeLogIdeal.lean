module
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem logarithmicRadicalLeLogIdeal_3 {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    logarithmicRadical x ≤ logIdeal_2 U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v hvImpl => hU v hvImpl
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold logarithmicRadical logIdeal_2
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hvImpl => hU v (hs.mem_toFinset.1 hvImpl))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem logarithmicRadicalLeLogIdeal {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : logarithmicRadical x ≤ logIdeal_2 T := by
  refine logarithmicRadicalLeLogIdeal_3 T fun v hvImpl => ?_
  by_contra hvT
  obtain ⟨h1, h2⟩ := h v hvT
  exact hvImpl.elim (· h1) (· h2)

theorem logarithmicRadicalLeLogIdeal_2 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hzeroImpl : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (valuationWithZero_4 : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (honeImpl : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    logarithmicRadical x ≤ logIdeal_2 T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have hx1Impl : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (heightOneSpectrum x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (heightOneSpectrum x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (heightOneSpectrum (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : logarithmicRadical x ≤ logIdeal_2 (T ∪ Z ∪ P ∪ O) := by
    refine logarithmicRadicalLeLogIdeal_3 _ fun v hvImpl => ?_
    by_cases hvT : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hvT))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(valuationIff_6 hx0).2 h.ne, hvT, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(valuationIff_6 hx0).2 h.ne', hvT, h⟩))
    · have hNeInProof : v.valuation F (x - 1) ≠ 1 := hvImpl.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(valuationIff_6 hx1Impl).2 hNeInProof, hvT, lt_of_le_of_ne hle hNeInProof⟩)
  have hZImpl : (p : ℝ) * logIdeal_2 Z ≤ ht x := logIdealBound_3 hx0 Z p fun v hvImpl => by
    obtain ⟨-, hvT, hlt⟩ := Finset.mem_filter.1 hvImpl
    exact hzeroImpl v hvT hlt
  have hP : (r : ℝ) * logIdeal_2 P ≤ ht x := by
    rw [← unfoldLogHeightEq]
    refine logIdealBound_3 (inv_ne_zero hx0) P r fun v hvImpl => ?_
    obtain ⟨-, hvT, hlt⟩ := Finset.mem_filter.1 hvImpl
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (valuationWithZero_4 v hvT hlt)
  have hO : (q : ℝ) * logIdeal_2 O ≤ ht (x - 1) := logIdealBound_3 hx1Impl O q fun v hvImpl => by
    obtain ⟨-, hvT, hlt⟩ := Finset.mem_filter.1 hvImpl
    exact honeImpl v hvT hlt
  have hZ' : logIdeal_2 Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 hZImpl
  have hP' : logIdeal_2 P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have hO' : logIdeal_2 O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := logIdealBound (T ∪ Z ∪ P) O
  have h2 := logIdealBound (T ∪ Z) P
  have h3 := logIdealBound T Z
  linarith

end Corollaries
