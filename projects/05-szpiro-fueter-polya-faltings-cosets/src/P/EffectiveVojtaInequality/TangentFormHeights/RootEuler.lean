import P.EffectiveVojtaInequality.HeightBounds.ExplicitInequalities

noncomputable section
namespace Arithmetic.TangentFormHeights
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module V V.valuationInProof System

private theorem logNonneg_15 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem rootEuler : SystemLeadCondition_14 := by
  intro evalEqFderiv maximalIdealEqLog rootInProof euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := evalEqFderiv S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose subringMvPolynomial_2 hCf using hG
  obtain ⟨e, H, hH, finsuppSingle_53, hptImpl⟩ := hcov G
  obtain ⟨c, hc⟩ := maximalIdealEqLog S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |subringMvPolynomial_2 j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v hdegImpl hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, finsuppSingle_53, hx⟩
  right
  obtain ⟨j, z, hzG, hzQ, hzx⟩ := hptImpl F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, hplImpl⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) hdegImpl F rfl x v z hyp hn hzG hzQ hzx α γ hα hγ
  have hvalImpl : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
  have honeImpl : z.val 1 = 1 := by
    rw [hvalImpl 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, logHeightInProof S.β x b := by
    refine rootInProof (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, honeImpl]
    · intro i
      rcases (M j).inlEqValueNonpos_2 i with h | ⟨l, h⟩
      · left
        simp only [h, honeImpl]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, hvalImpl _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := logNonneg_15 F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : subringMvPolynomial_2 j (finrank ℚ F) hdegImpl ≤ ∑ i, |subringMvPolynomial_2 i (finrank ℚ F) hdegImpl| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (subringMvPolynomial_2 i (finrank ℚ F) hdegImpl))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have h6Impl := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left hdegImpl]
  nlinarith

end Arithmetic.TangentFormHeights
