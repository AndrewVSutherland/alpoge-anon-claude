module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

namespace DivNegNegPosTheory

theorem powIdentity_846 (x : ℝ) (n : ℕ) : x ^ (((n : ℚ)) : ℝ) = x ^ n := by
  rw [Rat.cast_natCast, Real.rpow_natCast]

variable {σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial} {n : ℕ} {a s : ℚ}

theorem powIff_62 (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) (κ c : ℝ) (w : ℚ × ℚ) :
    finsuppEqAdd σ w ∈ TopIdentitySignIdentityCondition n a κ c ↔ |(s : ℝ)| * |(w.1 : ℝ)| ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [TopIdentitySignIdentityCondition, Set.mem_ofPred_eq, hσ, powIdentity_846]
  push_cast
  rw [add_sub_cancel_right, abs_mul]

theorem powIff_47 (κ c : ℝ) (w : ℚ × ℚ) :
    w ∈ SubDegLowFlagData n κ c ↔ 0 < w.1 ∧ (w.1 : ℝ) ≤ κ * (w.2 : ℝ) ^ n ∧ c < w.2 := by
  simp only [SubDegLowFlagData, Set.mem_ofPred_eq, powIdentity_846]

theorem zeroSmulEq (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) :
    finsuppEqAdd σ 0 = 0 := by
  rw [hσ]
  simp [zero_pow (Nat.one_le_iff_ne_zero.1 hn)]

theorem powEqZ_7 (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) (z : ℚ × ℚ) :
    finsuppEqAdd σ ((z.1 - a * z.2 ^ n) / s, z.2) = z := by
  rw [hσ]
  ext
  · simp only
    field_simp
    ring
  · rfl

theorem existsDenNum_2 (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) (e : ℤ)
    (hs : s * (e * a.den) = 1) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, finsuppEqAdd σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(e * (a.den * z.1 - a.num * z.2 ^ n), z.2), ?_⟩
  rw [hσ]
  ext
  · simp only
    push_cast
    rw [← Rat.mul_den_eq_num]
    linear_combination ((z.1 : ℚ) - a * (z.2 : ℚ) ^ n) * hs
  · rfl

theorem powIffH0Subset (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) {r κ c : ℝ} (hr : 0 < r)
    (hs : |(s : ℝ)| = r) {S : Set (ℚ × ℚ)} (hS : TopIdentitySignIdentityCondition n a κ c ⊆ S) :
    SubDegLowFlagData n (κ / r) c ⊆ finsuppEqAdd σ ⁻¹' S := by
  intro w hw
  rw [powIff_47] at hw
  obtain ⟨h0, h1, h2⟩ := hw
  refine hS ((powIff_62 hσ κ c w).2 ⟨?_, h2⟩)
  have h0Impl : (0 : ℝ) < w.1 := by exact_mod_cast h0
  rw [hs, abs_of_pos h0Impl]
  calc r * (w.1 : ℝ) ≤ r * (κ / r * (w.2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left h1 hr.le
    _ = κ * (w.2 : ℝ) ^ n := by field_simp

theorem valuationSubringInProof_9 (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 2 ≤ n) {κ c : ℝ}
    (hκ : 0 < κ)
    {S : Set (ℚ × ℚ)} (hS : TopIdentitySignIdentityCondition n a κ c ⊆ S) : SubringOrderExponentTestData (finsuppEqAdd σ ⁻¹' S) := by
  intro A
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max c 1) (|(s : ℝ)| * |(A : ℝ)| / κ))
  refine ⟨N, fun z hz hcz => hS ((powIff_62 hσ κ c z).2 ⟨?_, ?_⟩)⟩
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    have h1 : 1 < (z.2 : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _))
      (hN.trans h2)
    have hA : |(z.1 : ℝ)| ≤ |(A : ℝ)| * z.2 := by
      have : |z.1| ≤ A * z.2 := hz
      have : |(z.1 : ℝ)| ≤ A * z.2 := by exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    have hB : |(s : ℝ)| * |(A : ℝ)| < κ * z.2 := by
      rw [mul_comm κ, ← div_lt_iff₀ hκ]
      exact (le_max_right _ _).trans_lt (hN.trans h2)
    calc |(s : ℝ)| * |(z.1 : ℝ)| ≤ |(s : ℝ)| * (|(A : ℝ)| * z.2) :=
          mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      _ = (|(s : ℝ)| * |(A : ℝ)|) * z.2 := by ring
      _ ≤ (κ * z.2) * z.2 := mul_le_mul_of_nonneg_right hB.le (by linarith)
      _ = κ * (z.2 : ℝ) ^ 2 := by ring
      _ ≤ κ * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hn) hκ.le
  · have h2 : (N : ℝ) < z.2 := by exact_mod_cast hcz
    exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (hN.trans h2)

theorem minSubsetUnion {σ₁ σ₂ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial} (hPowIdentity_12 : ∀ z, finsuppEqAdd σ₁ z = (s * z.1 + a * z.2 ^ n, z.2))
    (hPowIdentity_13 : ∀ z, finsuppEqAdd σ₂ z = (-s * z.1 + a * z.2 ^ n, z.2)) (hs : s ≠ 0) {κ₁ κ₂ c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    TopIdentitySignIdentityCondition n a (min κ₁ κ₂ * |(s : ℝ)|) (max c₁ c₂) ⊆
      finsuppEqAdd σ₁ '' SubDegLowFlagData n κ₁ c₁ ∪ finsuppEqAdd σ₂ '' SubDegLowFlagData n κ₂ c₂ ∪ finsuppEqAdd σ₁ '' {z | |z.1| ≤ 0} := by
  intro z hz
  have hs' : (0 : ℝ) < |(s : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  have key : ∀ (τ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (t : ℚ) (κ' c' : ℝ), |(t : ℝ)| = |(s : ℝ)| → min κ₁ κ₂ ≤ κ' →
      c' ≤ max c₁ c₂ →
      (∀ w, finsuppEqAdd τ w = (t * w.1 + a * w.2 ^ n, w.2)) → 0 < (z.1 - a * z.2 ^ n) / t →
      ((z.1 - a * z.2 ^ n) / t, z.2) ∈ SubDegLowFlagData n κ' c' := by
    intro τ t κ' c' ht hκ' hc' hτ hpos
    have htne : t ≠ 0 := by
      rintro rfl
      simp at hpos
    have hz' := hz
    rw [← powEqZ_7 hτ htne z, powIff_62 hτ, ht] at hz'
    obtain ⟨hb, hz2⟩ := hz'
    have hLogEqBy_12 : (0 : ℝ) < z.2 := lt_of_le_of_lt (le_max_of_le_left hc₁) hz2
    rw [powIff_47]
    refine ⟨hpos, ?_, lt_of_le_of_lt hc' hz2⟩
    have hb' : |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := by
      simp only at hb
      have h3 : |(s : ℝ)| * |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| ≤
          |(s : ℝ)| * (min κ₁ κ₂ * (z.2 : ℝ) ^ n) := by linarith
      exact le_of_mul_le_mul_left h3 hs'
    calc (((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)
          ≤ |(((z.1 - a * z.2 ^ n) / t : ℚ) : ℝ)| := le_abs_self _
      _ ≤ min κ₁ κ₂ * (z.2 : ℝ) ^ n := hb'
      _ ≤ κ' * (z.2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hκ' (by positivity)
  rcases lt_trichotomy ((z.1 - a * z.2 ^ n) / s) 0 with h | h | h
  · refine Or.inl (Or.inr ⟨_, key σ₂ (-s) κ₂ c₂ (by push_cast; exact abs_neg _) (min_le_right _ _)
      (le_max_right _ _) hPowIdentity_13 ?_, powEqZ_7 hPowIdentity_13 (neg_ne_zero.2 hs) z⟩)
    rw [div_neg]
    exact neg_pos.2 h
  · refine Or.inr ⟨_, ?_, powEqZ_7 hPowIdentity_12 hs z⟩
    simp only [Set.mem_ofPred_eq, h, abs_zero, le_refl]
  · exact Or.inl (Or.inl ⟨_, key σ₁ s κ₁ c₁ rfl (min_le_left _ _) (le_max_left _ _) hPowIdentity_12 h,
      powEqZ_7 hPowIdentity_12 hs z⟩)

theorem resultantIffRoots (hL : BinaryPolynomialCondition) (hT : MatrixCondition_5) {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} {κ c r : ℝ}
    (hσ : ∀ z, finsuppEqAdd σ z = (s * z.1 + a * z.2 ^ n, z.2)) (hn : 1 ≤ n) (hr : 0 < r)
    (hsr : |(s : ℝ)| = r) (hκ : 0 < κ) (hc : 0 < c) (hS : TopIdentitySignIdentityCondition n a κ c ⊆ S)
    (carrierInProof_18 : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, finsuppEqAdd σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (hdegImpl : 3 ≤ f.totalDegree) (hcaseImpl : n = 1 ∨ 2 ≤ f.degreeOf 0)
    (starRingEndInProof_7 : (σ f).degreeOf 0 = f.degreeOf 0) (coeffInProof_52 : n = 1 → (σ f).totalDegree = f.totalDegree)
    (hst : LamTotalDegreeCondition (σ f) n) :
    ArithmeticActionCondition f S ∨ ∃ κ' c' : ℝ, 0 < κ' ∧ 0 < c' ∧ IsHomogeneousEvalCondition_2 f (finsuppEqAdd σ '' SubDegLowFlagData n κ' c') ∧
      IsHomogeneousEvalCondition_2 f (finsuppEqAdd σ '' {z | |z.1| ≤ 0}) := by
  have h0 := zeroSmulEq hσ hn
  have hpre : (3 ≤ (σ f).totalDegree ∧ ((n : ℚ)) ≤ 1) ∨ SubringOrderExponentTestData (finsuppEqAdd σ ⁻¹' S) := by
    by_cases h1 : n = 1
    · subst h1
      exact Or.inl ⟨(coeffInProof_52 rfl).symm ▸ hdegImpl, by norm_num⟩
    · exact Or.inr (valuationSubringInProof_9 hσ (by omega) hκ hS)
  rcases hst (finsuppEqAdd σ ⁻¹' S) ⟨κ / r, c, div_pos hκ hr, hc, powIffH0Subset hσ hr hsr hS⟩ hpre with
    ⟨κ', c', hκ', hc', hspImpl⟩ | h | ⟨h1, h2⟩
  · exact Or.inr ⟨κ', c', hκ', hc', (hT σ f _ h0).2.2.2.2.2.2 carrierInProof_18 hspImpl,
      (hT σ f _ h0).2.2.2.2.2.2 carrierInProof_18 ((hL (σ f)).2.2 0).1⟩
  · exact Or.inl ((hT σ f S h0).2.2.2.2.2.1 h)
  · exfalso
    by_cases hn1 : n = 1
    · subst hn1
      exact h1 ⟨(coeffInProof_52 rfl).symm ▸ hdegImpl, by norm_num⟩
    · have := hcaseImpl.resolve_left hn1
      omega

end DivNegNegPosTheory

open DivNegNegPosTheory in
theorem hcaseDen : MatrixConditionCondition_18 := by
  intro hL hT hC f n μ a S hf hn hSignIdentityIdentity hdegImpl hcaseImpl onePosInl_2
  obtain ⟨κ, c, hκ, hc, hS⟩ := hSignIdentityIdentity
  have hd : (0 : ℚ) < a.den := by exact_mod_cast a.pos
  have hs : (1 / (a.den : ℚ)) ≠ 0 := by positivity
  obtain ⟨σ₁, hPowIdentity_12, hIntermediateFieldEqTop_15, hDen_3, hNatDegreeIdentity_5, hDen_18⟩ := hC f n μ a (1 / a.den) hf hn hs
  obtain ⟨σ₂, hPowIdentity_13, hDenNegNeZero, hDenNegNeZero_2, hTotalDegreeIdentity_2, hDenNegNeZero_3⟩ := hC f n μ a (-(1 / a.den)) hf hn (neg_ne_zero.2 hs)
  have hr : (0 : ℝ) < |((1 / (a.den : ℚ) : ℚ) : ℝ)| := abs_pos.2 (by exact_mod_cast hs)
  rcases resultantIffRoots hL hT hPowIdentity_12 hn hr rfl hκ hc hS (existsDenNum_2 hPowIdentity_12 1 (by push_cast; field_simp))
      hdegImpl hcaseImpl hNatDegreeIdentity_5 hDen_18 (onePosInl_2 _ hIntermediateFieldEqTop_15 hDen_3) with h | ⟨κ₁, c₁, hκ₁, hc₁, h₁, hl⟩
  · exact Or.inr h
  rcases resultantIffRoots hL hT hPowIdentity_13 hn hr (by rw [Rat.cast_neg, abs_neg]) hκ hc hS
      (existsDenNum_2 hPowIdentity_13 (-1) (by push_cast; field_simp)) hdegImpl hcaseImpl hTotalDegreeIdentity_2 hDenNegNeZero_3
      (onePosInl_2 _ hDenNegNeZero hDenNegNeZero_2) with h | ⟨κ₂, c₂, hκ₂, -, h₂, -⟩
  · exact Or.inr h
  refine Or.inl
    ⟨min κ₁ κ₂ * |((1 / (a.den : ℚ) : ℚ) : ℝ)|, max c₁ c₂, ?_, lt_max_of_lt_left hc₁, ?_⟩
  · exact mul_pos (lt_min hκ₁ hκ₂) hr
  · exact (hL f).1 _ _ (minSubsetUnion hPowIdentity_12 hPowIdentity_13 hs hc₁.le)
      ((hL f).2.1 _ _ ((hL f).2.1 _ _ h₁ h₂) hl)
end Arithmetic.Deduction.BinaryValues
