module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative
public import P.DiophantineApplications.BinaryPolynomialValues.IndicatorIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

namespace NatTrailingDegreeLeOfNeZeroHleftTheory

theorem hl'lInProof {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : PerfectFieldIdealCondition f S') :
    PerfectFieldIdealCondition f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem hcHS {f : BinaryPolynomial} {S S' : Set (ℚ × ℚ)} (hS : PerfectFieldIdealCondition f S) (hS' : PerfectFieldIdealCondition f S') :
    PerfectFieldIdealCondition f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end NatTrailingDegreeLeOfNeZeroHleftTheory

open NatTrailingDegreeLeOfNeZeroHleftTheory in
theorem lamHtop : ArithmeticDeductionCondition_17 := by
  intro lamInProof_101 f lam μ htop hlam
  obtain ⟨m₀, hm₀, hw₀, ht₀, hminImpl⟩ := existsSupportLam htop
  have htop' : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases hcaseImpl : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, hExistsMaxImage_8, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := hcaseImpl
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, hValueNonneg_60, hCoeffIdentity_21⟩ := Finset.mem_filter.1 hExistsMaxImage_8
    set mvPolynomialInProof_1020 : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with hrightInProof
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast hValueNonneg_60)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast hCoeffIdentity_21)
    have hpos : 0 < mvPolynomialInProof_1020 := div_pos hn hd
    have hMulEqDivMulCancel_5 : mvPolynomialInProof_1020 * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : mvPolynomialInProof_1020 < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (htop' m₁ hm₁) fun h => ?_
        have := hminImpl m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [hrightInProof, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + mvPolynomialInProof_1020 * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ mvPolynomialInProof_1020 :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have h1Impl : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt mvPolynomialInProof_1020 m < wt mvPolynomialInProof_1020 m₀ := by
      intro m hm h0
      have hw := htop' m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have hByIdentity_616 : PosTopCardEventuallyCurryIffData f mvPolynomialInProof_1020 (wt mvPolynomialInProof_1020 m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := htop' m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt mvPolynomialInProof_1020 m₁ = wt mvPolynomialInProof_1020 m₀ := by
      simp only [wt]
      linarith
    refine ⟨mvPolynomialInProof_1020, wt mvPolynomialInProof_1020 m₀, hpos, hlt, hByIdentity_616, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra hNeInProof
        obtain ⟨m, hm, hw, h0⟩ := lamIdentity_38 hNeInProof
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [cardGtEqCoeff hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [cardGtEqCoeff hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := hValueNonneg_60
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := existsIndicatorIdentityLam hm₀ htop' hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := lamInProof_101 f mvPolynomialInProof_1020 (wt mvPolynomialInProof_1020 m₀) κ' C hByIdentity_616 hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine hl'lInProof ?_ (hcHS (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [SubDegLowFlagData, TopIdentityCondition, TopIdentitySignIdentityCondition, indicatorIdentity, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨hz1Impl, hMatrixIdentity_239, hzcImpl⟩, hnot⟩ := hz
      have hLtOfLeOfLtIdentity_14 : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hzcImpl
      by_cases hA : C * (z.2 : ℝ) ^ (mvPolynomialInProof_1020 : ℝ) ≤ z.1
      · exact Or.inl ⟨hz1Impl, hMatrixIdentity_239, hzcImpl, hA⟩
      · refine Or.inr ⟨⟨hz1Impl, (not_le.1 hA).le, hLtOfLeOfLtIdentity_14⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨hz1Impl, h2, hzcImpl⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, hzcImpl⟩)
  · left
    push Not at hcaseImpl
    obtain ⟨κ, C, hκ, hC, hdom⟩ := existsIndicatorIdentityLam (mvPolynomialInProof_1020 := 0) hm₀ htop' fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast hcaseImpl m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change PerfectFieldIdealCondition f (SubDegLowFlagData lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine hl'lInProof ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [SubDegLowFlagData, indicatorIdentity, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨hz1Impl, hMatrixIdentity_239, hzcImpl⟩, hzAImpl⟩ := hz
      refine ⟨hz1Impl, hMatrixIdentity_239, hzcImpl, ?_⟩
      have hAdjoinEqHspan : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast hzAImpl
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact hAdjoinEqHspan.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end Arithmetic.Deduction.BinaryValues
