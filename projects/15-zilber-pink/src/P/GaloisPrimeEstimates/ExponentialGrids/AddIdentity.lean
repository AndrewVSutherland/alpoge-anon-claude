module
public import P.GaloisPrimeEstimates.ExponentialGrids.MaxMin

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
namespace IndicatorUnionOfDisjointIocTheory

variable {e : ℝ → ℝ} {η h : ℝ}

theorem valueEqZero_419 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) {r : ℤ}
    (hr : (icc_2 η h : ℤ) < |r|) : expInProof_49 e h r = 0 := by
  by_contra hNeInProof
  have hs := he.supp _ hNeInProof
  have hρ : η / h ≤ (icc_2 η h : ℝ) := Nat.le_ceil _
  have hr' : (icc_2 η h : ℝ) < |(r : ℝ)| := by exact_mod_cast hr
  have hrh : η < |(r : ℝ)| * h := by
    have := lt_of_le_of_lt hρ hr'
    rwa [div_lt_iff₀ hh] at this
  rcases le_or_gt 0 r with h0 | h0
  · have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h0
    rw [abs_of_nonneg hr0] at hrh
    have := Real.add_one_le_exp ((r : ℝ) * h)
    have := hs.2
    linarith
  · have hr0 : (r : ℝ) < 0 := by exact_mod_cast h0
    rw [abs_of_neg hr0] at hrh
    have h1 : Real.exp ((r : ℝ) * h) < Real.exp (-η) := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-η) ≤ 1 / (1 + η) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp η])
    have h3 : 1 / (1 + η) ≤ 1 - η / 4 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have := hs.1
    linarith

theorem unfoldIccLe (he : ContDiffTsupportCondition η e) (hη : 0 < η) : 1 / 8 ≤ iccExp e η h := by
  unfold iccExp
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(icc_2 η h : ℤ)) (icc_2 η h) := by
    simp
  have hle := Finset.single_le_sum (f := fun r => expInProof_49 e h r) (fun r _ => he.nonneg _) h0
  have h1 : expInProof_49 e h 0 = e 1 := by simp [expInProof_49]
  have h2 : 1 / 8 ≤ e 1 := he.low 1 (by constructor <;> linarith)
  linarith

theorem iccExpPos (he : ContDiffTsupportCondition η e) (hη : 0 < η) : 0 < iccExp e η h := by
  linarith [unfoldIccLe (h := h) he hη]

theorem subEqZero_23 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) {t j : ℤ}
    (hj : j ∉ Finset.Icc (t - icc_2 η h) (t + icc_2 η h)) : expInProof_49 e h (t - j) = 0 := by
  apply valueEqZero_419 he hη existsCongr hh
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [lt_abs]
  omega

theorem valueNonneg_163 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (j₁ j₂ t : ℤ) : 0 ≤ icoExp e η h j₁ j₂ t :=
  div_nonneg (Finset.sum_nonneg fun _ _ => he.nonneg _) (iccExpPos he hη).le

theorem valueEqZero_207 (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5) (hh : 0 < h) {j₁ j₂ t : ℤ}
    (ht : t < j₁ - icc_2 η h ∨ j₂ + icc_2 η h ≤ t) : icoExp e η h j₁ j₂ t = 0 := by
  unfold icoExp
  rw [Finset.sum_eq_zero, zero_div]
  intro j hj
  apply subEqZero_23 he hη existsCongr hh
  simp only [Finset.mem_Ico] at hj
  simp only [Finset.mem_Icc, not_and, not_le]
  omega

theorem addIdentity_48 {j₁ j₂ j₃ : ℤ} (h₁₂ : j₁ ≤ j₂) (h₂₃ : j₂ ≤ j₃) (t : ℤ) :
    icoExp e η h j₁ j₂ t + icoExp e η h j₂ j₃ t = icoExp e η h j₁ j₃ t := by
  unfold icoExp
  rw [← add_div, ← Finset.Ico_union_Ico_eq_Ico h₁₂ h₂₃,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive j₁ j₂ j₃)]

end IndicatorUnionOfDisjointIocTheory
end ZeroFreeHalfPlane
