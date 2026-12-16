module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues
open MvPolynomial

namespace NatTrailingDegreeLeOfNeZeroHleftTheory

theorem mIdentity_26 {lam : ℚ} {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m') (h0 : m 0 = m' 0) :
    m = m' := by
  have h1 : (m 1 : ℚ) = m' 1 := by
    simp only [wt, h0] at h
    linarith
  have h1Impl : m 1 = m' 1 := by exact_mod_cast h1
  ext i
  fin_cases i
  · exact h0
  · exact h1Impl

theorem cardGtEqCoeff {f : BinaryPolynomial} {lam μ : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hw : wt lam m = μ) : (cardGt_3 f lam μ).coeff (m 0) = f.coeff m := by
  rw [cardGt_3, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro b hb hbmImpl
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    rw [Finset.mem_filter] at hb
    exfalso
    exact hbmImpl (mIdentity_26 (hb.2.trans hw.symm) h)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) h

theorem lamIdentity_38 {f : BinaryPolynomial} {lam μ : ℚ} {n : ℕ}
    (h : (cardGt_3 f lam μ).coeff n ≠ 0) : ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = n := by
  rw [cardGt_3, Polynomial.finsetSum_coeff] at h
  obtain ⟨m, hm, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hn
  rw [Polynomial.coeff_monomial] at hNeInProof
  exact hNeInProof (by simp [hn])

theorem existsSupportLam {f : BinaryPolynomial} {lam μ : ℚ} (h : PosTopCardEventuallyCurryIffData f lam μ) :
    ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = (cardGt_3 f lam μ).natTrailingDegree ∧
      ∀ m' ∈ f.support, wt lam m' = μ → m 0 ≤ m' 0 := by
  obtain ⟨m₀, hm₀, hw₀⟩ := h.2
  have hE : cardGt_3 f lam μ ≠ 0 := by
    intro hE
    have h0 := cardGtEqCoeff hm₀ hw₀
    rw [hE, Polynomial.coeff_zero] at h0
    exact (mem_support_iff.1 hm₀) h0.symm
  have hc : (cardGt_3 f lam μ).coeff (cardGt_3 f lam μ).natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hE
  obtain ⟨m, hm, hw, ht⟩ := lamIdentity_38 hc
  refine ⟨m, hm, hw, ht, fun m' hm' hw' => ?_⟩
  rw [ht]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [cardGtEqCoeff hm' hw']
  exact mem_support_iff.1 hm'

theorem supportIdentity_17 (f : BinaryPolynomial) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) =
      ∑ m ∈ f.support, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := by
  rw [ev, eval_eq']
  push_cast
  simp [Fin.prod_univ_two]

theorem pullInProof {u v κ : ℝ} {lam : ℚ} {i j t s : ℕ} (hu : 0 < u) (hvImpl : 1 ≤ v) (hValueNonneg_22 : 0 ≤ κ)
    (hOneStrictBound_3 : κ ≤ 1) (hULeLam : u ≤ κ * v ^ (lam : ℝ)) (hitImpl : t < i)
    (hw : (i : ℚ) * lam + j ≤ t * lam + s) : u ^ i * v ^ j ≤ κ * (u ^ t * v ^ s) := by
  have hv0Impl : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = t + (n + 1) := ⟨i - t - 1, by omega⟩
  have h1 : u ^ (n + 1) ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le hULeLam _
  have h2 : κ ^ (n + 1) ≤ κ := pow_le_of_le_one hValueNonneg_22 hOneStrictBound_3 (by omega)
  have h3 : (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j ≤ v ^ s := by
    rw [← Real.rpow_mul_natCast hv0Impl.le, ← Real.rpow_natCast v j, ← Real.rpow_add hv0Impl,
      ← Real.rpow_natCast v s]
    apply Real.rpow_le_rpow_of_exponent_le hvImpl
    have h4 : lam * ((n + 1 : ℕ) : ℚ) + j ≤ s := by
      push_cast at hw ⊢
      linarith
    exact_mod_cast h4
  have hvj : 0 ≤ v ^ j := pow_nonneg hv0Impl.le _
  have hvl : 0 ≤ (v ^ (lam : ℝ)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg hv0Impl.le _) _
  have h5 : u ^ (n + 1) * v ^ j ≤ κ * v ^ s :=
    calc u ^ (n + 1) * v ^ j ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j :=
          mul_le_mul_of_nonneg_right h1 hvj
      _ = κ ^ (n + 1) * ((v ^ (lam : ℝ)) ^ (n + 1) * v ^ j) := by ring
      _ ≤ κ ^ (n + 1) * v ^ s := mul_le_mul_of_nonneg_left h3 (pow_nonneg hValueNonneg_22 _)
      _ ≤ κ * v ^ s := mul_le_mul_of_nonneg_right h2 (pow_nonneg hv0Impl.le _)
  calc u ^ (t + (n + 1)) * v ^ j = u ^ t * (u ^ (n + 1) * v ^ j) := by ring
    _ ≤ u ^ t * (κ * v ^ s) := mul_le_mul_of_nonneg_left h5 (pow_nonneg hu.le _)
    _ = κ * (u ^ t * v ^ s) := by ring

theorem powBoundInProof_1149 {u v δ : ℝ} {t j s : ℕ} (hu : 0 ≤ u) (hvImpl : 1 ≤ v) (hδ : 0 ≤ δ)
    (hOneLeMul_7 : 1 ≤ δ * v) (hjs : j < s) : u ^ t * v ^ j ≤ δ * (u ^ t * v ^ s) := by
  have hvj : 0 ≤ v ^ j := pow_nonneg (by linarith) _
  have h1 : v ^ j ≤ δ * v ^ s :=
    calc v ^ j ≤ (δ * v) * v ^ j := le_mul_of_one_le_left hvj hOneLeMul_7
      _ = δ * v ^ (j + 1) := by ring
      _ ≤ δ * v ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hvImpl hjs) hδ
  calc u ^ t * v ^ j ≤ u ^ t * (δ * v ^ s) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
    _ = δ * (u ^ t * v ^ s) := by ring

theorem relBound_17 {u v A : ℝ} {mvPolynomialInProof_1020 : ℚ} {i j t s : ℕ} (hu : 0 < u) (hvImpl : 1 ≤ v) (hA : 1 ≤ A)
    (hMem_23 : A * v ^ (mvPolynomialInProof_1020 : ℝ) ≤ u) (hitImpl : i < t) (hj : (j : ℚ) ≤ s + mvPolynomialInProof_1020 * (t - i)) :
    A * (u ^ i * v ^ j) ≤ u ^ t * v ^ s := by
  have hv0Impl : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = i + (n + 1) := ⟨t - i - 1, by omega⟩
  have hw : 0 ≤ v ^ (mvPolynomialInProof_1020 : ℝ) := Real.rpow_nonneg hv0Impl.le _
  have h1 : A * (v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1) ≤ u ^ (n + 1) :=
    calc A * (v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1) ≤ A ^ (n + 1) * (v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (pow_nonneg hw _)
      _ = (A * v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1) := by ring
      _ ≤ u ^ (n + 1) := pow_le_pow_left₀ (mul_nonneg (by linarith) hw) hMem_23 _
  have h2 : v ^ j ≤ v ^ s * (v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast hv0Impl.le, ← Real.rpow_natCast v j, ← Real.rpow_natCast v s,
      ← Real.rpow_add hv0Impl]
    apply Real.rpow_le_rpow_of_exponent_le hvImpl
    have h3 : (j : ℚ) ≤ s + mvPolynomialInProof_1020 * ((n + 1 : ℕ) : ℚ) := by
      push_cast at hj ⊢
      linarith
    exact_mod_cast h3
  have hui : 0 ≤ u ^ i := pow_nonneg hu.le _
  have hvs : 0 ≤ v ^ s := pow_nonneg hv0Impl.le _
  calc A * (u ^ i * v ^ j) ≤ A * (u ^ i * (v ^ s * (v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hui) (by linarith)
    _ = u ^ i * v ^ s * (A * (v ^ (mvPolynomialInProof_1020 : ℝ)) ^ (n + 1)) := by ring
    _ ≤ u ^ i * v ^ s * u ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hui hvs)
    _ = u ^ (i + (n + 1)) * v ^ s := by ring

def indicatorIdentity (lam mvPolynomialInProof_1020 : ℚ) (κ A c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ) ∧
    A * (z.2 : ℝ) ^ (mvPolynomialInProof_1020 : ℝ) ≤ z.1}

theorem existsIndicatorIdentityLam {f : BinaryPolynomial} {lam mvPolynomialInProof_1020 : ℚ} {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (htop : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀)
    (hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + mvPolynomialInProof_1020 * (m₀ 0 - m 0)) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∀ A c : ℝ, C ≤ A → C ≤ c → PerfectFieldIdealCondition f (indicatorIdentity lam mvPolynomialInProof_1020 κ A c) := by
  have hc₀ : f.coeff m₀ ≠ 0 := mem_support_iff.1 hm₀
  set a : ℝ := |(f.coeff m₀ : ℝ)| with mvPowerSeriesSlice
  have ha : 0 < a := abs_pos.2 (by exact_mod_cast hc₀)
  set M : ℝ := ∑ m ∈ f.support, |(f.coeff m : ℝ)| with infinitePlaceMult_12
  have haM : a ≤ M :=
    Finset.single_le_sum (f := fun m => |(f.coeff m : ℝ)|) (fun m _ => abs_nonneg _) hm₀
  have hM : 0 < M := ha.trans_le haM
  set δ : ℝ := a / (2 * M) with mvPolynomialEval_50
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [mvPolynomialEval_50, div_le_one (by positivity)]
    linarith
  have hDistEqBy_3 : δ * M = a / 2 := by
    rw [mvPolynomialEval_50]
    field_simp
  refine ⟨δ, δ⁻¹, hδ, (one_le_inv₀ hδ).2 hδ1, fun A c hA hc => ?_⟩
  refine ⟨|f.coeff m₀| / 2, by positivity, fun z hz m hm => ?_⟩
  obtain ⟨hz1Impl, hMatrixIdentity_239, hzcImpl, hzAImpl⟩ := hz
  have hcomapImpl : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hv1 : 1 ≤ (z.2 : ℝ) := by linarith
  have hv0Impl : 0 < (z.2 : ℝ) := by linarith
  have hu : 0 < (z.1 : ℝ) := by exact_mod_cast hz1Impl
  have hOneLeMul_7 : 1 ≤ δ * (z.2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans hzcImpl.le) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hMvPolynomialDistinct : 1 ≤ δ * A := by
    have h := mul_le_mul_of_nonneg_left hA hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hA1 : 1 ≤ A := hcomapImpl.trans hA
  set P : ℝ := (z.1 : ℝ) ^ m₀ 0 * (z.2 : ℝ) ^ m₀ 1 with lmulCharpoly_5
  have hSubmoduleIdentity_8 : ∀ m : Fin 2 →₀ ℕ, 0 ≤ (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 :=
    fun m => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg hv0Impl.le _)
  have hP : 0 ≤ P := hSubmoduleIdentity_8 m₀
  have finsuppSingle_53 : ∀ m ∈ f.support, m ≠ m₀ → (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ δ * P := by
    intro m hm hNeInProof
    have hw := htop m hm
    simp only [wt] at hw
    have hmono := hSubmoduleIdentity_8 m
    rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
    · have h1 := relBound_17 hu hv1 hA1 hzAImpl h (hleft m hm h)
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1
          ≤ (δ * A) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := le_mul_of_one_le_left hmono hMvPolynomialDistinct
        _ = δ * (A * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)) := by ring
        _ ≤ δ * P := mul_le_mul_of_nonneg_left h1 hδ.le
    · have h1 : (m 1 : ℚ) ≤ m₀ 1 := by
        rw [h] at hw
        linarith
      have h1Impl : m 1 ≤ m₀ 1 := by exact_mod_cast h1
      have h2 : m 1 < m₀ 1 := by
        refine lt_of_le_of_ne h1Impl fun h3 => hNeInProof ?_
        ext i
        fin_cases i
        · exact h
        · exact h3
      rw [h]
      exact powBoundInProof_1149 hu.le hv1 hδ.le hOneLeMul_7 h2
    · exact pullInProof hu hv1 hδ.le hδ1 hMatrixIdentity_239 h hw
  have hallImpl : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ P := by
    intro m hm
    by_cases hNeInProof : m = m₀
    · rw [hNeInProof]
    · exact (finsuppSingle_53 m hm hNeInProof).trans (mul_le_of_le_one_left hP hδ1)
  set R : ℝ := ∑ m ∈ f.support.erase m₀, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)
    with maxInProof_118
  have hR : |R| ≤ δ * M * P := by
    calc |R| ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)| * (δ * P) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨hNeInProof, hm'⟩ := Finset.mem_erase.1 hm
          rw [abs_mul, abs_of_nonneg (hSubmoduleIdentity_8 m)]
          exact mul_le_mul_of_nonneg_left (finsuppSingle_53 m hm' hNeInProof) (abs_nonneg _)
      _ = (∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)|) * (δ * P) := by rw [Finset.sum_mul]
      _ ≤ M * (δ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ = δ * M * P := by ring
  have hF : ((ev f z : ℚ) : ℝ) = (f.coeff m₀ : ℝ) * P + R := by
    rw [supportIdentity_17, ← Finset.add_sum_erase _ _ hm₀]
  have hlowImpl : a / 2 * P ≤ |((ev f z : ℚ) : ℝ)| := by
    have h1 := abs_add_le ((f.coeff m₀ : ℝ) * P + R) (-R)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hP] at h1
    rw [hF]
    have h2 : a * P - δ * M * P = a / 2 * P := by rw [hDistEqBy_3]; ring
    linarith
  have key :
      |(f.coeff m₀ : ℝ)| / 2 * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| := by
    rw [abs_of_pos hu, abs_of_pos hv0Impl]
    calc |(f.coeff m₀ : ℝ)| / 2 * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) ≤ a / 2 * P :=
          mul_le_mul_of_nonneg_left (hallImpl m hm) (by positivity)
      _ ≤ |((ev f z : ℚ) : ℝ)| := hlowImpl
  exact_mod_cast key

end NatTrailingDegreeLeOfNeZeroHleftTheory

end Arithmetic.Deduction.BinaryValues
