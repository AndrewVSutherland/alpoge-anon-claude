module
public import P.GaloisPrimeEstimates.ExponentialGrids.IcoLeExp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.HcposHceilTheory

private theorem expStrictBound_5 {β h μ : ℝ} (hβ : 0 < β) (hh : 0 < h) (hμ : 0 < μ) :
    β * Real.exp ((⌊Real.log (μ / β) / h⌋ : ℝ) * h) ≤ μ ∧
      μ < β * Real.exp (((⌊Real.log (μ / β) / h⌋ : ℝ) + 1) * h) := by
  set t := ⌊Real.log (μ / β) / h⌋
  have h1 : (t : ℝ) ≤ Real.log (μ / β) / h := Int.floor_le _
  have h2 : Real.log (μ / β) / h < (t : ℝ) + 1 := Int.lt_floor_add_one _
  have hμβ : 0 < μ / β := div_pos hμ hβ
  constructor
  · have h3 : (t : ℝ) * h ≤ Real.log (μ / β) := by rwa [le_div_iff₀ hh] at h1
    have h4 := Real.exp_le_exp.mpr h3
    rw [Real.exp_log hμβ, le_div_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp ((t : ℝ) * h))]
  · have h3 : Real.log (μ / β) < ((t : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at h2
    have h4 := Real.exp_lt_exp.mpr h3
    rw [Real.exp_log hμβ, div_lt_iff₀ hβ] at h4
    linarith [mul_comm β (Real.exp (((t : ℝ) + 1) * h))]

private theorem addBound_611 {η h : ℝ} (hη : 0 < η) (hh : 0 < h) :
    η ≤ (icc_2 η h : ℝ) * h ∧ (icc_2 η h : ℝ) * h ≤ η + h := by
  have h1 : η / h ≤ (icc_2 η h : ℝ) := Nat.le_ceil _
  have h2 : (icc_2 η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · rwa [div_le_iff₀ hh] at h1
  · have h3 : (icc_2 η h : ℝ) * h < (η / h + 1) * h := mul_lt_mul_of_pos_right h2 hh
    have h4 : (η / h + 1) * h = η + h := by field_simp
    linarith

private theorem expLePow_9 {η : ℝ} (hη : 0 < η) (existsCongr : η ≤ 1 / 5) : Real.exp (-η) ≤ 1 - η / 4 := by
  have hpos := Real.exp_pos (-η)
  have hexpImpl : Real.exp (-η) * (1 + η) ≤ 1 := by
    calc Real.exp (-η) * (1 + η) ≤ Real.exp (-η) * Real.exp η := by
          gcongr; linarith [Real.add_one_le_exp η]
      _ = 1 := by rw [← Real.exp_add]; simp
  by_contra hNeInProof
  push Not at hNeInProof
  have h1 : (1 - η / 4) * (1 + η) < Real.exp (-η) * (1 + η) := mul_lt_mul_of_pos_right hNeInProof (by linarith)
  nlinarith

private theorem expEqZero_8 {e : ℝ → ℝ} {η h β μ : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : (icc_2 η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j|) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  obtain ⟨hlo, hhi⟩ := expStrictBound_5 hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋
  by_contra hNeInProof
  have hx := he.supp _ hNeInProof
  rw [Set.mem_Ioo] at hx
  have hE : 0 < β * Real.exp ((j : ℝ) * h) := by positivity
  obtain ⟨hρ, -⟩ := addBound_611 hη hh
  have hExpEqBy_46 : Real.exp (((t : ℝ) - j) * h) ≤ μ / (β * Real.exp ((j : ℝ) * h)) := by
    rw [le_div_iff₀ hE]
    calc Real.exp (((t : ℝ) - j) * h) * (β * Real.exp ((j : ℝ) * h))
        = β * Real.exp (((t : ℝ) - j) * h + (j : ℝ) * h) := by rw [Real.exp_add]; ring
      _ = β * Real.exp ((t : ℝ) * h) := by rw [show ((t : ℝ) - j) * h + (j : ℝ) * h = (t : ℝ) * h by ring]
      _ ≤ μ := hlo
  have hExpEqBy_65 : μ / (β * Real.exp ((j : ℝ) * h)) < Real.exp (((t : ℝ) - j + 1) * h) := by
    rw [div_lt_iff₀ hE]
    calc μ < β * Real.exp (((t : ℝ) + 1) * h) := hhi
      _ = β * Real.exp (((t : ℝ) - j + 1) * h + (j : ℝ) * h) := by
          rw [show ((t : ℝ) - j + 1) * h + (j : ℝ) * h = ((t : ℝ) + 1) * h by ring]
      _ = Real.exp (((t : ℝ) - j + 1) * h) * (β * Real.exp ((j : ℝ) * h)) := by rw [Real.exp_add]; ring
  rcases lt_abs.mp hj with h1 | h1
  · have h2 : (icc_2 η h : ℤ) + 1 ≤ t - j := h1
    have h3 : (icc_2 η h : ℝ) + 1 ≤ (t : ℝ) - j := by exact_mod_cast h2
    have h4 : ((icc_2 η h : ℝ) + 1) * h ≤ ((t : ℝ) - j) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 := Real.add_one_le_exp (((t : ℝ) - j) * h)
    nlinarith
  · have h2 : t - j + 1 ≤ -(icc_2 η h : ℤ) := by omega
    have h3 : (t : ℝ) - j + 1 ≤ -(icc_2 η h : ℝ) := by exact_mod_cast h2
    have h4 : ((t : ℝ) - j + 1) * h ≤ -(icc_2 η h : ℝ) * h := mul_le_mul_of_nonneg_right h3 hh.le
    have h5 : Real.exp (((t : ℝ) - j + 1) * h) ≤ Real.exp (-η) := Real.exp_le_exp.mpr (by linarith)
    have h6Impl := expLePow_9 hη existsCongr
    linarith

private theorem expEqZero_4 {e : ℝ → ℝ} {η h β μ : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hβ : 0 < β) (hμ : 0 < μ) {j : ℤ}
    (hj : j ∉ Finset.Icc (⌊Real.log (μ / β) / h⌋ - icc_2 η h) (⌊Real.log (μ / β) / h⌋ + icc_2 η h)) :
    e (μ / (β * Real.exp ((j : ℝ) * h))) - expInProof_49 e h (⌊Real.log (μ / β) / h⌋ - j) = 0 := by
  have hfarImpl : (icc_2 η h : ℤ) < |⌊Real.log (μ / β) / h⌋ - j| := by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rw [lt_abs]
    omega
  rw [expEqZero_8 he hη existsCongr hh hβ hμ hfarImpl, valueEqZero_419 he hη existsCongr hh hfarImpl, sub_zero]

private theorem logEqIco {e : ℝ → ℝ} {η h β μ : ℝ} (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    logInProof_12 e η h β j₁ j₂ μ =
      (∑ j ∈ Finset.Ico j₁ j₂, expInProof_49 e h (⌊Real.log (μ / β) / h⌋ - j)) / iccExp e η h := by
  simp only [logInProof_12, hμ, ↓reduceIte, icoExp]

private theorem expEqZero_5 {e : ℝ → ℝ} {η h β μ : ℝ} (he : ContDiffTsupportCondition η e) (existsCongr : η ≤ 1 / 5)
    (hβ : 0 < β) (hμ : μ ≤ 0) (j : ℤ) : e (μ / (β * Real.exp ((j : ℝ) * h))) = 0 := by
  by_contra hNeInProof
  have h1 := (he.supp _ hNeInProof).1
  have h2 : μ / (β * Real.exp ((j : ℝ) * h)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hμ (by positivity)
  linarith

private theorem icoExp_3 {e : ℝ → ℝ} {η h β μ : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (hμ : 0 < μ) (j₁ j₂ : ℤ) :
    |∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - expInProof_49 e h (⌊Real.log (μ / β) / h⌋ - j))| ≤
      (2 * (icc_2 η h : ℝ) + 1) * (5 * h / η) := by
  obtain ⟨hlo, hhi⟩ := expStrictBound_5 hβ hh hμ
  set t := ⌊Real.log (μ / β) / h⌋ with ht
  set ρ := icc_2 η h with hρ
  set D : ℤ → ℝ := fun j => e (μ / (β * Real.exp ((j : ℝ) * h))) - expInProof_49 e h (t - j) with hD
  have hsub : ∑ j ∈ Finset.Ico j₁ j₂, D j =
      ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · exact expEqZero_4 he hη existsCongr hh hβ hμ hj
  have hmem : μ ∈ Set.Icc (β * Real.exp ((t : ℝ) * h)) (β * Real.exp (((t : ℝ) + 1) * h)) := ⟨hlo, hhi.le⟩
  have hcard : ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card ≤ 2 * ρ + 1 := by
    calc ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card
        ≤ (Finset.Icc (t - ρ) (t + ρ)).card := Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      _ = 2 * ρ + 1 := by rw [Int.card_Icc]; omega
  change |∑ j ∈ Finset.Ico j₁ j₂, D j| ≤ _
  rw [hsub]
  calc |∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), D j|
      ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), |D j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ (Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ)), 5 * h / η :=
        Finset.sum_le_sum fun j _ => expHh he hη existsCongr hh hh' hβ hmem
    _ = ((Finset.Ico j₁ j₂).filter (fun j => j ∈ Finset.Icc (t - ρ) (t + ρ))).card * (5 * h / η) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (ρ : ℝ) + 1) * (5 * h / η) := by
        gcongr
        exact_mod_cast hcard

theorem icoExp_2 {e : ℝ → ℝ} {η h β : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ) :
    |∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / iccExp e η h - logInProof_12 e η h β j₁ j₂ μ| ≤
      550 * h / η := by
  have hS0 : η / (50 * h) ≤ iccExp e η h := mulBoundInProof_57 he hη existsCongr hh hh'
  have hSPos : 0 < iccExp e η h := lt_of_lt_of_le (by positivity) hS0
  rcases le_or_gt μ 0 with hμ | hμ
  · have hm : logInProof_12 e η h β j₁ j₂ μ = 0 := by simp [logInProof_12, not_lt.mpr hμ]
    simp only [expEqZero_5 he existsCongr hβ hμ,         zero_div, Finset.sum_const_zero, hm, sub_zero, abs_zero]
    positivity
  · rw [logEqIco hμ, ← Finset.sum_div, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos hSPos]
    have key := icoExp_3 he hη existsCongr hh hh' hβ hμ j₁ j₂
    obtain ⟨-, relsInProof⟩ := addBound_611 hη hh
    have depInProof_131 : h * 15 ≤ η := by nlinarith
    have hnum : 0 ≤ (2 * (icc_2 η h : ℝ) + 1) * (5 * h / η) := by positivity
    calc _ ≤ (2 * (icc_2 η h : ℝ) + 1) * (5 * h / η) / iccExp e η h := by gcongr
      _ ≤ (2 * (icc_2 η h : ℝ) + 1) * (5 * h / η) / (η / (50 * h)) :=
          div_le_div_of_nonneg_left hnum (by positivity) hS0
      _ ≤ 550 * h / η := by
          rw [div_le_iff₀ (by positivity)]
          have e1 : 550 * h / η * (η / (50 * h)) = 11 := by field_simp; ring
          have e2 : (2 * (icc_2 η h : ℝ) + 1) * (5 * h / η) = 5 * (2 * ((icc_2 η h : ℝ) * h) + h) / η := by
            field_simp
          rw [e1, e2, div_le_iff₀ hη]
          nlinarith

theorem iccMembership_3 {e : ℝ → ℝ} {η h β : ℝ} (he : ContDiffTsupportCondition η e) (hη : 0 < η) (existsCongr : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (hβ : 0 < β) (j₁ j₂ : ℤ) (μ : ℝ)
    (hNeInProof : ∑ j ∈ Finset.Ico j₁ j₂, e (μ / (β * Real.exp ((j : ℝ) * h))) / iccExp e η h ≠ logInProof_12 e η h β j₁ j₂ μ) :
    μ ∈ Set.Icc (β * Real.exp (((j₁ : ℝ) - icc_2 η h) * h)) (β * Real.exp (((j₂ : ℝ) + icc_2 η h) * h)) := by
  rcases le_or_gt μ 0 with hμ | hμ
  · exfalso
    apply hNeInProof
    have hm : logInProof_12 e η h β j₁ j₂ μ = 0 := by simp [logInProof_12, not_lt.mpr hμ]
    simp only [expEqZero_5 he existsCongr hβ hμ, zero_div, Finset.sum_const_zero, hm]
  · obtain ⟨hlo, hhi⟩ := expStrictBound_5 hβ hh hμ
    rw [logEqIco hμ, ← Finset.sum_div] at hNeInProof
    have hD : ∑ j ∈ Finset.Ico j₁ j₂,
        (e (μ / (β * Real.exp ((j : ℝ) * h))) - expInProof_49 e h (⌊Real.log (μ / β) / h⌋ - j)) ≠ 0 := by
      intro h0
      apply hNeInProof
      rw [Finset.sum_sub_distrib, sub_eq_zero] at h0
      rw [h0]
    obtain ⟨j, hj, hDj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    have hCardLeCardIdentity : j ∈ Finset.Icc (⌊Real.log (μ / β) / h⌋ - icc_2 η h) (⌊Real.log (μ / β) / h⌋ + icc_2 η h) := by
      by_contra hnot
      exact hDj (expEqZero_4 he hη existsCongr hh hβ hμ hnot)
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc] at hCardLeCardIdentity
    set t := ⌊Real.log (μ / β) / h⌋
    have h1 : (j₁ : ℝ) - icc_2 η h ≤ (t : ℝ) := by
      have h3 : j₁ - (icc_2 η h : ℤ) ≤ t := by omega
      exact_mod_cast h3
    have h2 : (t : ℝ) + 1 ≤ (j₂ : ℝ) + icc_2 η h := by
      have h3 : t + 1 ≤ j₂ + (icc_2 η h : ℤ) := by omega
      exact_mod_cast h3
    constructor
    · calc β * Real.exp (((j₁ : ℝ) - icc_2 η h) * h) ≤ β * Real.exp ((t : ℝ) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 hh.le)) hβ.le
        _ ≤ μ := hlo
    · calc μ ≤ β * Real.exp (((t : ℝ) + 1) * h) := hhi.le
        _ ≤ β * Real.exp (((j₂ : ℝ) + icc_2 η h) * h) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hh.le)) hβ.le

end ZeroFreeHalfPlane.HcposHceilTheory
