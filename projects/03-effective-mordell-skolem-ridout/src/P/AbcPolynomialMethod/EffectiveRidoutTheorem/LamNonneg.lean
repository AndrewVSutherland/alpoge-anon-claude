module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.MinConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open MvPolynomial

theorem lamNonneg_9 (matrixCondition_92 : ArithmeticRothCondition_48) {n d k r K h e t₀ : ℕ} {κ β logInProof_23 la lm lieSubalgebraLieSpan G J lam s : ℝ}
    (hG : ArithmeticRothCondition_9 n d k r K h e t₀ (κ + β) β) (hlH : 0 < logInProof_23) (hJImpl : J = 4 * ((d : ℝ) + 2) * logInProof_23)
    (hlam : lam = logInProof_23 / J) (hs : s = 1 / ((K : ℝ) + e)) (hLamNeZero : 0 ≤ la) (hla : 2 * k * la ≤ logInProof_23) (hLmNonneg : 0 ≤ lm)
    (hlm : lm ≤ d * (1 + s) * logInProof_23) (hlu : logInProof_23 - la ≤ lieSubalgebraLieSpan) (subgroupInProof_125 : lm - la - (d - κ) * logInProof_23 + 3 / 2 * β * logInProof_23 ≤ G) :
    0 ≤ lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) ∧
      lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) + 1 / k ≤
        (K * lieSubalgebraLieSpan + ((t₀ : ℝ) - 2) * G) / J := by
  obtain ⟨-, ht₀, hzeroZMOD, hn, -, -, hKBound_3, hdk, hrk, -, hdt, -, -, hnr, -, hlowImpl⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hAddIdentity_59 : (K : ℝ) + e ≤ k := by exact_mod_cast hKBound_3
  have hAddIdentity_47 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have hPowIdentity_282 : 2 * (r : ℝ) ^ 2 + 7 ≤ k := by exact_mod_cast hrk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hLe_111 : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hdt' : (d : ℝ) * ((t₀ : ℝ) - 1) ≤ K + e := by
    have h := hdt
    have h1 : 1 ≤ t₀ := by omega
    have : ((d * (t₀ - 1) : ℕ) : ℝ) ≤ ((K + e : ℕ) : ℝ) := by exact_mod_cast h
    push_cast [Nat.cast_sub h1] at this
    exact this
  have hIdealEqBy : 0 < J := by rw [hJImpl]; positivity
  have hLamEqLeMulOfOneLeRight : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJImpl]; field_simp
  have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hsk : 1 / (k : ℝ) ≤ s := by
    rw [hs]; exact one_div_le_one_div_of_le (by linarith) hAddIdentity_59
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hHdt : (r : ℝ) ≤ k := by nlinarith
  have hIntermediateFieldEqBy_2 : 1 / (k : ℝ) ≤ β := by
    have h2 : 2 * (1 : ℝ) * 1 ≤ β * r := by
      have : 2 * (1 : ℝ) * 1 ≤ 2 * (n : ℝ) * ((d : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
        nlinarith
      exact_mod_cast (le_trans this (by exact_mod_cast hnr))
    have filterInProof_54 : 0 ≤ β := by
      by_contra hb; push_neg at hb; nlinarith
    rw [div_le_iff₀ hk0Impl]
    nlinarith
  have hValueNonneg_21 : 0 ≤ la / logInProof_23 := div_nonneg hLamNeZero hlH.le
  have hη : la / logInProof_23 ≤ 1 / (2 * k) := by
    rw [div_le_div_iff₀ hlH (by positivity)]; linarith
  have hLe_63 : la / logInProof_23 ≤ β / 2 := by
    calc la / logInProof_23 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ β / 2 := by linarith
  have hSupportMembership_2 : la / logInProof_23 ≤ s / 2 := by
    calc la / logInProof_23 ≤ 1 / (2 * k) := hη
      _ = (1 / (k : ℝ)) / 2 := by field_simp
      _ ≤ s / 2 := by linarith
  have hM0Impl : 0 ≤ lm / logInProof_23 := div_nonneg hLmNonneg hlH.le
  have hM : lm / logInProof_23 ≤ (1 + s) * d := by
    rw [div_le_iff₀ hlH]; linarith
  have hMulEqMulLeMulOfNonnegLeft_6 : (1 - la / logInProof_23) * logInProof_23 ≤ lieSubalgebraLieSpan := by
    have : (1 - la / logInProof_23) * logInProof_23 = logInProof_23 - la := by field_simp
    rw [this]; exact hlu
  have hG' : (lm / logInProof_23 - la / logInProof_23 - (d - (κ + β)) + β / 2) * logInProof_23 ≤ G := by
    have : (lm / logInProof_23 - la / logInProof_23 - (d - (κ + β)) + β / 2) * logInProof_23 = lm - la - (d - κ) * logInProof_23 + 3 / 2 * β * logInProof_23 := by
      field_simp; ring
    rw [this]; exact subgroupInProof_125
  have hmainImpl := matrixCondition_92 d K e t₀ k (κ + β) β (la / logInProof_23) s logInProof_23 (lm / logInProof_23) lieSubalgebraLieSpan G (by omega) hs hValueNonneg_21 hLe_63 hSupportMembership_2 hlH.le hM0Impl
    hM ht₀ (by exact_mod_cast hk0Impl) hMulEqMulLeMulOfNonnegLeft_6 hG' hlowImpl
  have hsdImpl : (0 : ℝ) ≤ (1 + s) * d := by positivity
  refine ⟨mul_nonneg hLamNonneg_2 ?_, ?_⟩
  · have h1 : ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23) ≤ ((t₀ : ℝ) - 1) * ((1 + s) * d) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : ((t₀ : ℝ) - 1) * ((1 + s) * d) ≤ (1 + s) * (K + e) := by
      have : ((t₀ : ℝ) - 1) * ((1 + s) * d) = (1 + s) * ((d : ℝ) * ((t₀ : ℝ) - 1)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hdt' (by linarith)
    linarith
  · rw [le_div_iff₀ hIdealEqBy]
    have hLamEqFieldSimp : lam * J = logInProof_23 := by rw [hlam]; field_simp
    have hKLeJ : 1 / (k : ℝ) * J = 4 * ((d : ℝ) + 2) * logInProof_23 / k := by rw [hJImpl]; field_simp
    have : (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) + 1 / k) * J =
        (1 + s) * (K + e) * logInProof_23 - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23) * logInProof_23 + 4 * ((d : ℝ) + 2) * logInProof_23 / k := by
      rw [add_mul, hKLeJ]
      have : lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) * J =
          (lam * J) * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / logInProof_23)) := by ring
      rw [this, hLamEqFieldSimp]; ring
    rw [this]
    exact hmainImpl

theorem lamNonneg_6 {n d k r K h e t₀ : ℕ} {κ β logInProof_23 lx ly J lam s : ℝ} (hG : ArithmeticRothCondition_9 n d k r K h e t₀ κ β)
    (hlH : 0 < logInProof_23) (hLogLeLx : logInProof_23 ≤ lx) (hLogBound_51 : logInProof_23 ≤ ly) (hJImpl : J = 4 * ((d : ℝ) + 2) * logInProof_23) (hlam : lam = logInProof_23 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧
      lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h : ℕ) * (ly / J) := by
  obtain ⟨hh, -, hzeroZMOD, -, -, -, -, hdk, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hAddEqHzeroZMOD : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast hzeroZMOD
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hAddIdentity_47 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have hIdealEqBy : 0 < J := by rw [hJImpl]; positivity
  have hLamEqLeMulOfOneLeRight : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [hlam, hJImpl]; field_simp
  have hLamNonneg_2 : 0 ≤ lam := by rw [hLamEqLeMulOfOneLeRight]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hSBound_4 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) hAddEqHzeroZMOD
  refine ⟨mul_nonneg hLamNonneg_2 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogLeLx hIdealEqBy.le
  have hy : lam ≤ ly / J := by rw [hlam]; exact div_le_div_of_nonneg_right hLogBound_51 hIdealEqBy.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hy3Impl : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
  have hslImpl : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hSBound_4 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) hAddIdentity_47
      _ = 1 * lam := by rw [hLamEqLeMulOfOneLeRight, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' hLamNonneg_2
  push_cast at hx3 hy3Impl ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end Arithmetic.Roth
