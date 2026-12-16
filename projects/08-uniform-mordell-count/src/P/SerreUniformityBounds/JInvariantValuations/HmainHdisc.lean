module
public import P.SerreUniformityBounds.JInvariantValuations.RelativeInequalityAtCondition
public import P.SerreUniformityBounds.JInvariantValuations.Arithmetic

@[expose] public section

namespace Corollaries

open AbcStatement NumberField Real Module Height

private theorem logHeightLeFinrank_52 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (2 : F) ≤ finrank ℚ F * log 2 := by
  have h := logHeight₁_add_le (1 : F) 1
  rw [totalWeight_eq_finrank, one_add_one_eq_two] at h
  simpa using h

private theorem logHeightLeFinrank_47 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (3 : F) ≤ 2 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_add_le (2 : F) 1
  rw [totalWeight_eq_finrank, show (2 : F) + 1 = 3 by norm_num] at h
  have h2 := logHeightLeFinrank_52 F
  simp only [logHeight₁_one, add_zero] at h
  linarith

private theorem heightLeFinrank_7 (F : Type) [Field F] [NumberField F] :
    logHeight₁ (1728 : F) ≤ 12 * (finrank ℚ F * log 2) := by
  have h := logHeight₁_mul_le ((2 : F) ^ 6) ((3 : F) ^ 3)
  rw [show (2 : F) ^ 6 * 3 ^ 3 = 1728 by norm_num, logHeight₁_pow, logHeight₁_pow] at h
  have h2 := logHeightLeFinrank_52 F
  have h3 := logHeightLeFinrank_47 F
  push_cast at h
  linarith

private theorem addBound_542 {F : Type} [Field F] [NumberField F] (x : F) :
    ht x ≤ ht (x / 1728) + 9 := by
  have hNeInProof : (1728 : F) ≠ 0 := by norm_num
  have h := logHeight₁_mul_le (x / 1728) 1728
  rw [div_mul_cancel₀ x hNeInProof] at h
  have h1 := heightLeFinrank_7 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hl := Real.log_two_lt_d9
  unfold ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  nlinarith

private theorem addBoundLe_4 {F : Type} [Field F] [NumberField F] (x : F)
    (hx : x / 1728 = 0 ∨ x / 1728 = 1) : ht x ≤ 9 := by
  have h := addBound_542 x
  rcases hx with hx | hx <;> rw [hx] at h <;> simpa [ht] using h

private theorem xLePow_37 (c γ : ℕ) (x : ℝ) (hx : 1 ≤ x)
    (h : x ≤ c * 2 ^ γ * log x ^ (21 * γ)) :
    x ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := by
  rcases Nat.eq_zero_or_pos γ with hγ | hγ
  · subst hγ
    simp only [pow_zero, mul_one, Nat.mul_zero] at h ⊢
    nlinarith
  have hn : (0 : ℝ) < 42 * γ := by positivity
  have hLogNonneg : 0 ≤ log x := Real.log_nonneg hx
  have differentiableOnEqExp : log x ≤ 42 * γ * x ^ (1 / (42 * γ : ℝ)) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x)
      (by positivity : (0 : ℝ) < 1 / (42 * γ))
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have hrtImpl : (x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) = √x := by
    rw [← Real.rpow_mul_natCast (by linarith), Real.sqrt_eq_rpow]
    congr 1
    push_cast
    field_simp
    ring
  have hpowImpl : log x ^ (21 * γ) ≤ (42 * γ : ℝ) ^ (21 * γ) * √x := by
    calc log x ^ (21 * γ) ≤ (42 * γ * x ^ (1 / (42 * γ : ℝ))) ^ (21 * γ) := by gcongr
      _ = (42 * γ : ℝ) ^ (21 * γ) * √x := by rw [mul_pow, hrtImpl]
  set K : ℝ := c * 2 ^ γ * (42 * γ) ^ (21 * γ) with hK
  have hxK : x ≤ K * √x := by
    calc x ≤ c * 2 ^ γ * log x ^ (21 * γ) := h
      _ ≤ c * 2 ^ γ * ((42 * γ : ℝ) ^ (21 * γ) * √x) := by gcongr
      _ = K * √x := by rw [hK]; ring
  have hs : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  have hsK : √x ≤ K := by nlinarith
  calc x = √x ^ 2 := by rw [sq, hsq]
    _ ≤ K ^ 2 := by gcongr


private theorem logBound_555 (hS : NumberFieldWeierstrassCurveCondition_26) (c γ d : ℕ) (A : ℝ)
    (hE : NumberFieldWeierstrassCurveCondition_16 c γ) (hA : RelativeInequalityAt d (1 / 100) A) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hValueNonneg_31 : PeriodPairLatticeCondition_2 W)
    (hp : p.Prime) (hT : corollariesInProof_4 ≤ p) (hdpImpl : 720 * finrank ℚ F < p)
    (hbig : ¬ ZModMatrixCondition W p) :
    (p : ℝ) ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ := by
  obtain ⟨B, hBdefImpl⟩ : ∃ B : ℝ, |A| * (1 + log |(discr F : ℝ)|) = B := ⟨_, rfl⟩
  have hD : 0 ≤ log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hB0 : 0 ≤ B := by rw [← hBdefImpl]; positivity
  have hAB : A * (1 + log |(discr F : ℝ)|) ≤ B := by
    rw [← hBdefImpl]; exact mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  rw [mul_assoc 100 |A|, hBdefImpl]
  have hK0 : 0 ≤ ((c : ℝ) * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 := sq_nonneg _
  have hL0Impl : 0 ≤ (c : ℝ) * (2 * (d + 100 * B)) ^ γ := by positivity
  have hValuationIdentity_2 := hS F W p hΔ hp hT hdpImpl hbig
  clear hT hS
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have hPBound_5 : (8 : ℝ) ≤ p := by exact_mod_cast (by omega : 8 ≤ p)
  have hL : 2 ≤ log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    calc exp 2 = exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 2 := by gcongr
      _ ≤ 8 := by norm_num
      _ ≤ p := hPBound_5
  have frameInProof_5 : 16 ≤ log p ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hL 4]
  have hLogEqBy_138 : 2 ^ 17 * log p ^ 4 ≤ log p ^ 21 := by
    rw [show log p ^ 21 = log p ^ 17 * log p ^ 4 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 17) (by positivity)
  have hh : ht (jInv W) ≤ log p ^ 21 + 100 * B := by
    rcases hValuationIdentity_2 with h | h
    · linarith
    · by_cases hx : jInv W / 1728 = 0 ∨ jInv W / 1728 = 1
      · have := addBoundLe_4 (jInv W) hx
        linarith
      · push Not at hx
        have isIntegralInProof_181 := hA F hd (jInv W / 1728) hx.1 hx.2
        have hdivImpl := addBound_542 (jInv W)
        linarith
  have listHeightLog : 0 ≤ ht (jInv W) := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hDiscrRat := hE F W p hΔ hValueNonneg_31 hp hbig
  rw [hd] at hDiscrRat
  have hsum : (d : ℝ) + ht (jInv W) ≤ 2 * max ((d : ℝ) + 100 * B) (log p ^ 21) := by
    linarith [le_max_left ((d : ℝ) + 100 * B) (log p ^ 21),
      le_max_right ((d : ℝ) + 100 * B) (log p ^ 21)]
  have hpowImpl : (p : ℝ) ≤ c * (2 * max ((d : ℝ) + 100 * B) (log p ^ 21)) ^ γ :=
    hDiscrRat.trans (by gcongr)
  rcases le_total (log p ^ 21) ((d : ℝ) + 100 * B) with hMN | hMN
  · rw [max_eq_left hMN] at hpowImpl
    linarith
  · rw [max_eq_right hMN, mul_pow, ← pow_mul, mul_comm 21 γ] at hpowImpl
    have h2 : (p : ℝ) ≤ c * 2 ^ γ * log p ^ (21 * γ) := by rw [mul_comm 21 γ]; linarith
    have := xLePow_37 c γ p (by linarith) h2
    linarith

private theorem leTransLe_3 : 20 ≤ corollariesInProof_38 := by
  have h : AddOrderOfEqPrimeZmultiplesTheory.arithmeticInProof_50 3 ≤ corollariesInProof_38 := by
    rw [AddOrderOfEqPrimeZmultiplesTheory.corollariesEqArithmetic_3]
    exact AddOrderOfEqPrimeZmultiplesTheory.powLePowRightLe (by norm_num)
  have h3 : AddOrderOfEqPrimeZmultiplesTheory.arithmeticInProof_50 3 = 256 := by norm_num [AddOrderOfEqPrimeZmultiplesTheory.arithmeticInProof_50]
  rw [h3] at h
  exact le_trans (by norm_num) h

private theorem logBound_373 (n : ℕ) (hn : 1 ≤ n) : log n ≤ Nat.log 2 n + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : log n < (Nat.log 2 n + 1 : ℕ) * log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log hn0Impl (by exact_mod_cast hlt)
  have hl2Impl := Real.log_two_lt_d9
  have hAlgebraMapNeZero : 0 < log 2 := Real.log_pos (by norm_num)
  push_cast at h1
  have : ((Nat.log 2 n : ℝ) + 1) * log 2 ≤ (Nat.log 2 n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ Nat.log 2 n + 1 := by positivity
    nlinarith
  linarith

private theorem mulLeLog_16 (c γ d A D : ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) :
    720 * d ≤ c * (2 * (d + 100 * A * (2 + Nat.log 2 D))) ^ γ := by
  set x := 2 * (d + 100 * A * (2 + Nat.log 2 D))
  have hx : 2 * d ≤ x := by omega
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · have : d = 0 := by omega
    simp [this]
  have hIntermediateFieldEqBy_3 : x ≤ x ^ γ := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ γ := Nat.pow_le_pow_right hpos hγ
  calc 720 * d = 360 * (2 * d) := by ring
    _ ≤ c * x ^ γ := Nat.mul_le_mul hc (hx.trans hIntermediateFieldEqBy_3)

private theorem pLeFinrank_2 (hS : NumberFieldWeierstrassCurveCondition_26) (c γ : ℕ)
    (A : ℕ → ℕ) (hc : 360 ≤ c) (hγ : 1 ≤ γ) (hE : NumberFieldWeierstrassCurveCondition_16 c γ)
    (hA : ∀ d, RelativeInequalityAt d (1 / 100) (A d)) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) (hΔ : W.Δ ≠ 0) (hValueNonneg_31 : PeriodPairLatticeCondition_2 W) (hp : p.Prime)
    (hbig : ¬ ZModMatrixCondition W p) :
    p ≤ explicitInequalities_3 c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
  set d := finrank ℚ F with hd
  set D := (discr F).natAbs with denInProof_12
  have hlast := mulLeLog_16 c γ d (A d) D hc hγ
  have hcTImpl : corollariesInProof_4 ≤ corollariesInProof_38 := AddOrderOfEqPrimeZmultiplesTheory.corollariesBound
  unfold explicitInequalities_3
  generalize corollariesInProof_38 = T at hcTImpl ⊢
  by_cases expInProof_151 : corollariesInProof_4 ≤ p ∧ 720 * d < p
  swap
  · rw [not_and_or] at expInProof_151
    rcases expInProof_151 with h | h
    · omega
    · push Not at h
      omega
  obtain ⟨hT, hdpImpl⟩ := expInProof_151
  have hRealEqTrue := logBound_555 hS c γ d (A d) hE (hA d) F hd.symm W p hΔ hValueNonneg_31 hp hT hdpImpl hbig
  clear hT hcTImpl
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (by simpa [denInProof_12] using discr_ne_zero F)
  have hDiscrIdentity : |(discr F : ℝ)| = (D : ℝ) := by
    rw [denInProof_12, Nat.cast_natAbs, Int.cast_abs]
  have differentiableOnEqExp := logBound_373 D hD1
  rw [hDiscrIdentity, abs_of_nonneg (Nat.cast_nonneg _)] at hRealEqTrue
  have hmono : (c : ℝ) * (2 * (d + 100 * (A d : ℝ) * (1 + log D))) ^ γ ≤
      c * (2 * (d + 100 * (A d : ℝ) * (2 + Nat.log 2 D))) ^ γ := by
    have h1 : 0 ≤ 1 + log (D : ℝ) :=
      add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hD1))
    gcongr _ * (2 * (_ + _ * ?_)) ^ _
    linarith
  have hcast : (p : ℝ) ≤ ((T + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
      c * (2 * (d + 100 * A d * (2 + Nat.log 2 D))) ^ γ : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ T + 120 * d + 1 := by positivity
    linarith
  exact_mod_cast hcast

public theorem hmainHdisc : RelativeInequalityAtCondition_4 := by
  intro hS fullCondition_67 c γ A hc hγ hE hA
  have hmainImpl : NumberFieldWeierstrassCurveCondition_4 (fun d D => explicitInequalities_3 c γ d (A d) D) := by
    intro F _ _ W p hΔ hValueNonneg_31 hp hlt hdisc
    have memComplSingletonIff : 20 ≤ p := by
      have : 20 ≤ explicitInequalities_3 c γ (finrank ℚ F) (A (finrank ℚ F)) (discr F).natAbs := by
        have h3 := leTransLe_3
        unfold explicitInequalities_3
        generalize corollariesInProof_38 = T at h3 ⊢
        omega
      exact le_of_lt (lt_of_le_of_lt this hlt)
    refine fullCondition_67 F W p hΔ hp memComplSingletonIff hdisc ?_
    by_contra hbig
    have := pLeFinrank_2 hS c γ A hc hγ hE hA F W p hΔ hValueNonneg_31 hp hbig
    exact absurd hlt (not_lt.mpr this)
  refine ⟨hmainImpl, ?_⟩
  intro W p hΔ hValueNonneg_31 hp hlt
  have hd : finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hD : (discr ℚ).natAbs = 1 := by rw [discr_rat]; rfl
  refine hmainImpl ℚ W p hΔ hValueNonneg_31 hp (by simpa [hd, hD] using hlt) ?_
  rw [discr_rat]
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.one_lt.ne' (by exact_mod_cast this)

end Corollaries
