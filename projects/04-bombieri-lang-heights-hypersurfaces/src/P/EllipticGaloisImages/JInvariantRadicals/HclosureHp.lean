module
public import P.EllipticGaloisImages.JInvariantRadicals.CorollariesCondition
public import P.EllipticGaloisImages.JInvariantRadicals.NumberFieldLogIdealCondition
public import P.EllipticGaloisImages.JInvariantRadicals.LogBound2
public import P.EllipticGaloisImages.JInvariantRadicals.LogIdealBound2
public import P.EllipticGaloisImages.JInvariantRadicals.LogIdealBound
public import P.EllipticGaloisImages.JInvariantRadicals.UnfoldFinsumCongrEq
public import P.EllipticGaloisImages.JInvariantRadicals.AddLeLog
public import P.EllipticGaloisImages.JInvariantRadicals.AddLtLog
public import P.EllipticGaloisImages.JInvariantRadicals.MaxLePow
public import P.EllipticGaloisImages.JInvariantRadicals.LogLtPow

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem powLeMax_12 {d : ℕ} (hd : 1 ≤ d) {D κ c h : ℝ} (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ < 6 / 5) (hc : 0 ≤ c) (hh : 0 ≤ h) {p : ℕ} (hprime : p.Prime)
    (hp : corollariesInProof_12 d D κ c < p) (hH : h + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)) :
    ¬ (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * d * maxInProof_11 d D h * (h + log p ^ 3) := by
  intro hF
  obtain ⟨-, -, -, expInProof_151⟩ := addLtLog hd hD hκ₁ hκ hc hp
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := oneLeLog_14 hprime hη₁ expInProof_151
  have hY : 1 ≤ ((1 + c) / (1 - 5 * κ / 6)) ^ 2 :=
    one_le_pow₀ ((one_le_div hη).2 (by linarith))
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hPowEqLeSelfPow_36 : (d : ℝ) ≤ (d : ℝ) ^ 6 := le_self_pow₀ hd₁ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hX' : (d : ℝ) ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    calc (d : ℝ) = d * 1 * 1 * 1 := by ring
      _ ≤ (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by gcongr
  have hX : 10 ^ 50 * (d : ℝ) ≤
      10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2 := by
    nlinarith
  have hCardBound_12 := maxLePow_7 hd hD hc hη hη₁ hh hL hH
  have hMatrixBound := logLtPow hd hX (p := p) hp
  linarith

theorem logDivNonneg (hC : NumberFieldLogIdealCondition) : NumberFieldPrimeCondition_3 := by
  intro F _ _ κ c hκ₁ hκ hc habc j p hp expInProof_151 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := oneLeLog_14 hp hη₁ expInProof_151
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := logIdentity_37 (F := F) 1728
        push_cast at h
        rw [h]
    have h8Impl := logStrictBound_2
    rw [le_div_iff₀ hη]
    have h9Impl : (ht j + 1) * (1 - 5 * κ / 6) ≤ 9 := by nlinarith
    nlinarith
  · obtain ⟨hMulLeAdd, hj₁⟩ := not_or.1 hj
    have hM : 0 < ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hw := logIdealBound_4 j p ⌈8 / (1 - 5 * κ / 6)⌉₊
    have hS' := sLePow_2 hη hh (by linarith) expInProof_151 hS
    have hZeroLeLogHeight := powLeMul_12 hκ₁ hκ
    have hinv : (0 : ℝ) ≤ 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) := by positivity
    have h2 : (2 : ℝ) / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) =
        2 * (1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ)) := by ring
    have hε : 0 < (1 - 5 * κ / 6) / 10 ^ 4 := by positivity
    have hmono : 5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4 ≤
        5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4) := by
      rw [h2]
      linarith
    have hlt : κ * (5 / 6 + 1 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + (1 - 5 * κ / 6) / 10 ^ 4) < 1 := by
      calc _ ≤ κ * (5 / 6 + 2 / (⌈8 / (1 - 5 * κ / 6)⌉₊ : ℝ) + 2 * ((1 - 5 * κ / 6) / 10 ^ 4)) :=
            mul_le_mul_of_nonneg_left hmono (by linarith)
        _ ≤ 1 - 3 * (1 - 5 * κ / 6) / 5 := hZeroLeLogHeight
        _ < 1 := by linarith
    have hb := hC F κ c habc (by linarith) j (6 * p) ⌈8 / (1 - 5 * κ / 6)⌉₊
      ((1 - 5 * κ / 6) / 10 ^ 4)
      hMulLeAdd hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) hM (hw.trans hS') hlt
    exact addLeLog_7 hκ₁ hκ hc hL hb

private lemma logBound_217 (hR : NumberFieldLogarithmicRadical) {F : Type} [Field F] [NumberField F]
    {κ c : ℝ} (habc : LogarithmicRadicalCondition F κ c) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (j j' : F) {p M : ℕ}
    (hp : p.Prime) (hM : 1 ≤ M) :
    ht j ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j + heightOneSpectrumVAdd M p j j' +
      logIdeal_6 {v : HeightOneSpectrum (𝓞 F) | vAdd v j' ≤ -(M : ℤ)} + 2 * log 1728) + c +
        log 1728 := by
  have hh : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ j) (Nat.cast_nonneg _)
  have hP : 0 ≤ heightOneSpectrumVAdd M p j j' :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hQ : 0 ≤ logIdeal_6 {v : HeightOneSpectrum (𝓞 F) | vAdd v j' ≤ -(M : ℤ)} :=
    div_nonneg (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have h6Impl : 0 ≤ log ((6 * p : ℕ) : ℝ) := log_natCast_nonneg _
  have hl : 0 ≤ log (1728 : ℝ) := log_nonneg (by norm_num)
  have hMPos : (0 : ℝ) ≤ 5 / 6 + 1 / (M : ℝ) := by positivity
  by_cases hj : j = 0 ∨ j = 1728
  · have hj' : ht j ≤ log 1728 := by
      rcases hj with rfl | rfl
      · simp only [ht, Height.logHeight₁_zero, zero_div]
        positivity
      · have h := logIdentity_37 (F := F) 1728
        push_cast at h
        rw [h]
    have : 0 ≤ κ * (log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        heightOneSpectrumVAdd M p j j' +
          logIdeal_6 {v : HeightOneSpectrum (𝓞 F) | vAdd v j' ≤ -(M : ℤ)} + 2 * log 1728) := by
      have := mul_nonneg hMPos hh
      positivity
    linarith
  · obtain ⟨hMulLeAdd, hj₁⟩ := not_or.1 hj
    have hdivImpl := logBound_54 j 1728 (by norm_num)
    push_cast at hdivImpl
    have hx₀ : j / 1728 ≠ 0 := div_ne_zero hMulLeAdd (by norm_num)
    have hx₁ : j / 1728 ≠ 1 := fun h ↦ hj₁ ((div_eq_one_iff_eq (by norm_num)).1 h)
    have ha := habc (j / 1728) hx₀ hx₁
    have hr := hR F j (6 * p) M hMulLeAdd hj₁ (dvd_mul_right 6 p) (by have := hp.pos; omega) (by omega)
    have hw := logIdealBound_5 j j' p M hM
    have : logarithmicRadical (j / 1728) ≤ log ((6 * p : ℕ) : ℝ) + (5 / 6 + 1 / (M : ℝ)) * ht j +
        heightOneSpectrumVAdd M p j j' +
          logIdeal_6 {v : HeightOneSpectrum (𝓞 F) | vAdd v j' ≤ -(M : ℤ)} +
          2 * log 1728 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hκ]

theorem logDivNonneg_2 (hR : NumberFieldLogarithmicRadical) : NumberFieldPrimeCondition_5 := by
  intro F _ _ κ c hκ₁ hκ hc habc j₁ j₂ p hp expInProof_151 hS
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hη₁ : 1 - 5 * κ / 6 ≤ 1 := by linarith
  have hL : 1 ≤ log p := oneLeLog_14 hp hη₁ expInProof_151
  have hh₁ : 0 ≤ ht j₁ := div_nonneg (Height.zero_le_logHeight₁ j₁) (Nat.cast_nonneg _)
  have hh₂ : 0 ≤ ht j₂ := div_nonneg (Height.zero_le_logHeight₁ j₂) (Nat.cast_nonneg _)
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hP := sLePow_2 hη (add_nonneg hh₁ hh₂) (by linarith) expInProof_151 hS
  have hb₁ := logBound_217 hR habc (by linarith) hc j₁ j₂ hp hM
  have hb₂ := logBound_217 hR habc (by linarith) hc j₂ j₁ hp hM
  rw [unfoldFinsumCongrEq] at hb₂
  exact addLeLog_9 hκ₁ hκ hc hL hh₁ hh₂ hP (logIdealBound_6 j₁ hM)
    (logIdealBound_6 j₂ hM) hb₁ hb₂

private lemma oneLeFinrank_4 (F : Type) [Field F] [NumberField F] :
    1 ≤ finrank ℚ F ∧ (1 : ℝ) ≤ |(discr F : ℝ)| := by
  refine ⟨Module.finrank_pos, ?_⟩
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem hpCeilPos : CorollariesCondition_27 := by
  intro hH hS hLinearIndependentGt F _ _ κ c hκ₁ hκ hc habc W σ p hΔ hcmImpl hp hp'
  by_contra hbig
  obtain ⟨hd, hD⟩ := oneLeFinrank_4 F
  obtain ⟨-, hPowEqLeTrans_2, hM2, expInProof_151⟩ := addLtLog hd hD hκ₁ hκ hc hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hFinrankIdentity := hH F κ c hκ₁ hκ hc habc (jInv W) p hp expInProof_151
    (hS F W σ p _ hΔ hcmImpl hp hPowEqLeTrans_2 hM hM2 hbig)
  have hh : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + c) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  exact powLeMax_12 hd hD hκ₁ hκ hc hh hp hp' (by linarith) (hLinearIndependentGt F W σ p hΔ hcmImpl hp hbig)

theorem hclosureHp : CorollariesCondition_72 := by
  intro containsSpecialLinearLog hclosureImpl scaleInProof_5 algebraMapInProof_158 hcongInProof_4 hIso F _ _ κ c hκ₁ hκ hc habc W₁ W₂ p hΔ₁ hValueNeZero_20 hp hp' hcong
  obtain ⟨hd, hD⟩ := oneLeFinrank_4 F
  obtain ⟨hPowEqOneLePow_7, hPowEqLeTrans_2, hM2, expInProof_151⟩ := addLtLog hd hD hκ₁ hκ hc hp'
  by_cases hnl : PeriodPairLatticeCondition_3 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hFinrankIdentity := algebraMapInProof_158 F κ c hκ₁ hκ hc habc (jInv W₁) (jInv W₂) p hp expInProof_151
      (scaleInProof_5 F W₁ W₂ p _ hΔ₁ hValueNeZero_20 hnl hp hPowEqLeTrans_2 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    exact powLeMax_12 hd hD hκ₁ hκ hc (add_nonneg hh₁ hh₂) hp hp' (by linarith)
      (hclosureImpl F W₁ W₂ p _ hΔ₁ hValueNeZero_20 hnl hp hcong rfl)
  · exact hIso F W₁ W₂ hΔ₁ hValueNeZero_20 (hcongInProof_4 F W₁ W₂ p hΔ₁ hValueNeZero_20 hp hPowEqOneLePow_7 hcong hnl fun hcmImpl ↦
      containsSpecialLinearLog F κ c hκ₁ hκ hc habc W₁ (Classical.arbitrary _) p hΔ₁ (hcmImpl _) hp hp')

end Corollaries
