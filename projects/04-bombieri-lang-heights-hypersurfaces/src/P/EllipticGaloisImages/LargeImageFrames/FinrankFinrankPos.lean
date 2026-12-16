module
public import P.EllipticGaloisImages.LargeImageFrames.Frame
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RelativeInequalityAtMaxLogCondition
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum
public import P.EllipticGaloisImages.LargeImageFrames.HdiscHimage

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement Corollaries NumberField Real Module

theorem finrankFinrankPos_27 (discrInProof_3 : NumberFieldWeierstrassCurveCondition_89) (hquotInProof : NumberFieldLogCondition_16)
    (argumentInProof_2 : NumberFieldWeierstrassCurveCondition_19) (hRootInProof_5 : NumberFieldPrimeCondition_3) (discrInProof_4 : NumberFieldWeierstrassCurveCondition_33 (10 ^ 700) 120)
    (hNS : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → CorollariesCondition_9 W p →
        ¬ ZModMatrixCondition W p ∧ heightOneSpectrumValuation_3 (jInv W) ≤ 2 / (p + 1) * ht (jInv W) + 80)
    {A B : ℕ → ℕ} (monotoneInProof_95 : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ RelativeInequalityAt d (1 / 6) (A d))
    (hB : NumberFieldWeierstrassCurveCondition_2 B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : IntermediateFieldAdjoinCondition_12 V p) (hp : p.Prime) (hFinrankLeFactorial : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, hValueNonneg_31, -, hASubsetZMod⟩ := id hV
  have hFinrankEqFinrankPos_13 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hd1Impl : 1 ≤ d := le_trans hFinrankEqFinrankPos_13 hFinrankLeFactorial
  have hA1 := (hA d).1
  have hFinrankEqLeSelfPow : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ hd1Impl
  have hPowEqLeTrans_50 : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ hFinrankEqLeSelfPow) hA1
  have hToRealEqENNReal : 0 < A d := lt_of_lt_of_le (by norm_num) hPowEqLeTrans_50
  have hFinrankIdentity_5 : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ hToRealEqENNReal (by norm_num)
  have hPowIdentity_429 : 10 ^ 30 < p := by omega
  have hPBound : 5 ≤ p := by omega
  have hLeTransIdentity_45 : 1000 ≤ p := by omega
  have hPowIdentity_913 : 288 ^ 2 ≤ p := by omega
  have hPowEqBy_472 : 10 ^ 40 ≤ p := by
    have relIndexInProof_2 : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left hPowEqLeTrans_50 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have hMulDivisibility : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have hpB : 1000 * B (60 * d ^ 2) < p := by omega
  have hAInProof_4 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hAr : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have hPowIdentity_735 : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast hPowEqLeTrans_50
  have hPowEqLtOfLeOfLt : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, logInProof_152, -, hbig⟩ := powLtLog hAInProof_4 hAr hPowEqLtOfLeOfLt
  have hLogNonneg : 0 ≤ log (p : ℝ) := le_trans zero_le_one logInProof_152
  obtain ⟨hHPBound_4, valuationWithZero_4⟩ := hNS K V p hΔ hp hPBound hASubsetZMod
  have isDedekindDomainHeightOneSpectrum_8 := discrInProof_3 B hB K V p d hV hp hFinrankLeFactorial hPowEqBy_472 hMulDivisibility hpB
  have hh : 0 ≤ ht (jInv V) := valueNonneg_2 _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have hR0Impl : 0 ≤ log (naturalRadical (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < naturalRadical (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have hFinrankIdentity_54 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast hFinrankEqFinrankPos_13
  have hFinrankIdentity_77 : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hFinrankLeFactorial
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (naturalRadical (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (hquotInProof K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right hFinrankIdentity_77 hR0Impl
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) hFinrankIdentity_77 2)
        (log_le_log (by linarith) hFinrankIdentity_77) (log_nonneg hFinrankIdentity_54) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : LogarithmicRadicalCondition K (7 / 6) c := by
    have h := logDiscr_13 (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have finsuppSingle_53 := argumentInProof_2 K V σ p 288 hΔ (hValueNonneg_31 σ) hp hLeTransIdentity_45 (by norm_num) hPowIdentity_913 hHPBound_4
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have hCardBound_12 : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have hLamIdentity_7 : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hPowIdentity_735 2)
    have hL3 : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ logInProof_152 (by norm_num)
    have hL1Impl : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ logInProof_152
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have hMulLeMulOfNonnegRightIdentity_44 := mul_le_mul_of_nonneg_right hLamIdentity_7 hX
    nlinarith
  have hJInvIdentity_5 := hRootInProof_5 K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (jInv V) p hp hCardBound_12
    (by rw [hceil]; exact finsuppSingle_53)
  have carrierInProof_15 : ht (jInv V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at hJInvIdentity_5
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast monotoneInProof_95 hFinrankLeFactorial
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (jInv V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := hJInvIdentity_5
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (jInv V)) ^ 120 := by
    have h := discrInProof_4 K V p hΔ hValueNonneg_31 hp hASubsetZMod
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact hdiscHimage (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) hAInProof_4 hAr hPowEqLtOfLeOfLt hh carrierInProof_15
    hdisc isDedekindDomainHeightOneSpectrum_8 valuationWithZero_4 himage

end Corollaries.LargeModPImage
