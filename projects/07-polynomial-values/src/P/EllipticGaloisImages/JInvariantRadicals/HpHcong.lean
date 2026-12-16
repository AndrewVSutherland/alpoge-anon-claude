module
public import P.EllipticGaloisImages.JInvariantRadicals.HclosureHp
public import P.EllipticGaloisImages.JInvariantRadicals.AddLtLog2
public import P.EllipticGaloisImages.JInvariantRadicals.PowLtP

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem hpFinrank (c γ : ℕ) (hE : NumberFieldWeierstrassCurveCondition_16 c γ) (hC : NumberFieldLogIdealCondition)
    (hS : NumberFieldWeierstrassCurveCondition_19) : NumberFieldWeierstrassCurveCondition_44 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ hcmImpl hp hp'
  by_contra hbig
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, hPowEqLeTrans_2, hM2, expInProof_151⟩ := addLtLog_2 hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hFinrankIdentity := logDivNonneg hC F κ a hκ₁ hκ ha habc (jInv W) p hp expInProof_151
    (hS F W (Classical.arbitrary _) p _ hΔ (hcmImpl _) hp hPowEqLeTrans_2 hM hM2 hbig)
  have hh : 0 ≤ ht (jInv W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := powLtP hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ hcmImpl hp hbig
  linarith

theorem hpHcong (c γ : ℕ) (hE : NumberFieldWeierstrassCurveCondition_16 c γ)
    (hCE : NumberFieldWeierstrassCurveCondition_30 c γ) (hR : NumberFieldLogarithmicRadical) (hC : NumberFieldLogIdealCondition)
    (hS : NumberFieldWeierstrassCurveCondition_19)
    (scaleInProof_5 : NumberFieldWeierstrassCurveCondition_23) (hcongInProof_4 : NumberFieldWeierstrassCurveCondition_35) (hIso : NumberFieldWeierstrassCurveCondition_14) :
    NumberFieldWeierstrassCurveCondition_50 c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ hValueNeZero_20 hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨hPowEqOneLePow_7, hPowEqLeTrans_2, hM2, expInProof_151⟩ := addLtLog_2 hd hκ₁ hκ ha hp'
  by_cases hnl : PeriodPairLatticeCondition_3 W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have hFinrankIdentity := logDivNonneg_2 hR F κ a hκ₁ hκ ha habc (jInv W₁) (jInv W₂) p hp expInProof_151
      (scaleInProof_5 F W₁ W₂ p _ hΔ₁ hValueNeZero_20 hnl hp hPowEqLeTrans_2 hM hM2 hcong)
    have hh₁ : 0 ≤ ht (jInv W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (jInv W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := powLtP hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ hValueNeZero_20 hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact hIso F W₁ W₂ hΔ₁ hValueNeZero_20 (hcongInProof_4 F W₁ W₂ p hΔ₁ hValueNeZero_20 hp hPowEqOneLePow_7 hcong hnl fun hcmImpl ↦
      hpFinrank c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ hcmImpl hp hp')

end Corollaries
