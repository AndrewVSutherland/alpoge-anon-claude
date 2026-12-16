module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InvMulEqDivZpowMulTheory


theorem powLeSubmoduleZMod {submoduleZMod_30 T β Q : ℝ} (hT : 100 ≤ submoduleZMod_30) (hTT : T = submoduleZMod_30 ^ 30) (hβ : 0 < β) (hAevalGtElim : 0 ≤ Q) (hQ : Q ≤ T) :
    Q * (20 * β * T ^ (-20 : ℤ)) ≤ β * submoduleZMod_30 ^ (-140 : ℤ) := by
  have ht0Impl : 0 < submoduleZMod_30 := by linarith
  have h1 : (1 : ℝ) ≤ submoduleZMod_30 := by linarith
  have e1 : T ^ (-20 : ℤ) = (submoduleZMod_30 ^ 600)⁻¹ := by
    rw [hTT, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : submoduleZMod_30 ^ (-140 : ℤ) = (submoduleZMod_30 ^ 140)⁻¹ := by
    rw [zpow_neg]; norm_num
  have hQ' : Q ≤ submoduleZMod_30 ^ 30 := hTT ▸ hQ
  have hbig : (100 : ℝ) ≤ submoduleZMod_30 ^ 430 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : 20 * Q * submoduleZMod_30 ^ 140 ≤ submoduleZMod_30 ^ 600 := by
    have hs : submoduleZMod_30 ^ 600 = submoduleZMod_30 ^ 30 * submoduleZMod_30 ^ 140 * submoduleZMod_30 ^ 430 := by ring
    have hp : 0 < submoduleZMod_30 ^ 140 := by positivity
    have hp2 : 0 < submoduleZMod_30 ^ 30 * submoduleZMod_30 ^ 140 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, show Q * (20 * β * (submoduleZMod_30 ^ 600)⁻¹) = β * (20 * Q / submoduleZMod_30 ^ 600) by ring]
  gcongr
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

theorem powLeSubmoduleZMod_2 {submoduleZMod_30 T x : ℝ} (hT : 100 ≤ submoduleZMod_30) (hTT : T = submoduleZMod_30 ^ 30) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ submoduleZMod_30 ^ 6) :
    (x + 1) * T ^ (-8 : ℤ) ≤ submoduleZMod_30 ^ (-200 : ℤ) := by
  have ht0Impl : 0 < submoduleZMod_30 := by linarith
  have h1 : (1 : ℝ) ≤ submoduleZMod_30 := by linarith
  have e1 : T ^ (-8 : ℤ) = (submoduleZMod_30 ^ 240)⁻¹ := by
    rw [hTT, ← zpow_natCast, ← zpow_mul]; norm_num
  have e2 : submoduleZMod_30 ^ (-200 : ℤ) = (submoduleZMod_30 ^ 200)⁻¹ := by
    rw [zpow_neg]; norm_num
  have h3 : (1 : ℝ) ≤ submoduleZMod_30 ^ 3 := one_le_pow₀ h1
  have hx3 : x ≤ submoduleZMod_30 ^ 3 := by
    have h6Impl : submoduleZMod_30 ^ 6 = (submoduleZMod_30 ^ 3) ^ 2 := by ring
    nlinarith
  have hbig : (100 : ℝ) ≤ submoduleZMod_30 ^ 37 := le_trans hT (le_self_pow₀ h1 (by norm_num))
  have key : (x + 1) * submoduleZMod_30 ^ 200 ≤ submoduleZMod_30 ^ 240 := by
    have hs : submoduleZMod_30 ^ 240 = submoduleZMod_30 ^ 3 * submoduleZMod_30 ^ 200 * submoduleZMod_30 ^ 37 := by ring
    have hp : 0 < submoduleZMod_30 ^ 200 := by positivity
    have hp2 : 0 < submoduleZMod_30 ^ 3 * submoduleZMod_30 ^ 200 := by positivity
    rw [hs]
    nlinarith
  rw [e1, e2, ← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact key

theorem submoduleZModBound {submoduleZMod_30 T β IntermediateFieldFiniteDimensional_2 x : ℝ} (hT : 100 ≤ submoduleZMod_30) (hTT : T = submoduleZMod_30 ^ 30) (hβ : 0 < β) (hValueNonneg_90 : 0 ≤ IntermediateFieldFiniteDimensional_2)
    (coeEvalRingHom : IntermediateFieldFiniteDimensional_2 ≤ β * submoduleZMod_30 ^ 2) (hx0 : 0 ≤ x) (hx : x ^ 2 ≤ submoduleZMod_30 ^ 6) :
    submoduleZMod_30 ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 * ((x + 1) * T ^ (-8 : ℤ)) ≤ β * submoduleZMod_30 ^ (-140 : ℤ) := by
  have ht0Impl : 0 < submoduleZMod_30 := by linarith
  have h1 : (1 : ℝ) ≤ submoduleZMod_30 := by linarith
  have hn := powLeSubmoduleZMod_2 hT hTT hx0 hx
  have ha : 0 ≤ (x + 1) * T ^ (-8 : ℤ) := by
    have : 0 < T := by rw [hTT]; positivity
    positivity
  have hSubmoduleZModIdentity_2 : submoduleZMod_30 ^ (-40 : ℤ) = (submoduleZMod_30 ^ 40)⁻¹ := by rw [zpow_neg]; norm_num
  have hSubmoduleZModIdentity_19 : submoduleZMod_30 ^ (-200 : ℤ) = (submoduleZMod_30 ^ 200)⁻¹ := by rw [zpow_neg]; norm_num
  have hSubmoduleZModIdentity_25 : submoduleZMod_30 ^ (-140 : ℤ) = (submoduleZMod_30 ^ 140)⁻¹ := by rw [zpow_neg]; norm_num
  rw [hSubmoduleZModIdentity_19] at hn
  rw [hSubmoduleZModIdentity_2, hSubmoduleZModIdentity_25]
  calc (submoduleZMod_30 ^ 40)⁻¹ * IntermediateFieldFiniteDimensional_2 * ((x + 1) * T ^ (-8 : ℤ))
      ≤ (submoduleZMod_30 ^ 40)⁻¹ * (β * submoduleZMod_30 ^ 2) * (submoduleZMod_30 ^ 200)⁻¹ := by gcongr
    _ = β * (submoduleZMod_30 ^ 238)⁻¹ := by field_simp
    _ ≤ β * (submoduleZMod_30 ^ 140)⁻¹ := by
        gcongr <;> first | exact h1 | norm_num

theorem logLePow_7 {T h : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T ^ 62) : Real.log (1 + h) ≤ T ^ 2 := by
  have hT0Impl : 0 < T := by linarith
  have h1 : (1 : ℝ) ≤ T := by linarith
  have p : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ h1
  have hsq : (10000 : ℝ) ≤ T ^ 2 := by nlinarith
  have hMDivisibility : 1 + h ≤ T ^ 64 := by
    have q : T ^ 64 = T ^ 62 * T ^ 2 := by ring
    rw [q]
    nlinarith
  calc Real.log (1 + h) ≤ Real.log (T ^ 64) := Real.log_le_log (by linarith) hMDivisibility
    _ = 64 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 64 * (T - 1) := by gcongr; exact Real.log_le_sub_one_of_pos hT0Impl
    _ ≤ T ^ 2 := by nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.InvMulEqDivZpowMulTheory
