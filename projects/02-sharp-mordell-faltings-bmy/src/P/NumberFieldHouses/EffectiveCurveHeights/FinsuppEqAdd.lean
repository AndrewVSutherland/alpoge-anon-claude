import P.NumberFieldHouses.EffectiveCurveHeights.Transfer
import P.NumberFieldHouses.PlaneModels.ExplicitConstantsForm

noncomputable section
namespace Arithmetic.SinglePowerCurveHeights
open NumberField PlaneModel

theorem cardIdentityAevalDistinct : NumberFieldAlgebraicNumbersCondition_15 :=
  valueAlgebraMap_2 exists_planeModel_with_heightTransfer hoverSubmodule
    (unfoldHderivLift valuationSubringAlgebraicNumbers abelianSetting_2 (hRPolynomial abelianSetting_2) hoverSubmodule aevalDistinct_3)
    valueAlgebraMap polynomialMvPolynomial_5 finiteDimensionalAlgebraicNumbers

theorem plane : ComputableIrreducibleCondition := by
  intro d δ K _ _ i G H hd hG hasLargeHeightMvPolynomial hH P hP j
  obtain ⟨N, hNatDegreeBound_2, G', α, β, lam, hD, hS, hptImpl⟩ := cardIdentityAevalDistinct δ K i G H hG hasLargeHeightMvPolynomial hH
  rw [hd] at hS hptImpl
  have hT := polynomialMvPolynomial_14 (28 * δ ^ 9) N d K hd G' α β lam hD
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  have hδ : (2 : ℝ) ≤ δ := by exact_mod_cast hD.N2.trans hNatDegreeBound_2
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1Impl
  have hH0 : 0 ≤ H := (valueNonneg_2 _).trans (hH 0)
  have hL := logNonneg_2 K
  have hMulEqLeMulOfOneLeRight : (δ : ℝ) ≤ δ * d := le_mul_of_one_le_right (by positivity) hdR
  have hX : (2 : ℝ) ≤ 15 * δ * d := by linarith
  have hc : ((δ : ℝ) * d + 2) ^ 200 ≤ (15 * δ * d : ℝ) ^ 200 := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((δ : ℝ) + 2) ^ 6 ≤ (15 * δ * d : ℝ) ^ 200 :=
    (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsize : (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) ≤ (15 * δ * d : ℝ) ^ 10 := by
    have : 15 * (28 * δ ^ 9) * N * d ≤ (15 * δ * d) ^ 10 :=
      calc 15 * (28 * δ ^ 9) * N * d ≤ 15 * (28 * δ ^ 9) * δ * d := by gcongr
        _ = 420 * δ ^ 10 * d := by ring
        _ ≤ 15 ^ 10 * δ ^ 10 * d ^ 10 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.le_self_pow (by norm_num) d)
        _ = (15 * δ * d) ^ 10 := by ring
    exact_mod_cast this
  have he : 10 * (7 * 10 ^ 15 * d) + 2 * 200 + 2 ≤ 10 ^ 17 * d := by omega
  generalize 7 * 10 ^ 15 * d = e at hT he
  generalize 10 ^ 17 * d = e' at he ⊢
  have hValuationIdentity_5 : (0 : ℝ) ≤ 15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d := by positivity
  have hY := (pow_le_pow_left₀ hValuationIdentity_5 hsize e).trans_eq (pow_mul _ _ _).symm
  generalize ((δ : ℝ) * d + 2) ^ 200 = c at hc hS hptImpl
  generalize ((δ : ℝ) + 2) ^ 6 = c' at hc' hptImpl
  generalize (15 * ((28 * δ ^ 9 : ℕ) : ℝ) * N * d : ℝ) = Y at hT hY hValuationIdentity_5
  generalize (15 * δ * d : ℝ) = X at hX hc hc' hY ⊢
  rcases hptImpl P hP j with h | ⟨s, t, hst, h⟩
  · exact h.trans (mul_le_mul (hc.trans (pow_le_pow_right₀ (by linarith) (by omega))) (by linarith) (by linarith)
      (by positivity))
  · exact transfer hX hH0 hL (pow_nonneg hValuationIdentity_5 e) hY he
      (hS.trans (mul_le_mul hc (by linarith) (by linarith) (by positivity))) ((hT s t hst).trans_eq (by ring))
      (h.trans (mul_le_mul hc' (by linarith) (by linarith [valueNonneg_2 t]) (by positivity)))

end Arithmetic.SinglePowerCurveHeights
