module
public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem lamIdentity_28 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {Γ Γ' : Type} (V : MixedSampleSpace → Γ) (V' : MixedSampleSpace → Γ') (hV : Loc V) (hV' : Loc V')
    (hind : Indep V V') {T G : ℝ} (hT : 100 ≤ T) (hG : T ^ 30 ≤ G) (hH : H V ≤ T ^ 2) (hHImpl : H V' ≤ T ^ 2)
    (lam : ℝ≥0) (hlam : (lam : ℝ) ≤ G ^ 3) :
    lam • entropyFiltration w.A.toGaussianGeometry V ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry V' = lam • entropyFiltration w.A.toGaussianGeometry (pairVariables V V') ∧
      w.IsHomogeneousSubalgebraCondition (entropyFiltration w.A.toGaussianGeometry (pairVariables V V')) (G / 2) (G ^ 20) (G ^ 4)⁻¹ := by
  have hP := entropyFiltration_pair_and_orthogonal_of_indep (W := w.A.toGaussianGeometry) hind
  refine ⟨?_, ?_⟩
  · rw [hP.1, boxIdentity]
  · have hT0Impl : (0 : ℝ) < T := by linarith
    have depCondition_6 : (100 : ℝ) ^ 14 ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
    have hPowLeH_2 : (100 : ℝ) ^ 14 * T ≤ T ^ 15 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right depCondition_6 hT0Impl.le
    have hPowEqBy_544 : T ^ 15 ≤ √G := by
      have h1 : √(T ^ 30) ≤ √G :=     Real.sqrt_le_sqrt hG
      have h2 : √(T ^ 30) = T ^ 15    := by
        rw [show T ^ 30 = (T ^ 15)    ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
      rw [h2] at h1; exact h1
    set s := √G with hs
    have hs0 : 0 < s := by nlinarith
    have hG0Impl : 0 < G := by
      have := pow_pos hT0Impl 30; linarith
    have hs2Impl : s ^ 2 = G := Real.sq_sqrt hG0Impl.le
    have hTs : (100 : ℝ) ^ 14 * T     ≤ s := hPowLeH_2.trans hPowEqBy_544
    have hIndepGt : 2 * T ≤ G := by nlinarith
    have hL : Loc (pairVariables V V') := Loc.evalEqZero hV hV'
    have hHp : H (pairVariables V V') ≤ (2  * T) ^ 2 := by
      have := addBound_24 hV hV'; nlinarith
    have hValueNonneg : (0 : ℝ) < (G ^ 4)⁻¹ := by positivity
    have hδ1 : (G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
    obtain ⟨y, hy, hd, -⟩ := isRatLePrimes  w.bGt hL (σ := 2 * T) (δ := (G ^ 4)⁻¹) (by linarith) hValueNonneg hδ1 hHp
    have differentiableOnEqExp : Real.log (2 * T /  (G ^ 4)⁻¹) ≤ 10 * s := by
      rw [div_inv_eq_mul]
      have h1 : Real.log (2 * T *     G ^ 4) ≤ Real.log (G ^ 5) :=
        Real.log_le_log (by positivity) (by rw [pow_succ' G 4]; exact mul_le_mul_of_nonneg_right hIndepGt (by positivity))
      have h2 : Real.log (G ^ 5) =    10 * Real.log s := by
        rw [← hs2Impl, ← pow_mul, Real.log_pow]; push_cast; ring
      have h3 : Real.log s ≤ s - 1    := Real.log_le_sub_one_of_pos hs0
      linarith
    have hR : 20 * (2 * T) * (1 +     Real.log (2 * T / (G ^ 4)⁻¹)) ≤ G / 2 := by
      have coefficientNormInProof : 0 ≤ 40 * T := by linarith
      have h1 : 20 * (2 * T) * (1     + Real.log (2 * T / (G ^ 4)⁻¹)) ≤ 40 * T * (1 + 10 * s) := by
        have := mul_le_mul_of_nonneg_left (add_le_add_left differentiableOnEqExp 1) coefficientNormInProof
        linarith
      have hs1 : 1 ≤ s := by nlinarith
      have h2 : 40 * T * (1 + 10 *    s) ≤ s ^ 2 / 2 := by nlinarith
      linarith
    have hB : 2000 * (2 * T + 1) ≤    G ^ 20 := by
      have hG1Impl : 1 ≤ G := by nlinarith
      have : G ≤ G ^ 20 := le_self_pow₀ hG1Impl (by norm_num)
      nlinarith
    exact ⟨y, hy.mono hR hB, hd⟩

end ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory
