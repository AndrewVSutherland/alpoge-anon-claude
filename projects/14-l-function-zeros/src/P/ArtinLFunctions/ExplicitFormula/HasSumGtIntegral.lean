module

public import P.ArtinLFunctions.ExplicitFormula.CardCoef
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
import P.ArtinLFunctions.ExplicitFormula.AddIdentity
import P.ArtinLFunctions.ExplicitFormula.IntegralIdentity

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace HasSumIntegralOfSummableIntegralTheory

theorem powIdentity_1157 (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    primeLog sh σ s pj = (primeLog_2 sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold primeLog primeLog_2
  split_ifs with hp
  · congr
  · simp

theorem powIdentity_901 (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem normIdentity_115 (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖primeLog sh σ (2 + t * I) pj‖ = ‖primeLog sh σ 2 pj‖ := by
  rw [powIdentity_1157, powIdentity_1157, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : primeLog_2 sh σ pj = 0
    · simp [hc]
    · have hNeInProof : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold primeLog_2; exact if_neg hNeInProof) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem summableGtNorm_8 (D : MatrixInProof_3 sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖primeLog sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.rootIff σ 2 (by norm_num)).summable

theorem measurableGtAdd (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => primeLog sh σ (2 + t * I) pj := by
  simp only [powIdentity_1157]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem normLePow_55 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖artinLSeries_17 ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have hreImpl : (2 + t * I : ℂ).re = 2 := by simp
  have hle := normBoundInProof_19 hξ hh (s := 2 + t * I) (by rw [hreImpl]; norm_num)
  rw [hreImpl] at hle
  have ha2Impl : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have hb0Impl : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have hMulEqOneLeMulOfOneLeOfOneLe_2 : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖artinLSeries_17 ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos hMulEqOneLeMulOfOneLeOfOneLe_2
    _ = _ := div_eq_mul_inv _ _

theorem continuousGtAdd_2 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => artinLSeries_17 ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := differentiableAtInProof_4 hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem integrableGtAdd_4 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => artinLSeries_17 ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (continuousGtAdd_2 hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => normLePow_55 hξ hh t)

theorem integralEqPow_4 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I) =
      ((primeLog_2 sh σ pj * maxMin_10 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I) =
        (primeLog_2 sh σ pj : ℂ) *
          (artinLSeries_17 ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [powIdentity_1157, powIdentity_901]
      ring
    have tiImpl := integralIdentity_43 hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at tiImpl
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, tiImpl]
    push_cast
    ring
  · have h0 : primeLog_2 sh σ pj = 0 := by unfold primeLog_2; exact if_neg hp
    have e : ∀ t : ℝ, primeLog sh σ (2 + t * I) pj = 0 := fun t => by rw [powIdentity_1157, h0]; simp
    simp [e, h0]

end HasSumIntegralOfSummableIntegralTheory

theorem MatrixInProof_3.hasSumGtIntegral (D : MatrixInProof_3 sh) (hsh : ZeroFreeHalfPlane.PrimeCondition_3 sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((primeLog_2 sh σ pj * maxMin_10 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.cardCoef σ ξ h (2 + t * I)) := by
  have hW := HasSumIntegralOfSummableIntegralTheory.integrableGtAdd_4 hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I)‖ =
        ‖primeLog sh σ 2 pj‖ * ‖artinLSeries_17 ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, HasSumIntegralOfSummableIntegralTheory.normIdentity_115]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖primeLog sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (HasSumIntegralOfSummableIntegralTheory.measurableGtAdd σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I)‖) =
          fun pj => ‖primeLog sh σ 2 pj‖ * ∫ t : ℝ, ‖artinLSeries_17 ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (HasSumIntegralOfSummableIntegralTheory.summableGtNorm_8 D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have hptImpl : ∀ t : ℝ, ∑' pj : ℕ × ℕ, primeLog sh σ (2 + t * I) pj * artinLSeries_17 ξ h (2 + t * I) =
      D.cardCoef σ ξ h (2 + t * I) := by
    intro t
    have hs := D.rootIff σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [MatrixInProof_3.cardCoef, logDeriv_apply]
  simp_rw [hptImpl] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (HasSumIntegralOfSummableIntegralTheory.integralEqPow_4 hξ hh σ pj).symm

end ArtinLSeries
