module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

structure ParWidthFactorialBoundTestData (S S₁ δ : ℝ) : Prop where
  hPowBound_6 : 10 ^ 9 ≤ S₁
  hPowLeS_2 : S₁ ^ 8 ≤ S
  hLe_9 : 1 / (4 * S₁) ≤ δ
  hOneBound : δ ≤ 1
  elimBound : ∃ ω : TotalDegreeRegularCondition, S ^ 140 ≤ ω.Λ

namespace ParWidthFactorialBoundTestData

variable {S S₁ δ : ℝ}

theorem powBoundInProof_120 (hr : ParWidthFactorialBoundTestData S S₁ δ) : S₁ ^ 5 ≤ S := by
  have h1 : (1 : ℝ) ≤ S₁ := by linarith [hr.hPowBound_6]
  exact le_trans (pow_le_pow_right₀ h1 (by norm_num)) hr.hPowLeS_2

theorem logEqExp (hr : ParWidthFactorialBoundTestData S S₁ δ) :
    1 ≤ S₁ ∧ 8 * S₁ ≤ S ∧ 100 ≤ S ∧ 0 < δ ∧ 1 / S ≤ δ ∧ 1 ≤ Real.log S ∧ 1 ≤ 4 * S₁ * δ := by
  have hS₁ := hr.hPowBound_6
  have h1 : (1 : ℝ) ≤ S₁ := by linarith
  have h5 := hr.powBoundInProof_120
  have h4 : 8 * S₁ ≤ S₁ ^ 5 := by
    have : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ ^ 1 := (pow_one S₁).symm
        _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hS : 8 * S₁ ≤ S := h4.trans h5
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hr.hLe_9
  refine ⟨h1, hS, by linarith, hValueNonneg, ?_, ?_, ?_⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity) (by linarith : 4 * S₁ ≤ S)) hr.hLe_9
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  · have h := hr.hLe_9
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem logBound_7 (hr : ParWidthFactorialBoundTestData S S₁ δ) : 4 * S₁ ^ 6 * Real.log S ≤ S / 2 := by
  obtain ⟨h1, -, hS, -, -, -, -⟩ := hr.logEqExp
  have hS₁ := hr.hPowBound_6
  have h8Impl := hr.hPowLeS_2
  have hp : 0 < S₁ ^ 8 := by positivity
  have differentiableOnEqExp : Real.log S ≤ 8 * S₁ + S / S₁ ^ 8 := by
    have e : S = S₁ ^ 8 * (S / S₁ ^ 8) := by field_simp
    have ht : 0 < S / S₁ ^ 8 := by positivity
    rw [e, Real.log_mul hp.ne' ht.ne', Real.log_pow, ← e]
    have := Real.log_le_sub_one_of_pos (show 0 < S₁ by linarith)
    have := Real.log_le_sub_one_of_pos ht
    push_cast
    linarith
  have e2 : S₁ ^ 6 * (S / S₁ ^ 8) = S / S₁ ^ 2 := by field_simp
  have h6Impl : 0 ≤ S₁ ^ 6 := by positivity
  have hA : S₁ ^ 6 * Real.log S ≤ 8 * S₁ ^ 7 + S / S₁ ^ 2 := by
    have := mul_le_mul_of_nonneg_left differentiableOnEqExp h6Impl
    rw [mul_add, e2] at this
    nlinarith
  have hB : 128 * S₁ ^ 7 ≤ S₁ ^ 8 := by
    have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 7)
    calc 128 * S₁ ^ 7 ≤ S₁ * S₁ ^ 7 := this
      _ = S₁ ^ 8 := by ring
  have hC : 16 * (S / S₁ ^ 2) ≤ S := by
    rw [div_eq_mul_inv]
    have hi : S₁⁻¹ ^ 2 ≤ 1 / 16 := by
      rw [inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have : 16 * (S * (S₁ ^ 2)⁻¹) = S * (16 * (S₁ ^ 2)⁻¹) := by ring
    rw [this, ← inv_pow]
    nlinarith
  nlinarith

end ParWidthFactorialBoundTestData

theorem logInProof_58 {S S₁ δ : ℝ} (hr : ParWidthFactorialBoundTestData S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S / 4) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) {Θ : Type} {Z : MixedSampleSpace → Θ} (hZImpl : Loc Z) {σ : ℝ}
    (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : H Z ≤ σ ^ 2) {η : ℝ} (hη : 1 / S ≤ η) (hOneBound_22 : η ≤ 1) :
    w.IsHomogeneousSubalgebraCondition (x ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry Z) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + η)
      (D + 2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) (o + ρ * δ + η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  obtain ⟨h1, hPowEqBy_6, hS, hValueNonneg, hinv, hl1Impl, hMulEqFieldSimp⟩ := hr.logEqExp
  have hS₁ := hr.hPowBound_6
  have h5 := hr.powBoundInProof_120
  have hδ1 := hr.hOneBound
  obtain ⟨s, hs, hsdImpl, -⟩ := isRatLePrimes w.bGt hZImpl hσ hValueNonneg hδ1 hH
  have kInProof : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hFieldSimpIdentity : σ / δ ≤ 4 * S₁ ^ 2 := by
    rw [div_le_iff₀ hValueNonneg]
    nlinarith
  have hln : Real.log (σ / δ) ≤ 4 * S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hValueNonneg)).trans (by linarith)
  have hLogEqLogNonneg_26 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  set ValuationSubringOverCondition := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have hValueNonneg_81 : 0 ≤ ValuationSubringOverCondition := by positivity
  have hPowIdentity_141 : ValuationSubringOverCondition ≤ 100 * S₁ ^ 3 := by
    have : ValuationSubringOverCondition ≤ 20 * S₁ * (1 + 4 * S₁ ^ 2) := by
      rw [hRs]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    nlinarith
  have hPowEqBy_144 : ρ * ValuationSubringOverCondition ≤ 100 * S₁ ^ 4 := by
    calc ρ * ValuationSubringOverCondition ≤ S₁ * (100 * S₁ ^ 3) := mul_le_mul hρ hPowIdentity_141 hValueNonneg_81 (by linarith)
      _ = 100 * S₁ ^ 4 := by ring
  have hBBound_9 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) :=
          mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have mvPolynomialInProof_11 : 100 * S₁ ^ 4 ≤ S := by
    have : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
      have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
        _ = S₁ ^ 5 := by ring
    linarith
  have hS2 : 4000 * S₁ ^ 2 ≤ S := by
    have : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have hValueNonneg_27 : S ^ 10 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨u, hu, hud, -⟩ := isRatLeDist w.bGt ω hS hη hOneBound_22 (by linarith) (by linarith) (by linarith)
    (by linarith) hValueNonneg_27 hr' (IsRat.smul w.bGt hs ρ)
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * ValuationSubringOverCondition = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have hL0Impl : 0 ≤ Real.log S := by linarith
    have depCondition_6 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
    have zModCastHom_3 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have hR1 : R + ρ * ValuationSubringOverCondition + 1 ≤ 102 * S₁ ^ 4 := by
      have : S₁ ≤ S₁ ^ 4 := by
        calc S₁ = S₁ ^ 1 := (pow_one     S₁).symm
          _ ≤ S₁ ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
      linarith
    have hA : ρ * (2000 * (σ + 1)) ≤     4000 * S₁ ^ 4 * Real.log S := by
      have : 4000 * S₁ ^ 2 ≤ 4000 * S₁   ^ 4 * Real.log S := by
        have := mul_le_mul zModCastHom_3 hl1Impl (by norm_num) (by positivity)
        nlinarith
      linarith
    have hB : 10 ^ 4 * (R + ρ * ValuationSubringOverCondition + 1) * Real.log S ≤ 10 ^ 4 * (102 * S₁ ^ 4) * Real.log S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) hL0Impl
    nlinarith
  · show dist u (x ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry Z) ≤ o + ρ * δ + η
    have e1 := RadialMetricAction.distBound r (ρ • s) x (ρ • entropyFiltration w.A.toGaussianGeometry Z)
    rw [RadialMetricAction.distIdentity] at e1
    have e2 := mul_le_mul_of_nonneg_left hsdImpl kInProof
    have e3Impl := dist_triangle u (r ⊞₂ ρ • s) (x ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry Z)
    nlinarith

theorem logInProof_76 {S S₁ δ : ℝ} (hr : ParWidthFactorialBoundTestData S S₁ δ) {x : w.A.M.F} {R D o : ℝ} (h : w.IsHomogeneousSubalgebraCondition x R D o)
    (hR : R ≤ S₁) (hD : D ≤ S) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {η : ℝ} (hη : 1 / (8 * S₁) ≤ η)
    (hOneBound_22 : η ≤ 1) :
    w.IsHomogeneousSubalgebraCondition (projFixedByStabilizer Z x) (R + η) (D + 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S) (o + 2 * η) := by
  obtain ⟨r, hr', hd⟩ := h
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  obtain ⟨h1, hPowEqBy_6, hS, -, -, hl1Impl, -⟩ := hr.logEqExp
  have hValueNonneg_21 : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hMulEqBy_31 : 1 ≤ 8 * S₁ * η := by
    have h := hη
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hinv : 1 / S ≤ η := le_trans (one_div_le_one_div_of_le (by positivity) hPowEqBy_6) hη
  have hS₁ := hr.hPowBound_6
  have h5 := hr.powBoundInProof_120
  set a : ℝ := 2 * S₁ / η with ha
  have ha0 : 0 ≤ a := by positivity
  have haS : a ≤ 16 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ hValueNonneg_21]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have inlInr : 0 < N := Nat.succ_pos _
  have hNa : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have hNle : (N : ℝ) ≤ 256 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have e1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have e2 : a ^ 2 ≤ (16 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have depCondition_6 : 1 ≤ S₁ ^ 4 := one_le_pow₀ h1
  have h5' : 100 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (100 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 100 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have hPowEqBy_660 : 300 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (300 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 300 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have hNS : (N : ℝ) ≤ S := by linarith
  obtain ⟨u, hu, hud, -⟩ := isRatLeSqrt_3 w.bGt ω hS hinv hOneBound_22 (by linarith) hD hZImpl hr' inlInr hNS
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hNa
  have hSqrtEqMulNonneg : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast inlInr)
  have hMulEqFieldSimp_9 : a * η = 2 * S₁ := by rw [ha]; field_simp
  have hproj : 2 * R / Real.sqrt N ≤ η := by
    rw [div_le_iff₀ hSqrtEqMulNonneg]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have hL0Impl : 0 ≤ Real.log S := by linarith
    have realInProof_33 : (N : ℝ) * (R + 1) ≤ (256 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with     h0 | h0
      · exact mul_le_mul hNle (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0     := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (256 * S₁ ^ 4 + 2)    * (S₁ + 1) := by positivity
        linarith
    have e1 : (256 * S₁ ^ 4 + 2) * (S₁   + 1) ≤ 260 * S₁ ^ 5 := by nlinarith
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (realInProof_33.trans e1)
      (by norm_num : (0 : ℝ) ≤ 4 * 10    ^ 5)) hL0Impl
    nlinarith
  · have e1 := MatrixTranslateIsSymmPhaseCases.distBound_34 Z r x
    have e2 := dist_triangle u (projFixedByStabilizer Z r) (projFixedByStabilizer Z x)
    linarith

end ArtinLSeries.FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory
