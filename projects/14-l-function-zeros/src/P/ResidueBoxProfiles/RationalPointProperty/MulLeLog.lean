module
public import P.ResidueBoxProfiles.ScaleIndicatorProfiles.BoxMap
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.RationalPointProperty.SubmoduleIdentity
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.MulSelfLeMulSelfLogSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

theorem logLePow_104 {S S₁ : ℝ} (hS₁ : 10 ^ 40 ≤ S₁) (hS : S₁ ^ 8 ≤ S) :
    S₁ ^ 7 * Real.log S ≤ S / 10 ^ 12 := by
  have hMulNonnegIdentity : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have hP0 : 0 < S₁ ^ 7 := pow_pos hMulNonnegIdentity 7
  have hS0 : 0 < S := lt_of_lt_of_le (pow_pos hMulNonnegIdentity 8) hS
  have hu1 : 1 ≤ S / S₁ ^ 8 := by rw [le_div_iff₀ (pow_pos hMulNonnegIdentity 8)]; linarith
  have factInProof_2 : S = S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by field_simp <;> ring
  have hLogBound_40 : Real.log S = Real.log (S / S₁ ^ 8) + 8 * Real.log S₁ := by
    rw [Real.log_div hS0.ne' (pow_pos hMulNonnegIdentity 8).ne', Real.log_pow]; push_cast; ring
  have hlu : Real.log (S / S₁ ^ 8) ≤ S / S₁ ^ 8 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < S / S₁ ^ 8)]
  have hsq := Real.sq_sqrt hMulNonnegIdentity.le
  have hSqrtEqMulNonneg := Real.sqrt_pos.2 hMulNonnegIdentity
  have hl1Impl : Real.log S₁ ≤ 2 * Real.sqrt S₁ := by
    have := Real.log_le_sub_one_of_pos hSqrtEqMulNonneg
    rw [Real.log_sqrt hMulNonnegIdentity.le] at this
    linarith
  have hSqrtEqSqrtNonneg_8 : 10 ^ 20 ≤ Real.sqrt S₁ := by
    have := Real.sqrt_le_sqrt (show ((10 : ℝ) ^ 20) ^ 2 ≤ S₁ by norm_num; linarith)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hC : 32 * 10 ^ 12 * Real.sqrt S₁ ≤ S₁ := by
    have := mul_le_mul_of_nonneg_left hSqrtEqSqrtNonneg_8 (Real.sqrt_nonneg S₁)
    have h2 : Real.sqrt S₁ * Real.sqrt S₁ = S₁ := Real.mul_self_sqrt hMulNonnegIdentity.le
    nlinarith
  have f1 : S₁ ^ 7 * Real.log (S / S₁ ^ 8) ≤ S₁ ^ 7 * (S / S₁ ^ 8) := mul_le_mul_of_nonneg_left hlu hP0.le
  have f2 : S₁ ^ 7 * Real.log S₁ ≤ S₁ ^ 7 * (2 * Real.sqrt S₁) := mul_le_mul_of_nonneg_left hl1Impl hP0.le
  have f3Impl : S₁ ^ 7 * (32 * 10 ^ 12 * Real.sqrt S₁) ≤ S₁ ^ 7 * S₁ := mul_le_mul_of_nonneg_left hC hP0.le
  have f4 : S₁ ^ 7 * S₁ ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ := by
    have := mul_le_mul_of_nonneg_left hu1 (mul_pos hP0 hMulNonnegIdentity).le
    linarith
  have f5 : S₁ ^ 7 * (S / S₁ ^ 8) * (2 * 10 ^ 12) ≤ S₁ ^ 7 * (S / S₁ ^ 8) * S₁ :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP0.le (by linarith))
  rw [hLogBound_40]
  nth_rewrite 2 [factInProof_2]
  linarith

theorem oneBound_71 (β : ℝ) (r : ℕ) (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by
  have h : ((artinLSeriesCutOutInWeight β r - l + r : ℕ) : ℝ≥0) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) := by
    exact_mod_cast (show artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight_2 β r by unfold artinLSeriesCutOutInWeight_2; omega)
  have := div_le_one_of_le₀ h (by positivity)
  unfold artinLSeriesCutOutInWeight_4
  exact_mod_cast this

theorem sumLeAdd (β : ℝ) (r : ℕ) : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by
  refine (Finset.sum_le_sum fun l _ => oneBound_71 β r l).trans ?_
  simp

theorem submoduleSetoid {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} (hr : 1 ≤ r)
    {q : ℕ} [NeZero q] (v : SpecAlgebraicClosureCarrier) (q' : ℕ) [NeZero q'] (Y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)) :
    submoduleInProof_46 (setoidInProof (β := β) v q' Y) ≤ submoduleInProof_46 Y := by
  have h1 := ArtinLSeries.ShiftedCoefficientFamilies.submoduleBound_13 (w := w) (q := fun _ : SubringOrderExponentTestData Φ β r => q) (q' := fun _ : SubringOrderExponentTestData Φ β r => q')
    v (2 * r : ℝ≥0) (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) Y)
  rw [ArtinLSeries.RampProfiles.SmulBigOperatorsTheory.submoduleIdentity_65] at h1
  unfold setoidInProof
  rw [ArtinLSeries.RampProfiles.SmulBigOperatorsTheory.submoduleIdentity_65]
  have hρ : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have : 0 < artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
    exact_mod_cast this
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h1 ⊢
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] at h2

theorem addLeLog_20 {ρ r' N z R D δ S S₁ W K : ℝ} (hK : 10 ^ 40 ≤ K) (hρ : 2 ≤ ρ) (hr' : 0 ≤ r') (hN : 0 ≤ N)
    (hz : 1 ≤ z) (hR : 0 ≤ R) (hPolynomialGtAlgebraMap : 0 ≤ W) (hW1Impl : W ≤ r' + 1) (hr : ElimBoundHRData S S₁ δ)
    (hS₁ : K * ρ * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁) * (r' + 1) ≤ S₁)
    (hD : ρ * (r' + 1) ^ 2 * D ≤ S / 10 ^ 10) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * D + (r' + 1) * S₁ ^ 6 * Real.log S ≤ S ∧
    1 ≤ Real.sqrt ((r' + 1) * (N * z + 1)) ∧ Real.sqrt ((r' + 1) * (N * z + 1)) ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧
    ρ * ((r' + 1) * (R + δ)) + 20 * (ρ + 1) * Real.sqrt ((r' + 1) * (N * z + 1)) *
      (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) + ρ + 3 ≤ S₁ ∧
    ρ * (W * D + (r' + 1) * S₁ ^ 6 * Real.log S) + (ρ + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 ∧
    Real.sqrt ((r' + 1) * (N * z + 1)) * (1 + Real.log (Real.sqrt ((r' + 1) * (N * z + 1)) / δ)) ≤
      3 * ((r' + 1) * (R + 1 + Real.sqrt (N * z + 1) * Real.log S₁)) := by
  have hPowEqPowPos_12 := hr.hPowBound_6
  have hMulBound_32 := hr.hLe_9
  have hδ1 := hr.hOneBound
  have frameInProof_11 := hr.hPowLeS_2
  have hSBound_3 := hr.hPowLeS
  have hMulNonnegIdentity : 0 < S₁ := by linarith
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr hMulNonnegIdentity) hMulBound_32
  have logInProof_152 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hMulNonnegIdentity]; linarith [Real.exp_one_lt_d9]
  have hLogBound_40 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have reflInProof_9 : 0 ≤ N * z := mul_nonneg hN (by linarith)
  set A := Real.sqrt (N * z + 1) with hAEqAdd
  have hA1 : 1 ≤ A := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ N * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hA0Impl : 0 ≤ A := by linarith
  set X := R + 1 + A * Real.log S₁ with hAlgebraMapEqEval
  have modInProof : A ≤ A * Real.log S₁ := le_mul_of_one_le_right hA0Impl logInProof_152
  have hX1 : 1 ≤ X := by linarith
  set B := Real.sqrt (r' + 1) with hBdefImpl
  have hB1 : 1 ≤ B := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ r' + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hPowEqSqSqrt_2 : B ^ 2 = r' + 1 := Real.sq_sqrt (by linarith)
  have hBle : B ≤ r' + 1 := by
    have : B * 1 ≤ B * B := mul_le_mul_of_nonneg_left hB1 (by linarith)
    linarith
  set σ := Real.sqrt ((r' + 1) * (N * z + 1)) with hRoots_5
  have hSqrtMulIdentity : σ = B * A := Real.sqrt_mul (by linarith) _
  have hσ1 : 1 ≤ σ := by rw [hSqrtMulIdentity]; exact one_le_mul_of_one_le_of_one_le hB1 hA1
  have algebraMapInProof_167 : σ ≤ (r' + 1) * A := by rw [hSqrtMulIdentity]; exact mul_le_mul_of_nonneg_right hBle hA0Impl
  have hQ1Impl : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have hQP : (r' + 1) * X * 1 ≤ (r' + 1) * X * ρ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hPowEqLeMulOfOneLeRight_2 : ρ * 1 ≤ ρ * (X * (r' + 1)) :=
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hX1 (by linarith)) (by linarith)
  have hP0 : 0 ≤ ρ * X * (r' + 1) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hLeTransIdentity_23 : (r' + 1) * 1 ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (by linarith)
  have hKP : 10 ^ 40 * (ρ * X * (r' + 1)) ≤ S₁ :=
    le_trans (mul_le_mul_of_nonneg_right hK hP0) (by linarith)
  have hPowIdentity_484 : 10 ^ 40 ≤ S₁ := by linarith
  have hPL := logLePow_104 hPowIdentity_484 frameInProof_11
  have hSubmoduleEqLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogBound_40
  have hL : S₁ * (S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 12 := by
    have : S₁ * (S₁ ^ 6 * Real.log S) = S₁ ^ 7 * Real.log S := by ring
    linarith
  have hρr : ρ * (r' + 1) * 1 ≤ ρ * (r' + 1) * X := mul_le_mul_of_nonneg_left hX1 (mul_nonneg (by linarith) (by linarith))
  have g1 : (ρ * (r' + 1)) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) hSubmoduleEqLogNonneg
  have g2 : (ρ + 3) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) hSubmoduleEqLogNonneg
  have continuousLinearMapInProof : (r' + 1) * (S₁ ^ 6 * Real.log S) ≤ S₁ * (S₁ ^ 6 * Real.log S) :=
    mul_le_mul_of_nonneg_right (by linarith) hSubmoduleEqLogNonneg
  have hDrestrict : (r' + 1) * D ≤ S / 10 ^ 10 ∧ ρ * (W * D) ≤ S / 10 ^ 10 := by
    rcases le_or_gt 0 D with hD0 | hD0
    · have e1 : W * D ≤ (r' + 1) * D := mul_le_mul_of_nonneg_right hW1Impl hD0
      have e2 : (r' + 1) * D ≤ (ρ * (r' + 1)) * ((r' + 1) * D) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) hD0)
          (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      have e3Impl : ρ * (W * D) ≤ ρ * ((r' + 1) * D) := mul_le_mul_of_nonneg_left e1 (by linarith)
      have e4 : ρ * ((r' + 1) * D) ≤ ρ * ((r' + 1) * ((r' + 1) * D)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (mul_nonneg (by linarith) hD0) (by linarith))
          (by linarith)
      constructor <;> linarith
    · have e1 : 0 ≤ W * (-D) := mul_nonneg hPolynomialGtAlgebraMap (by linarith)
      have e2 : 0 ≤ ρ * (W * (-D)) := mul_nonneg (by linarith) e1
      have e3Impl : 0 ≤ (r' + 1) * (-D) := mul_nonneg (by linarith) (by linarith)
      constructor <;> linarith
  have hValuationEqBy_23 : 1 / δ ≤ S₁ := by
    rw [div_le_iff₀ hValueNonneg]; rw [div_le_iff₀ hMulNonnegIdentity] at hMulBound_32; linarith
  have hOneLeMul_3 : (r' + 1) * A ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ballInProof_13 : σ ≤ S₁ := by linarith
  have hSqrtIdentity : σ / δ ≤ S₁ ^ 2 := by
    rw [div_eq_mul_one_div, sq]; exact mul_le_mul ballInProof_13 hValuationEqBy_23 (one_div_pos.mpr hValueNonneg).le hMulNonnegIdentity.le
  have hLogEqBy_61 : Real.log (σ / δ) ≤ 2 * Real.log S₁ := by
    have := Real.log_le_log (div_pos (by linarith) hValueNonneg) hSqrtIdentity
    rw [Real.log_pow] at this; push_cast at this; linarith
  have k1Impl : σ * (1 + Real.log (σ / δ)) ≤ σ * (3 * Real.log S₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have k2Impl : σ * Real.log S₁ ≤ (r' + 1) * A * Real.log S₁ := mul_le_mul_of_nonneg_right algebraMapInProof_167 (by linarith)
  have k3 : (r' + 1) * (A * Real.log S₁) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hAddBound_26 : σ * (1 + Real.log (σ / δ)) ≤ 3 * ((r' + 1) * X) := by linarith
  have k4 : (ρ + 1) * (σ * (1 + Real.log (σ / δ))) ≤ (ρ + 1) * (3 * ((r' + 1) * X)) :=
    mul_le_mul_of_nonneg_left hAddBound_26 (by linarith)
  have k5 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * X) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by linarith)
  have k6 : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have frameInProof_6 : (r' + 1) * (R + 1) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨by linarith, by linarith, hσ1, ballInProof_13, by linarith, by linarith, by linarith, by linarith, hAddBound_26⟩

theorem addBound_283 {t K r' X B R δ o R₀ hInlIdentity_18 : ℝ} (ht : 1 ≤ t) (hK : 10 ^ 40 ≤ K) (hr' : 0 ≤ r') (hX1 : 1 ≤ X)
    (hB : 1 ≤ B) (ho : 0 ≤ o) (hδ : δ ≤ 1) (commuteInProof_57 : R + δ ≤ X) (hAddBound_26 : hInlIdentity_18 ≤ 3 * ((r' + 1) * X))
    (hR₀ : t * (K * X * (r' + 1) + K * B * (o + 1)) + 2 ≤ R₀) :
    t * ((r' + 1) * (R + δ) + 40 * hInlIdentity_18 + 4 + (B * o + δ + 6 * δ)) + 4 ≤ R₀ := by
  have f1 : (r' + 1) * (R + δ) ≤ (r' + 1) * X := mul_le_mul_of_nonneg_left commuteInProof_57 (by linarith)
  have f2 : 1 ≤ (r' + 1) * X := one_le_mul_of_one_le_of_one_le (by linarith) hX1
  have f3Impl : 127 * ((r' + 1) * X) ≤ K * ((r' + 1) * X) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have f4 : 7 * (B * (o + 1)) ≤ K * (B * (o + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by linarith))
  have f5 : 0 ≤ B * o := mul_nonneg (by linarith) ho
  have hI : (r' + 1) * (R + δ) + 40 * hInlIdentity_18 + 4 + (B * o + δ + 6 * δ) + 2 ≤ K * X * (r' + 1) + K * B * (o + 1) := by
    linarith
  have pairIdentity_2 := mul_le_mul_of_nonneg_left hI (by linarith : (0 : ℝ) ≤ t)
  linarith

theorem mulLeLog_10 {t K subringMvPolynomial_2 B r' ν o δ R₀ SupportMonomialCondition_2 submoduleInProof_23 submoduleDivisorsImage divisorsImage valuationIdentity_254 M ModelSequenceOfBlowupsCondition GrpOverDetCondition k3 : ℝ} (hk3 : k3 = 3)
    (ht : 1 ≤ t) (hK : 10 ^ 40 * (|subringMvPolynomial_2| + 1) ≤ K) (hB : 1 ≤ B) (hB2 : B ^ 2 = r' + 1) (hν : 0 ≤ ν)
    (ho : 0 ≤ o) (hδ : δ ≤ 1) (hR₀ : 2 ≤ R₀) (hAddLeL : 0 ≤ submoduleInProof_23) (hValueNonneg_95 : 0 ≤ ModelSequenceOfBlowupsCondition) (frameInProof_5 : ModelSequenceOfBlowupsCondition ≤ 7 / 5)
    (hValueNonneg_117 : 0 ≤ GrpOverDetCondition) (frameInProof_14 : GrpOverDetCondition ≤ 2 * Real.log (2 * R₀)) (hValueNonneg_140 : 0 ≤ valuationIdentity_254) (hM0Impl : 0 ≤ M)
    (hM : M ≤ t * (B * ν + (B * o + δ + 6 * δ)) + 4) (hCsubN : valuationIdentity_254 ≤ 3 * M ^ 2)
    (numInProof_5 : divisorsImage ≤ 3 * (t * (SupportMonomialCondition_2 + (r' + 1) * submoduleInProof_23 + 3 * submoduleInProof_23)))
    (hF : submoduleDivisorsImage ≤ divisorsImage + subringMvPolynomial_2 * k3 ^ 2 * ModelSequenceOfBlowupsCondition * valuationIdentity_254 + subringMvPolynomial_2 * k3 * R₀ * GrpOverDetCondition) :
    submoduleDivisorsImage / (k3 * t) ≤ SupportMonomialCondition_2 + K * t * (r' + 1) * (ν + o + 1) ^ 2 + K * R₀ * Real.log (2 * R₀) / t +
      K * (r' + 1) ^ 2 * submoduleInProof_23 := by
  subst hk3
  have ht0Impl : 0 < t := by linarith
  have hK1 : 10 ^ 40 ≤ K := by linarith [abs_nonneg subringMvPolynomial_2]
  have hLogEqLogNonneg_120 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  have hr1 : 1 ≤ r' + 1 := by nlinarith
  have hY0Impl : 0 ≤ (r' + 1) * (ν + o + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have a1 : t * δ ≤ t := mul_le_of_le_one_right (by linarith) hδ
  have a2 : t ≤ t * B := le_mul_of_one_le_right (by linarith) hB
  have a3 : 0 ≤ t * B * (ν + o) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hSin : M ≤ 11 * (t * B * (ν + o + 1)) := by linarith
  have hM2 : M ^ 2 ≤ 121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by
    have h1 := mul_self_le_mul_self hM0Impl hSin
    have h2 : (11 * (t * B * (ν + o + 1))) * (11 * (t * B * (ν + o + 1))) =
        121 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) := by rw [← hB2]; ring
    have h3 : M ^ 2 = M * M := sq M
    linarith
  have hT0Impl : 0 ≤ t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2) := mul_nonneg (sq_nonneg _) hY0Impl
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * t)]
  have e1 : K * R₀ * Real.log (2 * R₀) / t * (3 * t) = 3 * (K * R₀ * Real.log (2 * R₀)) := by
    field_simp <;> ring
  have hsq : r' + 1 ≤ (r' + 1) ^ 2 := by nlinarith
  have extInProof_14 : 4 * (r' + 1) ^ 2 ≤ K * (r' + 1) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have f1 : t * submoduleInProof_23 * ((r' + 1) + 3) ≤ t * submoduleInProof_23 * (K * (r' + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hAddLeL)
  have f2 : subringMvPolynomial_2 * (9 * ModelSequenceOfBlowupsCondition * valuationIdentity_254) ≤ |subringMvPolynomial_2| * (9 * ModelSequenceOfBlowupsCondition * valuationIdentity_254) :=
    mul_le_mul_of_nonneg_right (le_abs_self subringMvPolynomial_2) (mul_nonneg (mul_nonneg (by norm_num) hValueNonneg_95) hValueNonneg_140)
  have f3Impl : ModelSequenceOfBlowupsCondition * valuationIdentity_254 ≤ 7 / 5 * valuationIdentity_254 := mul_le_mul_of_nonneg_right frameInProof_5 hValueNonneg_140
  have f4 : |subringMvPolynomial_2| * (9 * ModelSequenceOfBlowupsCondition * valuationIdentity_254) ≤ |subringMvPolynomial_2| * (4574 * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have f5 : 4574 * |subringMvPolynomial_2| * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) ≤
      3 * K * (t ^ 2 * ((r' + 1) * (ν + o + 1) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg subringMvPolynomial_2]) hT0Impl
  have pairIdentity_2 : subringMvPolynomial_2 * (3 * R₀ * GrpOverDetCondition) ≤ |subringMvPolynomial_2| * (3 * R₀ * GrpOverDetCondition) :=
    mul_le_mul_of_nonneg_right (le_abs_self subringMvPolynomial_2) (mul_nonneg (by linarith) hValueNonneg_117)
  have valueEqZero_24 : |subringMvPolynomial_2| * (3 * R₀ * GrpOverDetCondition) ≤ |subringMvPolynomial_2| * (3 * R₀ * (2 * Real.log (2 * R₀))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left frameInProof_14 (by linarith)) (abs_nonneg _)
  have subgroupRelFderivIdentity : 6 * |subringMvPolynomial_2| * (R₀ * Real.log (2 * R₀)) ≤ 3 * K * (R₀ * Real.log (2 * R₀)) :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg subringMvPolynomial_2]) (mul_nonneg (by linarith) hLogEqLogNonneg_120)
  linarith

end ArtinLSeries.CutOutInWeightImpl.MulSelfLeMulSelfLogSqrtTheory

