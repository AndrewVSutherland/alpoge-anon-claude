module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.NEqNumLeTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem subIff_2 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
      IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q ∧ IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 R.q' ∧
      (Fintype.card subalgebraInProof.w.D : ℝ) * R.q' ≤ R.sc'.τ * subalgebraInProof.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have hLogEqLogNatCastNonneg_11 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun subalgebraInProof R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have hSubalgebraEqPowNonneg : (8 : ℝ) ≤ subalgebraInProof.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  obtain ⟨s, hs0, hSBound_4⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = subalgebraInProof.x := ⟨√(√subalgebraInProof.x), Real.sqrt_nonneg _, by
    calc √(√subalgebraInProof.x) ^ 4 = (√(√subalgebraInProof.x) ^ 2) ^ 2 := by ring
      _ = subalgebraInProof.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have hLogEqLogPos_4 : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have differentiableOnEqExp : Real.log subalgebraInProof.x ≤ 4 * s := by
    have h1 : Real.log subalgebraInProof.x = 4 * Real.log s := by rw [← hSBound_4, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.hOneLeCH R.hCHLeC
  have hT : (100 : ℝ) ≤ subalgebraInProof.sc.T := subalgebraInProof.sc.tEqLeSelfPowLe
  have isPreconnectedInProof_12 : subalgebraInProof.sc.T ≤ subalgebraInProof.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : subalgebraInProof.sc.T ≤ subalgebraInProof.h := le_trans isPreconnectedInProof_12 subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have hhT : subalgebraInProof.h ≤ subalgebraInProof.h * subalgebraInProof.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have hSubalgebraIdentity_15 : subalgebraInProof.h ≤ subalgebraInProof.sc.lo :=
    le_trans hhT (le_trans (le_self_pow₀ (by nlinarith) (by omega)) subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2)
  have hOneLeLo : (1 : ℝ) ≤ subalgebraInProof.sc.lo := by linarith
  have hLtOfMulLtMulLeft : subalgebraInProof.sc.lo ≤ subalgebraInProof.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.expLeAdd]; norm_num)
    have hw := R.sc'.existsComputableEffectiveCase P hP
    rw [R.hScEqSubalgebra, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have hHahnSeriesIdentity : (1 : ℝ) ≤ subalgebraInProof.sc.Y := by linarith
  have hY0Impl : (0 : ℝ) < subalgebraInProof.sc.Y := by linarith
  have hLogEqLogNonneg_33 : 0 ≤ Real.log subalgebraInProof.sc.Y := Real.log_nonneg hHahnSeriesIdentity
  have hLLeY : Real.log subalgebraInProof.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := subalgebraInProof.isDedekindDomainNeIsIntegral.hLogBound_5
    have h2 : B * Real.log subalgebraInProof.x ≤ max B 0 * Real.log subalgebraInProof.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hLogEqLogPos_4
    have h3 : max B 0 * Real.log subalgebraInProof.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left differentiableOnEqExp hB'
    linarith
  have hPowEqOneLePow_5 : (5 : ℝ) ≤ Q := by exact_mod_cast R.hQBound_2
  have hCastPosIdentity : (0 : ℝ) < subalgebraInProof.q := by exact_mod_cast Nat.pos_of_ne_zero subalgebraInProof.neZeroInProof.out
  have hExpEqBy_20 : Real.exp (subalgebraInProof.x ^ 2) ≤ subalgebraInProof.q := by
    have := Real.exp_le_exp.mpr subalgebraInProof.hPowLeLog
    rwa [Real.exp_log hCastPosIdentity] at this
  have hmqImpl : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 := by
    unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have hkeyImpl : (Q : ℝ) * subalgebraInProof.sc.Y ^ (subalgebraInProof.mvPolynomialInProof_5 + 4) ≤ subalgebraInProof.q := by
    refine le_trans ?_ hExpEqBy_20
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((subalgebraInProof.mvPolynomialInProof_5 + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have hl2Impl : Real.log subalgebraInProof.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hLogEqLogPos_4 differentiableOnEqExp 2
      have := mul_le_mul_of_nonneg_left hl2Impl hx0.le
      push_cast
      rw [hSBound_4]
      linarith
    have hprodImpl := mul_le_mul hMr hLLeY hLogEqLogNonneg_33 (by positivity)
    have hx2 : subalgebraInProof.x ^ 2 = s ^ 8 := by rw [← hSBound_4]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have e3Impl : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) hLogEqLogNatCastNonneg_11
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have hSubalgebraIdentity_10 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := by simp [SubalgebraGamPrimitiveElementData.q']
  have hPosOfNeZeroIdentity_2 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have hLogEqBy_11 : (1 : ℝ) ≤ subalgebraInProof.sc.lo ^ 3 := one_le_pow₀ hOneLeLo
  have realInProof_54 : (R.q' : ℝ) * subalgebraInProof.sc.lo ^ 3 ≤ subalgebraInProof.q := by rw [hSubalgebraIdentity_10]; exact R.hSubalgebraBound_3
  have hLeTransIdentity_42 : (R.q' : ℝ) ≤ subalgebraInProof.q := by nlinarith
  have hd : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.x := by
    have hdc : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.w.algebraMapInProof := subalgebraInProof.w.algebraMapInProof_5.finrankPos
    have hclImpl := subalgebraInProof.isDedekindDomainNeIsIntegral.algebraMapLeS
    have hLogLeLx : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 subalgebraInProof.w.algebraMapInProof with h1 | h1
    · have : subalgebraInProof.w.algebraMapInProof ≤ subalgebraInProof.w.algebraMapInProof ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have hd0Impl : (0 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := Nat.cast_nonneg _
  have hSubalgebraEqBy_19 : subalgebraInProof.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.hANonneg]) (Nat.cast_nonneg _)
      linarith [R.hANonneg]
    calc subalgebraInProof.x ^ 4 = subalgebraInProof.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.hSubalgebraBound_2
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith [R.hZBound]
  have hByIdentity_353 : (R.q₀ : ℝ) ≤ R.Z := by
    have hq0Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ hq0Impl (by omega)
    have hxp : 1 ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.hANonneg])
    have := R.hCardLeZ
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have hcTImpl : 1 ≤ gam_2 := by
    by_contra h0
    have h0Impl : gam_2 = 0 := by omega
    have := R.sc'.tEqLeSelfPowLe
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.hScEqGam, key gam_2 h0Impl] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.hScEqGam]; exact le_self_pow₀ hZ1 (by omega)
  have hCardEqBy_8 : (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log subalgebraInProof.q ≤ R.sc'.T := by
    have hl := subalgebraInProof.logBound_14
    have hLqNonneg : 0 ≤ Real.log subalgebraInProof.q := le_trans (sq_nonneg _) subalgebraInProof.hPowLeLog
    have h1 : (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log subalgebraInProof.q ≤ subalgebraInProof.x * (2 * subalgebraInProof.x ^ 2) :=
      mul_le_mul hd hl hLqNonneg hx0.le
    have h2 : subalgebraInProof.x * (2 * subalgebraInProof.x ^ 2) ≤ subalgebraInProof.x ^ 4 :=
      calc subalgebraInProof.x * (2 * subalgebraInProof.x ^ 2) = 2 * subalgebraInProof.x ^ 3 := by ring
        _ ≤ subalgebraInProof.x * subalgebraInProof.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = subalgebraInProof.x ^ 4 := by ring
    linarith
  have hSubgroupZModEqSubmodule : subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo ^ 4 ≤ subalgebraInProof.sc.Y ^ (subalgebraInProof.mvPolynomialInProof_5 + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLtOfMulLtMulLeft 4) (by positivity)
  have hPowEqOneLePow_52 : subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo ≤ subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hOneLeLo (by norm_num)) (by positivity)
  have hMulIdentity_19 : subalgebraInProof.sc.Y ^ (subalgebraInProof.mvPolynomialInProof_5 + 4) ≤ (Q : ℝ) * subalgebraInProof.sc.Y ^ (subalgebraInProof.mvPolynomialInProof_5 + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hProdNeMulNeZero_2 : (Q : ℝ) * (subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo ^ 4) ≤ subalgebraInProof.q :=
    le_trans (mul_le_mul_of_nonneg_left hSubgroupZModEqSubmodule (by linarith)) hkeyImpl
  unfold IntegralIdentityLogCondition
  rw [R.Y'_eq, R.hScEqSubalgebra]
  refine ⟨⟨by linarith, hCardEqBy_8⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.hSubalgebraStrictBound
    have hqQ : (subalgebraInProof.q : ℝ) < R.q' * ((Q : ℝ) * subalgebraInProof.sc.lo ^ 3) := by
      rw [hSubalgebraIdentity_10]; calc (subalgebraInProof.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo * ((Q : ℝ) * subalgebraInProof.sc.lo ^ 3) ≤ subalgebraInProof.q := by
      have : subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo * ((Q : ℝ) * subalgebraInProof.sc.lo ^ 3) =
          (Q : ℝ) * (subalgebraInProof.sc.Y ^ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.sc.lo ^ 4) := by ring
      rw [this]
      exact hProdNeMulNeZero_2
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs hqQ) (by positivity)).le
  · have := Real.log_le_log hPosOfNeZeroIdentity_2 hLeTransIdentity_42
    have hl : (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log subalgebraInProof.q :=
      mul_le_mul_of_nonneg_left this hd0Impl
    linarith
  ·
    have hAddLeFoldl := R.subalgebraMatrix_3
    have hSubmoduleDepIdentity_2 : R.scInProof_4.β⁻¹ ≤ R.sc'.τ := hAddLeFoldl.1.1.2
    have hNormEqNormPosIff : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
    have hNormEqLtOfLeOfLt_2 : 0 < R.scInProof_4.β := by
      refine lt_of_lt_of_le ?_ R.hSubalgebraBound_6
      have : 0 < subalgebraInProof.h := by linarith
      positivity
    have hMulEqLeMulOfOneLeLeft_4 := R.hSubalgebraBound_5
    have h32 : 32 * subalgebraInProof.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ subalgebraInProof.x ^ 2 := by
        have := mul_le_mul hSubalgebraEqPowNonneg hSubalgebraEqPowNonneg (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 4 :=
        calc 32 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 * subalgebraInProof.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = subalgebraInProof.x ^ 4 := by ring
      have hq1Impl : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
      exact le_trans e1 (le_trans hSubalgebraEqBy_19 (le_self_pow₀ hq1Impl (by norm_num)))
    have hLtOfLtOfLeIdentity_3 : 0 ≤ subalgebraInProof.h := by linarith
    have formHeightInProof_10 : R.scInProof_4.β * (32 * subalgebraInProof.x) ≤ subalgebraInProof.h := by
      have : subalgebraInProof.h * subalgebraInProof.x / (R.q₀ : ℝ) ^ 2 * (32 * subalgebraInProof.x) ≤ subalgebraInProof.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 hLtOfLtOfLeIdentity_3]
      nlinarith [mul_le_mul_of_nonneg_right hMulEqLeMulOfOneLeLeft_4 (by linarith : (0 : ℝ) ≤ 32 * subalgebraInProof.x)]
    have hSubalgebraEqLeTrans_16 : subalgebraInProof.h ≤ subalgebraInProof.sc.lo ^ 3 := le_trans hSubalgebraIdentity_15 (le_self_pow₀ hOneLeLo (by norm_num))
    have hMulLeMulOfNonnegRightIdentity_9 : 32 * (Fintype.card subalgebraInProof.w.D : ℝ) * R.q' * R.scInProof_4.β ≤ subalgebraInProof.q := by
      have h1 : 32 * (Fintype.card subalgebraInProof.w.D : ℝ) * R.q' * R.scInProof_4.β ≤ R.q' * (R.scInProof_4.β * (32 * subalgebraInProof.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.scInProof_4.β)]
      have h2 : (R.q' : ℝ) * (R.scInProof_4.β * (32 * subalgebraInProof.x)) ≤ R.q' * subalgebraInProof.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans formHeightInProof_10 hSubalgebraEqLeTrans_16) hPosOfNeZeroIdentity_2.le
      linarith
    have h3 : 32 * (Fintype.card subalgebraInProof.w.D : ℝ) * R.q' ≤ subalgebraInProof.q / R.scInProof_4.β := by
      rw [le_div_iff₀ hNormEqLtOfLeOfLt_2]; exact hMulLeMulOfNonnegRightIdentity_9
    have h4 : subalgebraInProof.q / R.scInProof_4.β ≤ R.sc'.τ * subalgebraInProof.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right hSubmoduleDepIdentity_2 hCastPosIdentity.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end ArtinLSeries.NEqNumLeTheory
