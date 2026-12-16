import P.EffectiveHeightBounds.SkolemAndPositivity.CEqCoeff
import P.EffectiveHeightBounds.SkolemAndPositivity.ComputableCondition
import P.EffectiveHeightBounds.SkolemAndPositivity.FactorialSkolemPeriod
import P.EffectiveHeightBounds.SkolemAndPositivity.AlgebraMapLam
import P.EffectiveHeightBounds.SkolemAndPositivity.HformFactorialPos
import P.EffectiveHeightBounds.SkolemAndPositivity.HformIntCastIm
import P.EffectiveHeightBounds.SkolemAndPositivity.Hform
import P.EffectiveHeightBounds.SkolemAndPositivity.NatDegreeLeRfl
import P.EffectiveHeightBounds.LinearRecurrences.UnivStrictBound

noncomputable section

namespace Arithmetic.Roth.Positivity

open Arithmetic.Roth.Subspace Polynomial

section Bounded

variable {K : Type} [Field K]

theorem mapMulNormMul {X Y : ℝ} {x y : K} (hx : IsIntegralCondition X x)
    (hy : IsIntegralCondition Y y) : IsIntegralCondition (X * Y) (x * y) :=
  ⟨hx.1.mul hy.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (hx.2 σ))⟩

theorem mapAddNormAddLe {X Y : ℝ} {x y : K} (hx : IsIntegralCondition X x)
    (hy : IsIntegralCondition Y y) : IsIntegralCondition (X + Y) (x + y) :=
  ⟨hx.1.add hy.1, fun σ => by
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem mapSubNormSubLe {X Y : ℝ} {x y : K} (hx : IsIntegralCondition X x)
    (hy : IsIntegralCondition Y y) : IsIntegralCondition (X + Y) (x - y) :=
  ⟨hx.1.sub hy.1, fun σ => by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hx.2 σ) (hy.2 σ))⟩

theorem mapPowNormPow {X : ℝ} {x : K} (hx : IsIntegralCondition X x) (n : ℕ) :
    IsIntegralCondition (X ^ n) (x ^ n) :=
  ⟨hx.1.pow n, fun σ => by
    rw [map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.2 σ) n⟩

variable [NumberField K]

theorem powLeNorm_3 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hX : 1 ≤ X) (hx : IsIntegralCondition X x) (hx0 : x ≠ 0)
    (hy : IsIntegralCondition Y y) (hy0 : y ≠ 0) : (X ^ d * Y)⁻¹ ≤ ‖σ x / σ y‖ := by
  have powersInProof : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := powersInProof.trans_le (hy.2 σ)
  have hDerivativeIdentity_3 : (X ^ d)⁻¹ ≤ ‖σ x‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hX hd)).trans
      (finrankLeNorm_5 σ hX hx hx0)
  have hYEqSingle : Y⁻¹ * ‖σ y‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hY, mul_one]
    exact hy.2 σ
  rw [norm_div, le_div_iff₀ powersInProof, mul_inv, mul_assoc]
  calc (X ^ d)⁻¹ * (Y⁻¹ * ‖σ y‖) ≤ (X ^ d)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hYEqSingle (inv_nonneg.mpr (pow_nonneg (by linarith) d))
    _ = (X ^ d)⁻¹ := mul_one _
    _ ≤ ‖σ x‖ := hDerivativeIdentity_3

theorem normLePow_56 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d) {X Y : ℝ}
    {x y : K} (hY : 1 ≤ Y) (hx : IsIntegralCondition X x) (hy : IsIntegralCondition Y y)
    (hy0 : y ≠ 0) : ‖σ x / σ y‖ ≤ X * Y ^ d := by
  have powersInProof : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have differentiableOnBall_3 : 0 < Y ^ d := pow_pos (by linarith) d
  have hClosedBallMembership : 0 ≤ X := (norm_nonneg _).trans (hx.2 σ)
  have hy' : (Y ^ d)⁻¹ ≤ ‖σ y‖ :=
    (inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hY hd)).trans
      (finrankLeNorm_5 σ hY hy hy0)
  rw [norm_div, div_le_iff₀ powersInProof]
  calc ‖σ x‖ ≤ X := hx.2 σ
    _ = X * Y ^ d * (Y ^ d)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ differentiableOnBall_3.ne', mul_one]
    _ ≤ X * Y ^ d * ‖σ y‖ := mul_le_mul_of_nonneg_left hy' (mul_nonneg hClosedBallMembership differentiableOnBall_3.le)

theorem powBoundInProof_1090 {X Y T : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hNormLeT : X ≤ T) (logInProof_158 : Y ≤ T)
    (d : ℕ) : X ^ d * Y ≤ T ^ (d + 1) := by
  rw [pow_succ]
  exact mul_le_mul (pow_le_pow_left₀ hX hNormLeT d) logInProof_158 hY (pow_nonneg (hX.trans hNormLeT) d)

theorem powLeNorm_11 (σ : K →+* ℂ) {d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    {X Y T : ℝ} {x y : K} (hX : 1 ≤ X) (hNormLeT : X ≤ T) (logInProof_158 : Y ≤ T)
    (hx : IsIntegralCondition X x) (hx0 : x ≠ 0) (hy : IsIntegralCondition Y y) (hy0 : y ≠ 0) :
    (T ^ (d + 1))⁻¹ ≤ ‖σ x / σ y‖ := by
  have powersInProof : 0 < ‖σ y‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hy0)
  have hY : 0 < Y := powersInProof.trans_le (hy.2 σ)
  exact (inv_anti₀ (mul_pos (pow_pos (by linarith) d) hY)
    (powBoundInProof_1090 (by linarith) hY.le hNormLeT logInProof_158 d)).trans
      (powLeNorm_3 σ hd hX hx hx0 hy hy0)

end Bounded

theorem powBoundInProof_1342 {X : ℝ} (hX : 0 < X) (n : ℕ) : 1 / (X + 1) ^ n ≤ (X ^ n)⁻¹ := by
  rw [one_div]
  exact inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (by linarith) n)

theorem finrankNeCoeff {k H : ℕ} {a : Fin k → ℤ} {u : ℕ → ℤ}
    (hrec : IsRecurrence k H a u) {r : ℕ} (hr : r < skolemPeriod k) {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (hform : IsClassForm u (skolemPeriod k) r β Q) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (D : K),
      Module.finrank ℚ K ≤ k.factorial ∧ D ≠ 0 ∧
      IsIntegralCondition ((factorialSkolemPeriod k H : ℝ) + 1) D ∧
      ∀ i, ∃ t : K, σ t = β i ∧ IsIntegralCondition ((factorialSkolemPeriod k H : ℝ) + 1) t ∧
        ∀ n, ∃ y : K, IsIntegralCondition ((factorialSkolemPeriod k H : ℝ) + 1) y ∧
          (Q i).coeff n = σ y / σ D := by
  obtain ⟨K, fractionRingMvPolynomial_13, iN, σ, -, hdegImpl, -, hAevalIdentity_7⟩ :=
    skolemPeriodFactorialPos_2 k H a u hrec
  obtain ⟨s', β', Q', D, hD0, hDb, hLogEqBy_3, hQb, hCoeffIdentity_5⟩ := hAevalIdentity_7 r hr
  have hle : ((factorialSkolemPeriod k H : ℕ) : ℝ) ≤ (factorialSkolemPeriod k H : ℝ) + 1 := by
    linarith
  refine ⟨K, fractionRingMvPolynomial_13, iN, σ, D, hdegImpl, hD0, arithmeticRoth_59 hle hDb, fun i => ?_⟩
  obtain ⟨i', hβ', hQ'⟩ := existsUnivImage natDegreeLeRfl hform hCoeffIdentity_5 i
  have hComputable_13 : σ (β' i') = β i := hβ'
  have hAevalDistinct_6 : C (σ D)⁻¹ * (Q' i').map σ = Q i := hQ'
  refine ⟨β' i', hComputable_13, arithmeticRoth_59 hle (hLogEqBy_3 i'), fun n =>
    ⟨(Q' i').coeff n, arithmeticRoth_59 hle (hQb i' n), ?_⟩⟩
  rw [← hAevalDistinct_6, coeff_C_mul, coeff_map, inv_mul_eq_div]

theorem factorialGt_16 :
    IsRecurrenceSkolemPeriodCondition_8 (fun k H => (factorialSkolemPeriod k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (factorialSkolemPeriod k H + 1) ^ (k.factorial + 1))
      (fun k H => 2 * (factorialSkolemPeriod k H + 1) ^ (k.factorial + 1))
      (fun k H => (5 * (factorialSkolemPeriod k H + 1)) ^ (2 * (k.factorial + 1)))
      (fun k H => (3 * (factorialSkolemPeriod k H + 1)) ^ (k.factorial + 1)) := by
  intro k H a' u hrec r hr s β Q hform hD hcrit hst hLdNonneg
  have hcan := hformHconj natDegreeLeRfl hformFactorialPos
  obtain ⟨-, hq, hclImpl⟩ := hcan k H a' u hrec r hr s β Q hform
  have hs : 0 < s := (dominantModulusPos hform.2.1 hD).1
  obtain ⟨i₀, hi₀, starRingEndInProof_7⟩ := hformIntCastIm k H a' u hrec r hr s β Q hform hs hLdNonneg
  obtain ⟨he, j, hj, hMulLeAdd, starRingEndInProof_8⟩ :=
    hform_2 hcan k H a' u hrec r hr s β Q hform hs hst hLdNonneg
  obtain ⟨j', -, hEqInProof_72, hRealEqTrue, hb1, hA, hl1Impl, hlr, hsh⟩ :=
    cEqCoeff hform.1 hq hclImpl hi₀ starRingEndInProof_7 hj hMulLeAdd starRingEndInProof_8 he hD hcrit hst hLdNonneg
  obtain ⟨K, fractionRingMvPolynomial_13, iN, σ, D, hdegImpl, hD0, hDb, hdata⟩ := finrankNeCoeff hrec hr hform
  set M : ℝ := (factorialSkolemPeriod k H : ℝ) + 1 with hMdefImpl
  have hM : 1 ≤ M := by
    rw [hMdefImpl]
    linarith [(Nat.cast_nonneg (factorialSkolemPeriod k H) : (0 : ℝ) ≤ _)]
  have hM0Impl : 0 < M := by linarith
  obtain ⟨p, hp, hpb, hcp⟩ := hdata i₀
  obtain ⟨t, ht, htbImpl, hct⟩ := hdata j
  obtain ⟨-, -, -, algebraMapInProof_149⟩ := hdata j'
  obtain ⟨a1, hComputable_28, ha1Impl⟩ := hcp 1
  obtain ⟨a0, hComputable_29, ha0⟩ := hcp 0
  obtain ⟨x1, hPowEqBy_197, hx1⟩ := hct 1
  obtain ⟨x0, hComputable_25, hx0⟩ := hct 0
  obtain ⟨y1Impl, hComputable_26, hy1⟩ := algebraMapInProof_149 1
  obtain ⟨y0Impl, hTrdeg, hy0⟩ := algebraMapInProof_149 0
  have hAlgEquivIdentity : σ D ≠ 0 := (map_ne_zero σ).mpr hD0
  have hp0 : p ≠ 0 := fun h => hform.2.1 i₀ (by rw [← hp, h, map_zero])
  have hCardEqLeAddRight : σ p ≠ 0 := (map_ne_zero σ).mpr hp0
  have hStarRingEndEqCoeffMap_2 : starRingEnd ℂ ((Q j).coeff 1) = σ y1Impl / σ D := by rw [← hy1, hEqInProof_72, coeff_map]
  have hStarRingEndEqCoeffMap : starRingEnd ℂ ((Q j).coeff 0) = σ y0Impl / σ D := by rw [← hy0, hEqInProof_72, coeff_map]
  have himImpl : ∀ n, ((Q i₀).coeff n).im = 0 := fun n => by
    have h := congrArg (fun P => P.coeff n) hRealEqTrue
    simp only [coeff_map] at h
    have h2 := congrArg Complex.im h
    rw [Complex.conj_im] at h2
    linarith
  set A := ((Q i₀).coeff 1).re with hAEqAdd
  set z : ℂ := -2 * starRingEnd ℂ ((Q j).coeff 1) / (A : ℂ) with ratFunc_83
  set c : ℂ := (Q j).coeff 0 * z with hCEqAdd
  obtain ⟨hz1Impl, hToRealEqENNReal, hLtInProof_10, hshapeImpl⟩ := hsh A z c rfl rfl rfl
  have hasCompactSupportInProof_5 : (A : ℂ) = σ a1 / σ D := by
    rw [← ha1Impl]
    exact Complex.ext (by simp [hAEqAdd]) (by simp [himImpl 1])
  have hSqrtEqBy_14 : a1 ≠ 0 := fun h => by
    rw [h, map_zero, zero_div] at hasCompactSupportInProof_5
    exact hToRealEqENNReal.ne' (Complex.ofReal_eq_zero.mp hasCompactSupportInProof_5)
  have hMapNeZeroDistinct_8 : σ a1 ≠ 0 := (map_ne_zero σ).mpr hSqrtEqBy_14
  have hPowLeS_5 : x1 ≠ 0 := fun h => hb1 (by rw [hx1, h, map_zero, zero_div])
  have hByIdentity_46 : ‖(Q j).coeff 1‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx1, pow_succ']
    exact normLePow_56 σ hdegImpl hM hPowEqBy_197 hDb hD0
  have hCoeffEqBy_3 : ‖(Q j).coeff 0‖ ≤ M ^ (k.factorial + 1) := by
    rw [hx0, pow_succ']
    exact normLePow_56 σ hdegImpl hM hComputable_25 hDb hD0
  have hcnImpl : ‖c‖ = ‖(Q j).coeff 0‖ := by rw [hCEqAdd, norm_mul, hz1Impl, mul_one]
  have hMp : 0 < M ^ (k.factorial + 1) := pow_pos hM0Impl _
  refine ⟨β j / (dominantModulus β : ℂ), z, A, -2 * c.im, -2 * c.re,
    ((Q i₀).coeff 0).re + 2 * c.re, hl1Impl, hz1Impl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hshapeImpl⟩
  ·
    push_cast
    rw [← hMdefImpl]
    have hlowImpl : (M ^ (k.factorial + 1))⁻¹ ≤ ‖(Q j).coeff 1‖ := by
      rw [hx1]
      exact powLeNorm_11 σ hdegImpl hM le_rfl le_rfl hPowEqBy_197 hPowLeS_5 hDb hD0
    calc 1 / (M ^ (k.factorial + 1) + 1) ≤ (M ^ (k.factorial + 1))⁻¹ := by
          rw [one_div]
          exact inv_anti₀ hMp (by linarith)
      _ ≤ ‖(Q j).coeff 1‖ := hlowImpl
      _ ≤ A := by rw [hA]; linarith [norm_nonneg ((Q j).coeff 1)]
  · push_cast
    rw [← hMdefImpl, hA]
    linarith
  · push_cast
    rw [← hMdefImpl]
    calc |-2 * c.im| = 2 * |c.im| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [hcnImpl]; linarith
  · push_cast
    rw [← hMdefImpl]
    calc |-2 * c.re| = 2 * |c.re| := by rw [abs_mul]; norm_num
      _ ≤ 2 * ‖c‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm c) (by norm_num)
      _ ≤ 2 * M ^ (k.factorial + 1) := by rw [hcnImpl]; linarith
  ·
    intro q hq
    push_cast
    rw [← hMdefImpl]
    have hlq : (β j / (dominantModulus β : ℂ)) ^ q - 1 = σ (t ^ q - p ^ q) / σ (p ^ q) := by
      rw [← hi₀, ← hp, ← ht, map_sub, map_pow, map_pow, div_pow,
        div_sub_one (pow_ne_zero _ hCardEqLeAddRight)]
    have htp : t ^ q - p ^ q ≠ 0 := fun h => hlr q hq (by
      rw [← sub_eq_zero, hlq, h, map_zero, zero_div])
    have hMq : 1 ≤ M ^ q := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ q := le_self_pow₀ (by norm_num) hq.ne'
    have hNormLeT : M ^ q + M ^ q ≤ (3 * M) ^ q := by
      rw [mul_pow]
      nlinarith
    have logInProof_158 : M ^ q ≤ (3 * M) ^ q := pow_le_pow_left₀ hM0Impl.le (by linarith) q
    have hb := powLeNorm_11 σ hdegImpl (by linarith) hNormLeT logInProof_158
      (mapSubNormSubLe (mapPowNormPow htbImpl q) (mapPowNormPow hpb q))
      htp (mapPowNormPow hpb q) (pow_ne_zero q hp0)
    have e : ((3 * M) ^ q) ^ (k.factorial + 1) = ((3 * M) ^ (k.factorial + 1)) ^ q := by
      rw [← pow_mul, ← pow_mul, mul_comm q]
    rw [← hlq, e] at hb
    exact (powBoundInProof_1342 (pow_pos (by linarith) _) q).trans hb
  ·
    intro m hNeInProof
    push_cast
    rw [← hMdefImpl]
    have hlm : (β j / (dominantModulus β : ℂ)) ^ m - z =
        σ (t ^ m * a1 + (y1Impl + y1Impl) * p ^ m) / σ (p ^ m * a1) := by
      rw [ratFunc_83, hStarRingEndEqCoeffMap_2, hasCompactSupportInProof_5, ← hi₀, ← hp, ← ht]
      simp only [map_add, map_mul, map_pow, div_pow]
      field_simp
      ring
    have hnum : t ^ m * a1 + (y1Impl + y1Impl) * p ^ m ≠ 0 := fun h => hNeInProof (by
      rw [← sub_eq_zero, hlm, h, map_zero, zero_div])
    have monicInProof_38 : 1 ≤ M ^ m := one_le_pow₀ hM
    have h3 : (3 : ℝ) ≤ 3 ^ (m + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero m)
    have hNormLeT : M ^ m * M + (M + M) * M ^ m ≤ (3 * M) ^ (m + 1) := by
      rw [mul_pow, pow_succ M m]
      nlinarith [mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos hM0Impl m) hM0Impl).le]
    have logInProof_158 : M ^ m * M ≤ (3 * M) ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_left₀ hM0Impl.le (by linarith) _
    have hb := powLeNorm_11 σ hdegImpl (by nlinarith) hNormLeT logInProof_158
      (mapAddNormAddLe
        (mapMulNormMul (mapPowNormPow htbImpl m) hComputable_28)
        (mapMulNormMul (mapAddNormAddLe hComputable_26 hComputable_26)
          (mapPowNormPow hpb m)))
      hnum (mapMulNormMul (mapPowNormPow hpb m) hComputable_28)
      (mul_ne_zero (pow_ne_zero m hp0) hSqrtEqBy_14)
    have e : ((3 * M) ^ (m + 1)) ^ (k.factorial + 1) =
        ((3 * M) ^ (k.factorial + 1)) ^ (m + 1) := by
      rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
    rw [← hlm, e] at hb
    exact (powBoundInProof_1342 (pow_pos (by linarith) _) (m + 1)).trans hb
  ·
    rcases hLtInProof_10 with hneg | hzeroImpl
    · left
      push_cast
      rw [← hMdefImpl]
      have hCoeffIdentity_11 : ((((Q i₀).coeff 0).re : ℝ) : ℂ) = (Q i₀).coeff 0 :=
        Complex.ext (by simp) (by simp [himImpl 0])
      have hStarRingEndEqCoeff : starRingEnd ℂ z = -2 * (Q j).coeff 1 / A := by
        rw [ratFunc_83]
        simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_conj, Complex.conj_ofReal]
      have hg0 : ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ) =
          σ (a0 * a1 - ((x0 * y1Impl + x0 * y1Impl) + (y0Impl * x1 + y0Impl * x1))) / σ (D * a1) := by
        calc ((((Q i₀).coeff 0).re + 2 * c.re : ℝ) : ℂ)
            = (Q i₀).coeff 0 + (c + starRingEnd ℂ c) := by
              rw [Complex.add_conj]
              push_cast
              rw [hCoeffIdentity_11]
          _ = (Q i₀).coeff 0 + ((Q j).coeff 0 * z +
                starRingEnd ℂ ((Q j).coeff 0) * starRingEnd ℂ z) := by
              rw [hCEqAdd, map_mul]
          _ = σ (a0 * a1 - ((x0 * y1Impl + x0 * y1Impl) + (y0Impl * x1 + y0Impl * x1))) / σ (D * a1) := by
              rw [hStarRingEndEqCoeff, ratFunc_83, hStarRingEndEqCoeffMap_2, hStarRingEndEqCoeffMap, ha0, hx0, hx1, hasCompactSupportInProof_5]
              simp only [map_sub, map_add, map_mul]
              field_simp
              ring
      have hn0Impl : a0 * a1 - ((x0 * y1Impl + x0 * y1Impl) + (y0Impl * x1 + y0Impl * x1)) ≠ 0 := fun h => by
        rw [h, σ.map_zero, zero_div] at hg0
        exact hneg.ne (Complex.ofReal_eq_zero.mp hg0)
      have hNormLeT : M * M + ((M * M + M * M) + (M * M + M * M)) ≤ (5 * M) ^ 2 := by nlinarith
      have logInProof_158 : M * M ≤ (5 * M) ^ 2 := by nlinarith
      have hb := powLeNorm_11 σ hdegImpl (by nlinarith) hNormLeT logInProof_158
        (mapSubNormSubLe (mapMulNormMul hComputable_29 hComputable_28)
          (mapAddNormAddLe
            (mapAddNormAddLe (mapMulNormMul hComputable_25 hComputable_26)
              (mapMulNormMul hComputable_25 hComputable_26))
            (mapAddNormAddLe (mapMulNormMul hTrdeg hPowEqBy_197)
              (mapMulNormMul hTrdeg hPowEqBy_197))))
        hn0Impl (mapMulNormMul hDb hComputable_28) (mul_ne_zero hD0 hSqrtEqBy_14)
      rw [← hg0, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg, ← pow_mul] at hb
      calc 1 / ((5 * M) ^ (2 * (k.factorial + 1)) + 1)
          ≤ ((5 * M) ^ (2 * (k.factorial + 1)))⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (pow_pos (by linarith) _) (by linarith)
        _ ≤ -(((Q i₀).coeff 0).re + 2 * c.re) := hb
    · exact Or.inr hzeroImpl

theorem computableCondition_58 : ComputableCondition_109 := by
  have add : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p + g p :=
    fun hf hg => Primrec.nat_add.to_comp.comp hf hg
  have mul : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p * g p :=
    fun hf hg => Primrec.nat_mul.to_comp.comp hf hg
  have pow : ∀ {f g : ℕ × ℕ → ℕ}, Computable f → Computable g → Computable fun p => f p ^ g p :=
    fun hf hg => primrecGtPow.to_comp.comp hf hg
  have hM : Computable fun p : ℕ × ℕ => factorialSkolemPeriod p.1 p.2 + 1 :=
    add computableInProof_29 (.const 1)
  have hF : Computable fun p : ℕ × ℕ => p.1.factorial + 1 :=
    add (primrecFactorial_4.to_comp.comp Computable.fst) (.const 1)
  have ha : Computable fun p : ℕ × ℕ =>
      (factorialSkolemPeriod p.1 p.2 + 1) ^ (p.1.factorial + 1) := pow hM hF
  have hb : Computable fun p : ℕ × ℕ =>
      2 * (factorialSkolemPeriod p.1 p.2 + 1) ^ (p.1.factorial + 1) := mul (.const 2) ha
  have hg : Computable fun p : ℕ × ℕ =>
      (5 * (factorialSkolemPeriod p.1 p.2 + 1)) ^ (2 * (p.1.factorial + 1)) :=
    pow (mul (.const 5) hM) (mul (.const 2) hF)
  have hκ : Computable fun p : ℕ × ℕ =>
      (3 * (factorialSkolemPeriod p.1 p.2 + 1)) ^ (p.1.factorial + 1) :=
    pow (mul (.const 3) hM) hF
  exact ⟨fun k H => (factorialSkolemPeriod k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (factorialSkolemPeriod k H + 1) ^ (k.factorial + 1),
    fun k H => 2 * (factorialSkolemPeriod k H + 1) ^ (k.factorial + 1),
    fun k H => (5 * (factorialSkolemPeriod k H + 1)) ^ (2 * (k.factorial + 1)),
    fun k H => (3 * (factorialSkolemPeriod k H + 1)) ^ (k.factorial + 1), ha, hb, hb, hg, hκ,
    factorialGt_16⟩

end Arithmetic.Roth.Positivity
