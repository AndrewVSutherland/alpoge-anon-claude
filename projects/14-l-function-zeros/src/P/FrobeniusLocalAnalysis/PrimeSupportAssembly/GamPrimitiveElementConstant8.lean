module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.PowDvdIdeal
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.TopBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValuationSubringPrimes
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleEqvEqZero
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound9
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraLeCard

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem SubalgebraGamPrimitiveElementData.gamPrimitiveElementConstant_3 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      (R.submoduleZMod_17 X).firstMoment = 0 ∧ (R.subalgebraInProof_13 X Xb).firstMoment = 0 ∧ (R.NumberFieldLamCondition X Xb).firstMoment = 0 ∧
      (∀ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) →
        ∀ p : R.supp, (R.submoduleEqv p.1 p.2 (v p) X Xb).firstMoment = 0) ∧
      radius (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ^ 2 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 ∧ radius (R.NumberFieldLamCondition X Xb) ^ 2 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := NEqNumLeTheory.powDvdIdeal (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := NEqNumLeTheory.topBound_3 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ gamPrimitiveElementConstant_8 (le_of_max_le_left hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hx₂⟩ := hc₂ gamPrimitiveElementConstant_8 (le_of_max_le_right hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, hSubalgebraEqLeTrans_4⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * gam_2 *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun subalgebraInProof R hx X Xb hJU => ?_⟩
  have hxNImpl := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ subalgebraInProof.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ subalgebraInProof.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have hSubalgebraEqLeTrans_17 : x₃ ≤ subalgebraInProof.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ subalgebraInProof R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ subalgebraInProof R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have differentiableOnEqExp : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have hLogIdentity_8 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hmqImpl : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 3 := by
    have : Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 := pow_le_pow_left₀ differentiableOnEqExp hLogIdentity_8 2
    nlinarith
  have h1 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    show 1 ≤ ⌈subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2⌉₊
    have hl : 0 < Real.log subalgebraInProof.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : subalgebraInProof.mvPolynomialInProof_5 ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have hq0Impl : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
    have hxp : subalgebraInProof.x ^ (3 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.hANonneg])
    have h3 : subalgebraInProof.x ^ (3 : ℝ) = subalgebraInProof.x ^ 3 := by exact_mod_cast Real.rpow_natCast subalgebraInProof.x 3
    have hpos : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 3 := hmqImpl
      _ = subalgebraInProof.x ^ (3 : ℝ) := h3.symm
      _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos hq0Impl
      _ ≤ R.Z := R.hCardLeZ
  have hlo : (1 : ℝ) ≤ subalgebraInProof.sc.lo := by
    have hZ1 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hZBound
    have hh : (1 : ℝ) ≤ subalgebraInProof.h := le_trans (one_le_pow₀ hZ1) R.hGamLeSubalgebra
    have coefficientNormInProof : (1 : ℝ) ≤ subalgebraInProof.sc.T := le_trans (by norm_num) subalgebraInProof.sc.tEqLeSelfPowLe
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh coefficientNormInProof)) subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2
  have realInProof_54 : (R.q' : ℝ) ≤ subalgebraInProof.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := by simp [SubalgebraGamPrimitiveElementData.q']
    have hCastPosIdentity_2 : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have realInProof_36 : (1 : ℝ) ≤ subalgebraInProof.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * subalgebraInProof.sc.lo ^ 3 := le_mul_of_one_le_right hCastPosIdentity_2 realInProof_36
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := by rw [hc]
      _ ≤ subalgebraInProof.q := R.hSubalgebraBound_3
  have hZ1 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hZBound
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.hScEqGam]
    rcases Nat.eq_zero_or_pos gam_2 with h0 | h0
    · subst h0
      have := R.sc'.tEqLeSelfPowLe
      rw [R.hScEqGam, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ hZ1 h0.ne'
  have cardinalInProof_2 : (Fintype.card subalgebraInProof.w.D : ℝ) * (2 * subalgebraInProof.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card subalgebraInProof.w.D = Fintype.card (L ≃ₐ[ℚ] L) := IsGaloisBigOperatorsTheory.cardIdentity_27 subalgebraInProof.w.toSubmoduleMaskElimMaskData
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have hd2Impl : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have hq2Impl : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) hq2Impl _
    have hx2 : 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      have hxp : subalgebraInProof.x ^ (3 : ℝ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.hANonneg])
      have h3 : subalgebraInProof.x ^ (3 : ℝ) = subalgebraInProof.x ^ 3 := by exact_mod_cast Real.rpow_natCast subalgebraInProof.x 3
      have h23 : 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 3 := by nlinarith
      calc 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 3 := h23
        _ = subalgebraInProof.x ^ (3 : ℝ) := h3.symm
        _ ≤ subalgebraInProof.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * subalgebraInProof.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * subalgebraInProof.x ^ (4 * (a + 30)) :=
          mul_le_mul hd2Impl hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.hCardLeZ
  have hlq : Real.log subalgebraInProof.q ≤ 2 * subalgebraInProof.x ^ 2 := subalgebraInProof.logBound_14
  have hA2 : (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log subalgebraInProof.q ≤ R.sc'.T := by
    have : (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log subalgebraInProof.q ≤ (Fintype.card subalgebraInProof.w.D : ℝ) * (2 * subalgebraInProof.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have hl2Impl : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).hPowBound_9
        simpa [LocalResolutionData.Υ, SubalgebraGamPrimitiveElementData.L', SubalgebraGamPrimitiveElementData.detLog, QuantitativeMatrixToExtScData.localResolutionData_8] using this
      have hScIdentity_5 : (1 : ℝ) ≤ R.sc'.lo := by rw [R.hScEqSubalgebra]; exact hlo
      have hLeSelfPowIdentity : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ subalgebraInProof.mvPolynomialInProof_5) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left hLeSelfPowIdentity hY) hSd
      · have : R.sc'.Y ^ subalgebraInProof.mvPolynomialInProof_5 * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log subalgebraInProof.q := Real.log_le_log hpos realInProof_54
      have : (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card subalgebraInProof.w.D : ℝ) * Real.log subalgebraInProof.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : IntegralIdentityLogCondition subalgebraInProof.w R.sc' subalgebraInProof.mvPolynomialInProof_5 subalgebraInProof.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.hScEqSubalgebra]
    set m := subalgebraInProof.mvPolynomialInProof_5
    set Y := subalgebraInProof.sc.Y
    set lo := subalgebraInProof.sc.lo
    have hq0Impl : (0 : ℝ) ≤ subalgebraInProof.q := Nat.cast_nonneg _
    have hLogEqBy_11 : lo ^ 3 ≤ subalgebraInProof.q := by
      have h1Impl : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.primeInProof_3.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le))
      have hAlgebraMapNeZero : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * lo ^ 3 := le_mul_of_one_le_left hAlgebraMapNeZero h1Impl
        _ ≤ subalgebraInProof.q := R.hSubalgebraBound_3
    have hkeyImpl : 3 * B * Real.log subalgebraInProof.x ^ 3 ≤ subalgebraInProof.x := by
      have h := hx₃ subalgebraInProof.x hSubalgebraEqLeTrans_17
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log subalgebraInProof.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ subalgebraInProof.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have realInProof_36 : 0 ≤ Real.log subalgebraInProof.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log subalgebraInProof.x ^ 3 ≤ 3 * |B| * Real.log subalgebraInProof.x ^ 3 := mul_le_mul_of_nonneg_right hB realInProof_36
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * subalgebraInProof.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * subalgebraInProof.x := by ring
        _ ≤ 1 * subalgebraInProof.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = subalgebraInProof.x := one_mul _
    have hl1Impl : 1 ≤ Real.log subalgebraInProof.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 by positivity)
      have : 1 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by nlinarith
      show ((⌈subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have logInProof_150 : subalgebraInProof.x ^ 2 ≤ Real.log subalgebraInProof.q := subalgebraInProof.hPowLeLog
    have hexpImpl : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log subalgebraInProof.q := by
      rw [Real.log_abs]
      have hY := subalgebraInProof.isDedekindDomainNeIsIntegral.hLogBound_5
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB differentiableOnEqExp)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log subalgebraInProof.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2) * (B * Real.log subalgebraInProof.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * subalgebraInProof.x * (3 * B * Real.log subalgebraInProof.x ^ 3) := by ring
          _ ≤ 2 * subalgebraInProof.x * subalgebraInProof.x := mul_le_mul_of_nonneg_left hkeyImpl (by positivity)
          _ ≤ 2 * Real.log subalgebraInProof.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg hq0Impl
    · have hY0Impl : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have hLamIdentity : |Y| ^ (3 * m) ≤ (subalgebraInProof.q : ℝ) ^ 2 := by
        have hCastPosIdentity : (0 : ℝ) < subalgebraInProof.q := by
          have : (1 : ℝ) ≤ subalgebraInProof.q := by
            have := Real.add_one_le_exp (Real.log subalgebraInProof.q)
            have hq1Impl : (0 : ℝ) < Real.log subalgebraInProof.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at hq1Impl)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 hY0Impl) _), ← Real.exp_log (pow_pos hCastPosIdentity 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have toIntegerInProof : (Y ^ m * lo) ^ 3 ≤ (subalgebraInProof.q : ℝ) ^ 3 := by
        have h1Impl : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have hLoNonneg_2 : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right h1Impl (by positivity)
          _ ≤ (subalgebraInProof.q : ℝ) ^ 2 * subalgebraInProof.q := mul_le_mul hLamIdentity hLogEqBy_11 (by positivity) (by positivity)
          _ = (subalgebraInProof.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) hq0Impl toIntegerInProof
  have hMap_2 : radius (R.NumberFieldLamCondition X Xb) ^ 2 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ subalgebraInProof.q := by
      have h1Impl : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)) (one_le_pow₀ hlo)
      have hAevalGtElim : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3) := le_mul_of_one_le_right hAevalGtElim h1Impl
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n * subalgebraInProof.sc.lo ^ 3 := by ring
        _ ≤ subalgebraInProof.q := R.hSubalgebraBound_3
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have hk0Impl : 0 ≤ k := by have := R.hANonneg; positivity
    have hpc := R.submoduleInProof_27 hk0Impl hx1 R.hSubalgebraBound
    have hN : (subalgebraInProof.N : ℝ) ≤ subalgebraInProof.I * subalgebraInProof.x := SubalgebraGamPrimitiveElementData.subalgebraBound_11
    have hP : (Fintype.card R.cardCharZero : ℝ) = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 := by
      rw [show Fintype.card R.cardCharZero = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 by simp [SubalgebraGamPrimitiveElementData.cardCharZero]]; push_cast; ring
    have hd : (Fintype.card subalgebraInProof.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast IsGaloisBigOperatorsTheory.cardIdentity_27 subalgebraInProof.w.toSubmoduleMaskElimMaskData
    have hI : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (subalgebraInProof.I : ℝ) + Fintype.card R.cardCharZero ≤ subalgebraInProof.I * ((6 + 2 * k) * subalgebraInProof.x) := by
      rw [hP]
      have : (subalgebraInProof.I : ℝ) * R.evalIdentity_12 ≤ subalgebraInProof.I * (2 * k * subalgebraInProof.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ subalgebraInProof.I by linarith)]
    have hLqNonneg : 0 ≤ Real.log subalgebraInProof.q := le_trans (by positivity) subalgebraInProof.hPowLeLog
    calc radius (R.NumberFieldLamCondition X Xb) ^ 2 ≤ ((subalgebraInProof.I : ℝ) + Fintype.card R.cardCharZero) * Fintype.card subalgebraInProof.w.D * Real.log subalgebraInProof.q :=
          R.powLeSubalgebra hJU hQq
      _ ≤ (subalgebraInProof.I * ((6 + 2 * k) * subalgebraInProof.x)) * d * (2 * subalgebraInProof.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum hd0Impl) hlq hLqNonneg (by positivity)
      _ = subalgebraInProof.I * subalgebraInProof.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ subalgebraInProof.I * subalgebraInProof.x ^ 3 * subalgebraInProof.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = subalgebraInProof.I * subalgebraInProof.x ^ 4 := by ring
  refine ⟨R.submoduleZModEqZero hJU hT hA, R.subalgebraEqZero_5 hJU, R.valueEqZero_713 hJU,
    fun v hvImpl p => R.submoduleEqvEqZero hJU h1 h2 (hA' p) p (v p) (hvImpl p), ?_, ?_⟩
  · have hPowLeX_3 : x₄ ≤ subalgebraInProof.x := le_trans (le_max_left _ _) hxNImpl
    have hSubalgebraEqLeTrans_3 : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ subalgebraInProof.x :=
      le_trans (le_max_right _ _) hxNImpl
    have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
    have hI : (0 : ℝ) ≤ subalgebraInProof.I := Nat.cast_nonneg _
    have hZ0 : (0 : ℝ) < R.Z := by linarith [R.hZBound]
    have hCardEqBy_3 : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log subalgebraInProof.x := by
      have := Real.log_le_log hZ0 R.sBound_2
      rwa [Real.log_rpow hx0] at this
    have hY := R.submoduleZModLeCard hJU hT hA
    have analyticAtInProof_74 := R.subalgebraLeCard_2 hJU
    have hDBound : (Fintype.card subalgebraInProof.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast IsGaloisBigOperatorsTheory.cardIdentity_27 subalgebraInProof.w.toSubmoduleMaskElimMaskData
    rw [hDBound] at analyticAtInProof_74
    have ha0 := R.hANonneg
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have hk0Impl : 0 ≤ k := by positivity
    have hpc := R.submoduleInProof_27 hk0Impl hx1 R.hSubalgebraBound
    have hN : (subalgebraInProof.N : ℝ) ≤ subalgebraInProof.I * subalgebraInProof.x := SubalgebraGamPrimitiveElementData.subalgebraBound_11
    have hP : (Fintype.card R.cardCharZero : ℝ) = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 := by
      rw [show Fintype.card R.cardCharZero = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 by simp [SubalgebraGamPrimitiveElementData.cardCharZero]]; push_cast; ring
    have hPle : (Fintype.card R.cardCharZero : ℝ) ≤ subalgebraInProof.I * ((6 + 2 * k) * subalgebraInProof.x) := by
      rw [hP]
      have : (subalgebraInProof.I : ℝ) * R.evalIdentity_12 ≤ subalgebraInProof.I * (2 * k * subalgebraInProof.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with vecMulVecInProof_2
    have hd1Impl : (1 : ℝ) ≤ d := by rw [vecMulVecInProof_2]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have hd0Impl : (0 : ℝ) ≤ d := by linarith
    have hM0Impl : 0 ≤ M := by rw [hM]; positivity
    set IooHasDerivAtCondition := 6 + 2 * k with hScInProof_4
    have hScInProof_8 : 0 ≤ IooHasDerivAtCondition := by linarith
    rw [abs_of_nonneg hScInProof_8] at hSubalgebraEqLeTrans_3
    have hl1Impl : 1 ≤ Real.log subalgebraInProof.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hmqImpl : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ 2 * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 by positivity)
      have : 1 ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hl1Impl)
      show ((⌈subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have hLogBound_37 : Real.log R.sc'.T ≤ gam_2 * M * Real.log subalgebraInProof.x := by
      rw [R.hScEqGam, Real.log_pow]
      calc (gam_2 : ℝ) * Real.log R.Z ≤ gam_2 * (M * Real.log subalgebraInProof.x) := mul_le_mul_of_nonneg_left hCardEqBy_3 (Nat.cast_nonneg _)
        _ = _ := by ring
    have hCPos : 0 < 32 * d * gam_2 * M * IooHasDerivAtCondition + 1 := by
      have : 0 ≤ 32 * d * gam_2 * M * IooHasDerivAtCondition :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hM0Impl) hScInProof_8
      linarith
    have hC3 : (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * Real.log subalgebraInProof.x ^ 3 ≤ subalgebraInProof.x := by
      have h := hSubalgebraEqLeTrans_4 subalgebraInProof.x hPowLeX_3
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log subalgebraInProof.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg hM0Impl,
        abs_of_nonneg hScInProof_8] at h
      have h' : Real.log subalgebraInProof.x ^ 3 ≤ 1 / (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * subalgebraInProof.x := h
      calc (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * Real.log subalgebraInProof.x ^ 3
          ≤ (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * (1 / (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * subalgebraInProof.x) :=
            mul_le_mul_of_nonneg_left h' hCPos.le
        _ = subalgebraInProof.x := by rw [← mul_assoc, mul_one_div_cancel hCPos.ne', one_mul]
    have hValueNonneg_49 : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.scBound_2
    have hu : 16 * IooHasDerivAtCondition * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T) ≤ subalgebraInProof.x ^ 2 := by
      have e1 : d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T ≤ d * (2 * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2) * (gam_2 * M * Real.log subalgebraInProof.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmqImpl (by linarith)) hLogBound_37 hValueNonneg_49
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have hA0Impl : 0 ≤ 2 * d * gam_2 * M * subalgebraInProof.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) hM0Impl) hx0.le
      have e3Impl : (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T) ≤ 2 * d * gam_2 * M * subalgebraInProof.x ^ 2 := by
        calc (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T)
            ≤ (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * (2 * d * gam_2 * M * subalgebraInProof.x * Real.log subalgebraInProof.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) hCPos.le
          _ = 2 * d * gam_2 * M * subalgebraInProof.x * ((32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * Real.log subalgebraInProof.x ^ 3) := by ring
          _ ≤ 2 * d * gam_2 * M * subalgebraInProof.x * subalgebraInProof.x := mul_le_mul_of_nonneg_left hC3 hA0Impl
          _ = _ := by ring
      have e4 : (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * (16 * IooHasDerivAtCondition * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T)) ≤
          (32 * d * gam_2 * M * IooHasDerivAtCondition + 1) * subalgebraInProof.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left e3Impl (show 0 ≤ 16 * IooHasDerivAtCondition by linarith)
        linarith [sq_nonneg subalgebraInProof.x]
      exact le_of_mul_le_mul_left e4 hCPos
    have expInProof_148 : 16 * IooHasDerivAtCondition ≤ subalgebraInProof.x := by linarith [mul_nonneg (sub_nonneg.2 hd1Impl) hScInProof_8]
    have hSubalgebraEqPowLePowRight_2 : subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hPowEqPowLePowRight_22 : subalgebraInProof.x ^ 3 ≤ subalgebraInProof.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hSubalgebraEqMulLeMulOfNonnegRight_2 : IooHasDerivAtCondition * subalgebraInProof.x ≤ subalgebraInProof.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right expInProof_148 hx0.le]
    have hCardEqBy_4 : radius (R.submoduleZMod_17 X) ^ 2 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 / 8 := by
      calc radius (R.submoduleZMod_17 X) ^ 2 ≤ Fintype.card R.cardCharZero * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T + 1) := hY
        _ ≤ (subalgebraInProof.I * (IooHasDerivAtCondition * subalgebraInProof.x)) * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right hPle
              (add_nonneg (mul_nonneg (mul_nonneg hd0Impl (Nat.cast_nonneg _)) hValueNonneg_49) zero_le_one)
        _ = subalgebraInProof.I * subalgebraInProof.x * (IooHasDerivAtCondition * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.sc'.T)) + subalgebraInProof.I * (IooHasDerivAtCondition * subalgebraInProof.x) := by ring
        _ ≤ subalgebraInProof.I * subalgebraInProof.x * (subalgebraInProof.x ^ 2 / 16) + subalgebraInProof.I * (subalgebraInProof.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left hSubalgebraEqMulLeMulOfNonnegRight_2 hI
        _ ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left hPowEqPowLePowRight_22 hI]
    have hLqNonneg : 0 ≤ Real.log subalgebraInProof.q := le_trans (by positivity) subalgebraInProof.hPowLeLog
    have hSubalgebraEqBy_12 : radius (R.subalgebraInProof_13 X Xb) ^ 2 ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 / 8 := by
      calc radius (R.subalgebraInProof_13 X Xb) ^ 2 ≤ Fintype.card R.cardCharZero * d * Real.log subalgebraInProof.q := analyticAtInProof_74
        _ ≤ (subalgebraInProof.I * (IooHasDerivAtCondition * subalgebraInProof.x)) * d * (2 * subalgebraInProof.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hPle (by linarith)) hlq hLqNonneg
            (mul_nonneg (mul_nonneg hI (mul_nonneg hScInProof_8 hx0.le)) (by linarith))
        _ = subalgebraInProof.I * subalgebraInProof.x ^ 3 * (2 * d * IooHasDerivAtCondition) := by ring
        _ ≤ subalgebraInProof.I * subalgebraInProof.x ^ 3 * (subalgebraInProof.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = subalgebraInProof.I * subalgebraInProof.x ^ 4 / 8 := by ring
    calc radius (R.submoduleZMod_17 X ⊞₂ R.subalgebraInProof_13 X Xb) ^ 2 ≤ (radius (R.submoduleZMod_17 X) + radius (R.subalgebraInProof_13 X Xb)) ^ 2 :=
          pow_le_pow_left₀ (valueNonneg _) (ArtinLSeries.SumMapLeLogIffExpLeTheory.spanLeCard _ _) 2
      _ ≤ 2 * (radius (R.submoduleZMod_17 X) ^ 2 + radius (R.subalgebraInProof_13 X Xb) ^ 2) := by
          linarith [sq_nonneg (radius (R.submoduleZMod_17 X) - radius (R.subalgebraInProof_13 X Xb))]
      _ ≤ subalgebraInProof.I * subalgebraInProof.x ^ 4 := by linarith [hCardEqBy_4, hSubalgebraEqBy_12, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact hMap_2

end ArtinLSeries
