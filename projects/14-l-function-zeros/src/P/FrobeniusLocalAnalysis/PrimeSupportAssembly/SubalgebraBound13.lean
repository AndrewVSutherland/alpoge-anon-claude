module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

set_option maxHeartbeats 800000 in
theorem subalgebraBound_14 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    0 < inrGt R ∧ inrGt R ≤ 1 / 4 ∧ inrGt R ≤ weierstrassCurve_3 R ∧ (subalgebraInProof.x * (1 + Real.exp (R.Z ^ primitiveElementConstantImpl)))⁻¹ ≤ weierstrassCurve_3 R ∧ weierstrassCurve_3 R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ subalgebraInProof.w.algebraMapInProof * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * subalgebraInProof.w.algebraMapInProof * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / inrGt R) ≤ 3 / 4 * (subalgebraInProof.I * subalgebraInProof.h) ∧
    4 * (subalgebraInProof.w.algebraMapInProof + 1) * (2 * subalgebraInProof.x ^ (-12 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) + subalgebraInProof.x ^ (-12 : ℝ) + 5 * inrGt R) ≤
      subalgebraInProof.x ^ (-11 : ℝ) * Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) * Real.log subalgebraInProof.x ∧
    1 ≤ (subalgebraInProof.x ^ 10).toNNReal ∧ ((subalgebraInProof.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun gamPrimitiveElementConstant_8 _ gam_2 primitiveElementConstantImpl c B => ⟨64, fun subalgebraInProof R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hZBound_4 := R.hZBound
  have hZ1 : (1 : ℝ) ≤ R.Z := by linarith
  have hZ0 : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ subalgebraInProof.I := by exact_mod_cast R.I_pos
  have hValuePos_26 : 0 ≤ ArtinLSeries.aevalIdentity_4 R.valuationSubringSubalgebra R.supp := by
    unfold ArtinLSeries.aevalIdentity_4
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.valuationSubringSubalgebra p).expNonneg
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hFinrankEqLeAbsSelf := R.logHeightLeBound
  set θ := ArtinLSeries.aevalIdentity_4 R.valuationSubringSubalgebra R.supp with hθ
  set E := Real.exp (R.Z ^ primitiveElementConstantImpl) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.primeInProof_2.one_lt.le)
    have hX : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.hCardLeZ
  have hSubalgebraEqBy_47 : subalgebraInProof.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hxZImpl : subalgebraInProof.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans hSubalgebraEqBy_47
  have hLogIdentity_8 : 1 ≤ Real.log subalgebraInProof.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ subalgebraInProof.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have hSubalgebraEqBy_24 : ∀ M : ℝ, 1 ≤ M → subalgebraInProof.w.algebraMapInProof ^ 10 ≤ M → subalgebraInProof.w.algebraMapInProof ≤ M := by
    intro M hM h10Impl
    rcases le_or_gt subalgebraInProof.w.algebraMapInProof 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h10Impl
  have hAlgebraMapLeZ : subalgebraInProof.w.algebraMapInProof ≤ R.Z := hSubalgebraEqBy_24 _ hZ1 R.algebraMapLeS
  have hAlgebraMapLeLog : subalgebraInProof.w.algebraMapInProof ≤ Real.log subalgebraInProof.x := hSubalgebraEqBy_24 _ hLogIdentity_8 subalgebraInProof.isDedekindDomainNeIsIntegral.algebraMapLeS
  have hD : 0 < subalgebraInProof.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ subalgebraInProof.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have distInProof_16 : weierstrassCurve_3 R = (subalgebraInProof.x * (1 + θ))⁻¹ := rfl
  have hdR : inrGt R = min (weierstrassCurve_3 R) (subalgebraInProof.x ^ (-14 : ℝ)) := rfl
  have hWeierstrassCurveEqInvPos : 0 < weierstrassCurve_3 R := by rw [distInProof_16]; exact inv_pos.mpr hD
  have hWeierstrassCurveEqInvLeOneOfOneLe : weierstrassCurve_3 R ≤ 1 := by rw [distInProof_16]; exact inv_le_one_of_one_le₀ hD1
  have hSubalgebraEqRpowPosOfPos : 0 < subalgebraInProof.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hValuationIdentity_27 : 0 < subalgebraInProof.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hSubalgebraIdentity_49 : subalgebraInProof.x ^ (-14 : ℝ) ≤ subalgebraInProof.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hSubalgebraEqBy_17 : subalgebraInProof.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have depCondition_6 : subalgebraInProof.x ^ (-14 : ℝ) = (subalgebraInProof.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have h11Impl : subalgebraInProof.x ^ (-11 : ℝ) = subalgebraInProof.x * subalgebraInProof.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have hInrGtEqLtMin : 0 < inrGt R := by rw [hdR]; exact lt_min hWeierstrassCurveEqInvPos hSubalgebraEqRpowPosOfPos
  have hInrGtEqMinLeRight : inrGt R ≤ subalgebraInProof.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have hWeierstrassCurveEqBy : weierstrassCurve_3 R * subalgebraInProof.x ^ (-14 : ℝ) ≤ inrGt R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right hWeierstrassCurveEqInvPos.le (hSubalgebraEqBy_17.trans (by norm_num)))
      (mul_le_of_le_one_left hSubalgebraEqRpowPosOfPos.le hWeierstrassCurveEqInvLeOneOfOneLe)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have frameInProof_2 : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨hInrGtEqLtMin, hInrGtEqMinLeRight.trans hSubalgebraEqBy_17, by rw [hdR]; exact min_le_left _ _, ?_, hWeierstrassCurveEqInvLeOneOfOneLe, hZ1,
    one_le_pow₀ hZ1, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [distInProof_16]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have hPowEqLeSelfPow_66 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ hZ1 (by norm_num)
    calc subalgebraInProof.w.algebraMapInProof * S ≤ R.Z * S := mul_le_mul_of_nonneg_right hAlgebraMapLeZ hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left frameInProof_2 hZ0.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / inrGt R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ hInrGtEqLtMin]
      linarith [hInrGtEqMinLeRight.trans hSubalgebraEqBy_17]
    have hLogEqLogNonneg_88 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have toExtInProof_19 : y ≤ 2 * S * (subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ))) := by
      have hM0Impl : 0 ≤ 2 * S * (subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ))) * (weierstrassCurve_3 R * subalgebraInProof.x ^ (-14 : ℝ)) := by
        rw [distInProof_16, depCondition_6]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ hInrGtEqLtMin]
      exact key.trans (mul_le_mul_of_nonneg_left hWeierstrassCurveEqBy hM0Impl)
    have hM : 2 * S * (subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : subalgebraInProof.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le hxZImpl 14
      have h2 : subalgebraInProof.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul hxZImpl (by linarith) (by linarith) hZ0.le
      have h3 : subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (subalgebraInProof.x ^ 14 * (subalgebraInProof.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have hLogEqBy_9 : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ primitiveElementConstantImpl := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (toExtInProof_19.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ primitiveElementConstantImpl := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ primitiveElementConstantImpl := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (primitiveElementConstantImpl + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (primitiveElementConstantImpl + 17) := pow_le_pow_right₀ hZ1 (by omega)
      have h2 : R.Z ^ primitiveElementConstantImpl ≤ R.Z ^ (primitiveElementConstantImpl + 17) := pow_le_pow_right₀ hZ1 (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (primitiveElementConstantImpl + 20) := by positivity
    have hPowEqLeSelfPow_34 : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [hZBound_4]
    have hh : R.Z ^ (10 * (gam_2 + primitiveElementConstantImpl) + 100) ≤ subalgebraInProof.h := R.hGamLeSubalgebra
    have hpowImpl : R.Z ^ (primitiveElementConstantImpl + 22) ≤ R.Z ^ (10 * (gam_2 + primitiveElementConstantImpl) + 100) := pow_le_pow_right₀ hZ1 (by omega)
    have listHeightLog : 0 ≤ subalgebraInProof.h := le_trans (by positivity) hh
    have toBlocksInProof_2 : 0 ≤ S * Real.log y := mul_nonneg hS0 hLogEqLogNonneg_88
    calc 2 * subalgebraInProof.w.algebraMapInProof * S * Real.log y = 2 * subalgebraInProof.w.algebraMapInProof * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [hAlgebraMapLeZ, toBlocksInProof_2]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (primitiveElementConstantImpl + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul frameInProof_2 hW hLogEqLogNonneg_88 (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (primitiveElementConstantImpl + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (primitiveElementConstantImpl + 20) * R.Z ^ 2) := by nlinarith only [hP0, hPowEqLeSelfPow_34]
      _ = 3 / 4 * R.Z ^ (primitiveElementConstantImpl + 22) := by ring
      _ ≤ 3 / 4 * subalgebraInProof.h := by linarith
      _ ≤ 3 / 4 * (subalgebraInProof.I * subalgebraInProof.h) := by nlinarith only [hI1, listHeightLog]
  ·
    set s := Real.sqrt (subalgebraInProof.x * subalgebraInProof.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have hLogEqLogNonneg_20 : 0 ≤ Real.log subalgebraInProof.x := by linarith
    have hSubalgebraEqBy_9 : 0 ≤ 2 * subalgebraInProof.x ^ (-12 : ℝ) * s + subalgebraInProof.x ^ (-12 : ℝ) + 5 * inrGt R := by
      nlinarith only [hInrGtEqLtMin, hValuationIdentity_27, hs1]
    have hbasisInr : 2 * subalgebraInProof.x ^ (-12 : ℝ) * s + subalgebraInProof.x ^ (-12 : ℝ) + 5 * inrGt R ≤ 8 * (subalgebraInProof.x ^ (-12 : ℝ) * s) := by
      have h1 : inrGt R ≤ subalgebraInProof.x ^ (-12 : ℝ) := hInrGtEqMinLeRight.trans hSubalgebraIdentity_49
      have h2 : subalgebraInProof.x ^ (-12 : ℝ) ≤ subalgebraInProof.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right hValuationIdentity_27.le hs1
      linarith
    have hc : subalgebraInProof.w.algebraMapInProof + 1 ≤ 2 * Real.log subalgebraInProof.x := by linarith
    have hT0Impl : 0 ≤ subalgebraInProof.x ^ (-12 : ℝ) * s * Real.log subalgebraInProof.x := by
      exact mul_nonneg (mul_nonneg hValuationIdentity_27.le (by linarith)) hLogEqLogNonneg_20
    calc 4 * (subalgebraInProof.w.algebraMapInProof + 1) * (2 * subalgebraInProof.x ^ (-12 : ℝ) * s + subalgebraInProof.x ^ (-12 : ℝ) + 5 * inrGt R)
        ≤ 4 * (2 * Real.log subalgebraInProof.x) * (2 * subalgebraInProof.x ^ (-12 : ℝ) * s + subalgebraInProof.x ^ (-12 : ℝ) + 5 * inrGt R) := by
          nlinarith only [hc, hSubalgebraEqBy_9]
      _ ≤ 4 * (2 * Real.log subalgebraInProof.x) * (8 * (subalgebraInProof.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left hbasisInr (by linarith)
      _ = 64 * (subalgebraInProof.x ^ (-12 : ℝ) * s * Real.log subalgebraInProof.x) := by ring
      _ ≤ subalgebraInProof.x * (subalgebraInProof.x ^ (-12 : ℝ) * s * Real.log subalgebraInProof.x) := mul_le_mul_of_nonneg_right hx hT0Impl
      _ = subalgebraInProof.x ^ (-11 : ℝ) * s * Real.log subalgebraInProof.x := by rw [h11Impl]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (subalgebraInProof.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hSubalgebraEqBy_47

end IsGaloisScTheory

end ArtinLSeries
