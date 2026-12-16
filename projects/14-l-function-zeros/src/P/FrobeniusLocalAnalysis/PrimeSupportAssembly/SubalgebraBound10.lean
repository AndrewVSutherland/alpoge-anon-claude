module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound3
public import P.GaloisPrimeEstimates.PrimeDigitElements.MulLePow
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory.HgexpE'EqTheory

theorem logLePow_110 (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have hPowLeX_3 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have differentiableOnEqExp : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left differentiableOnEqExp hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem subalgebraBound_16 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (bi : Fin subalgebraInProof.I × Fin R.evalIdentity_12) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := subalgebraInProof.neZeroInProof; subalgebraInProof.w.NeZeroSubmoduleZModDigitsData R.sc'.ω τ subalgebraInProof.q subalgebraInProof.sc.n (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi)) τ)
        (subalgebraInProof.x ^ ((a + 12) * cH)) (subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79))) (subalgebraInProof.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (subalgebraInProof.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := IsGaloisScTheory.FloorEqIffFloorLtTheory.subalgebraBound_4 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  obtain ⟨x₂, hMaxLeMaxRight_7, hx₂⟩ := logLePow_110 (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun subalgebraInProof R hx bi τ => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  obtain ⟨g, hHgexpSubalgebra_3, hHgexpSubalgebra_2, hToNatIdentity, hgexp, hHgexpSubalgebra⟩ := hx₁ subalgebraInProof R ((le_max_left _ _).trans hx) bi
  have ha₀ : subalgebraInProof.a₀ = subalgebraInProof.h * subalgebraInProof.x := rfl
  rw [ha₀] at hHgexpSubalgebra_3 hHgexpSubalgebra_2
  have hxx : x₂ ≤ subalgebraInProof.x := (le_max_right _ _).trans hx
  have hPowLeX_3 : 4 ≤ subalgebraInProof.x := hMaxLeMaxRight_7.trans hxx
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have ha := R.hANonneg
  have hS := subalgebraInProof.isDedekindDomainNeIsIntegral
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = subalgebraInProof.x ^ (a + 12) := ⟨_, rfl⟩
  have hxTImpl : subalgebraInProof.x ≤ T := by
    rw [hT]
    calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ subalgebraInProof.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : subalgebraInProof.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have coefficientNormInProof : 1 ≤ T := hx1.trans hxTImpl
  have hTBound_2 : 100 ≤ T := by
    have : (100 : ℝ) ≤ subalgebraInProof.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ subalgebraInProof.x ^ 12 := pow_le_pow_left₀ (by norm_num) hPowLeX_3 12
    linarith
  have hMulMemLattice : 2 * subalgebraInProof.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ subalgebraInProof.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ subalgebraInProof.x ^ 10 := pow_le_pow_left₀ (by norm_num) hPowLeX_3 10
    have : 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ (12 : ℕ) :=
      calc 2 * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 10 * subalgebraInProof.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = subalgebraInProof.x ^ 12 := by ring
    linarith
  have hMaxIdentity : ∀ k : ℕ, subalgebraInProof.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have hPowEqLeTrans_4 : subalgebraInProof.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, hMaxIdentity]
  have hPosOfNeZeroIdentity_3 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hOutIdentity_3 : T ^ cH * subalgebraInProof.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← hMaxIdentity cH, ← Real.rpow_add hx0]
    exact R.hSubalgebraBound_2
  have hSubalgebraEqPowNonneg : 1 ≤ subalgebraInProof.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have hPowEqOneLePow_94 : 1 ≤ T ^ cH := one_le_pow₀ coefficientNormInProof
  have hPowEqLeTrans_14 : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one hPowEqOneLePow_94) hSubalgebraEqPowNonneg) hOutIdentity_3
  have hTleImpl : T ≤ T ^ cH := le_self_pow₀ coefficientNormInProof (Nat.one_le_iff_ne_zero.mp R.hOneLeCH)
  have hxq : subalgebraInProof.x ≤ R.q₀ := hxTImpl.trans (hTleImpl.trans hPowEqLeTrans_14)
  have hCardEqCardImageLe_2 : T ≤ subalgebraInProof.sc.T := by
    have hp : T ^ (cH + 1) ≤ subalgebraInProof.sc.T := by rw [hT]; exact R.hSubalgebraBound_7
    exact (le_self_pow₀ coefficientNormInProof (Nat.succ_ne_zero cH)).trans hp
  have hSubalgebraIdentity_9 := subalgebraInProof.sc.tEqLeSelfPowLe
  have hc : cH ≤ c := R.hCHLeC
  have hh1Impl : 1 ≤ subalgebraInProof.h := le_trans (one_le_pow₀ (by linarith)) hS.hPowLeH
  have hZ1 : 1 ≤ R.Z := by linarith [R.hZBound]
  have hZModEqSubgroup : R.Z ≤ subalgebraInProof.h := le_trans (le_self_pow₀ hZ1 (by omega)) R.hGamLeSubalgebra
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hAevalIdentity_10 : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ hPowEqOneLePow_2 (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.hCardLeZ
  have hPowBound_72 : T ^ cH ≤ g.β := by
    refine le_trans ?_ hHgexpSubalgebra_3
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hPowEqLeTrans_14 (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ hPowEqOneLePow_2 (by norm_num)
      _ ≤ R.Z := hAevalIdentity_10
      _ ≤ subalgebraInProof.h := hZModEqSubgroup
      _ ≤ subalgebraInProof.h * subalgebraInProof.x := le_mul_of_one_le_right (by linarith) hx1
  have formHeightInProof_10 : g.β ≤ subalgebraInProof.h := hHgexpSubalgebra_2.trans (by
    rw [div_le_iff₀ hPosOfNeZeroIdentity_3]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have logInProof_149 : g.β * T ≤ subalgebraInProof.h * subalgebraInProof.sc.T := mul_le_mul formHeightInProof_10 hCardEqCardImageLe_2 (by linarith) (by linarith)
  have hpowImpl : (g.β * T) ^ cH ≤ (subalgebraInProof.h * subalgebraInProof.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.hValuePos.le (by linarith)) logInProof_149 cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hh1Impl (by linarith)) hc)
  have hSubalgebraIdentity_48 : T ^ cH ≤ subalgebraInProof.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) hCardEqCardImageLe_2 cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (subalgebraInProof.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one hPowEqOneLePow_94) hSubalgebraIdentity_48
  have hAlgebraMapLeT : subalgebraInProof.w.algebraMapInProof ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.algebraMapLeS]
  have hY := ZeroFreeHalfPlane.PowLePowRightLeSelfPowTheory.notNonemptyIffEqEmptySumEmptyLe subalgebraInProof.sc
  have hn : (subalgebraInProof.sc.n : ℝ) < subalgebraInProof.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have hLogEqLogNonneg_12 : 0 ≤ Real.log subalgebraInProof.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have hLogEqLogPos_4 : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have hLogIdentity_73 : Real.log subalgebraInProof.sc.Y ≤ max B 0 * Real.log subalgebraInProof.x :=
    hS.hLogBound_5.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hLogEqLogPos_4)
  have hn1 : ((subalgebraInProof.sc.n : ℝ) + 1) * Real.log subalgebraInProof.sc.Y ≤ subalgebraInProof.x ^ 2 :=
    (mul_le_mul (by linarith) hLogIdentity_73 hLogEqLogNonneg_12 (by linarith)).trans (hx₂ _ hxx)
  have naturalInProof_40 : (subalgebraInProof.sc.n : ℝ) * Real.log subalgebraInProof.sc.Y ≤ T := by
    have e : ((subalgebraInProof.sc.n : ℝ) + 1) * Real.log subalgebraInProof.sc.Y = subalgebraInProof.sc.n * Real.log subalgebraInProof.sc.Y + Real.log subalgebraInProof.sc.Y := by ring
    nlinarith [sq_nonneg subalgebraInProof.x]
  have hq0Impl : (0 : ℝ) < subalgebraInProof.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne subalgebraInProof.q)
  have hSqrtBound_2 : subalgebraInProof.sc.Y ^ (subalgebraInProof.sc.n + 1) ≤ subalgebraInProof.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) hq0Impl, Real.log_pow]
    push_cast
    linarith [subalgebraInProof.hPowLeLog]
  have hSubalgebraIdentity_68 : (g.β * T) ^ cH ≤ subalgebraInProof.sc.Y := (hpowImpl.trans hS.mulBoundInProof_2).trans hY.1
  have hYDvdQ : subalgebraInProof.sc.Y ^ subalgebraInProof.sc.n * (g.β * T) ^ cH ≤ subalgebraInProof.q :=
    calc subalgebraInProof.sc.Y ^ subalgebraInProof.sc.n * (g.β * T) ^ cH ≤ subalgebraInProof.sc.Y ^ subalgebraInProof.sc.n * subalgebraInProof.sc.Y :=
          mul_le_mul_of_nonneg_left hSubalgebraIdentity_68 (pow_nonneg (by linarith [hY.2]) _)
      _ = subalgebraInProof.sc.Y ^ (subalgebraInProof.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ subalgebraInProof.q := hSqrtBound_2
  have hExpEqBy_20 : (subalgebraInProof.q : ℝ) ≤ Real.exp T :=
    calc (subalgebraInProof.q : ℝ) = Real.exp (Real.log subalgebraInProof.q) := (Real.exp_log hq0Impl).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (subalgebraInProof.logBound_14.trans hMulMemLattice)
  let sc₁ := subalgebraInProof.sc.evalIffShift T naturalInProof_40 hTBound_2 hCardEqCardImageLe_2
  have hW : subalgebraInProof.w.AlgebraMapCondition_4 cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), hPowBound_72, hpowImpl.trans hS.mulBoundInProof_2, hpowImpl.trans hS.hPowBound, hS.realInProof_7,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.powBoundInProof_17⟩,
      ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.mono subalgebraInProof.w hinv hS.thinInProof, hAlgebraMapLeT⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact hToNatIdentity
  obtain ⟨ζ⟩ := R.expIdentityBound τ sc₁ g hW (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi)) τ) subalgebraInProof.q (hHgexpSubalgebra τ).1 (hHgexpSubalgebra τ).2.1 (hHgexpSubalgebra τ).2.2
    hYDvdQ hExpEqBy_20
  have hScEqHT : 100 ≤ R.sc'.T := R.sc'.tEqLeSelfPowLe
  have hValueNeZero_25 : 0 < R.sc'.T := by linarith
  have hcTImpl : 1 ≤ gam_2 := by
    rcases Nat.eq_zero_or_pos gam_2 with h0 | h0
    · have h1 : R.Z ^ gam_2 = 1 := by
        rw [show R.Z ^ gam_2 = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.hScEqGam]
    · exact h0
  have hLeTransIdentity_36 : R.Z ≤ R.sc'.T := by
    rw [R.hScEqGam]
    exact le_self_pow₀ hZ1 (by omega)
  have heImpl : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos hValueNeZero_25 4) (pow_le_pow_right₀ (by linarith) R.hMatrixBound_6)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have hNeInProof : R.sc'.T ≠ 0 := hValueNeZero_25.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.hPowBound_2
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.valuePos.le hValueNeZero_25.le) (div_le_div_of_nonneg_right heImpl hValueNeZero_25.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have hExpBound_10 : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (hTleImpl.trans hPowEqLeTrans_14) 10).trans (hAevalIdentity_10.trans hLeTransIdentity_36)
  have hbig : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) hExpBound_10 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) hbig)
  have hxe : subalgebraInProof.x ^ (-(10 * a + 79)) * subalgebraInProof.x ^ (10 * (a + 8)) = subalgebraInProof.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (subalgebraInProof.h * subalgebraInProof.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right hHgexpSubalgebra_2 (pow_nonneg (by linarith) _)
      _ ≤ subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hPosOfNeZeroIdentity_3]
          calc subalgebraInProof.h * subalgebraInProof.x * T ^ cH
              = subalgebraInProof.h * (subalgebraInProof.x ^ (-(10 * a + 79)) * (T ^ cH * subalgebraInProof.x ^ (10 * (a + 8)))) := by
                rw [show subalgebraInProof.x ^ (-(10 * a + 79)) * (T ^ cH * subalgebraInProof.x ^ (10 * (a + 8))) =
                  T ^ cH * (subalgebraInProof.x ^ (-(10 * a + 79)) * subalgebraInProof.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ subalgebraInProof.h * (subalgebraInProof.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hOutIdentity_3 (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.hScEqSubalgebra_2]
  obtain ⟨ζ', -⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono subalgebraInProof.w ζ (hMaxIdentity cH).ge hB hPowEqLeTrans_4.ge hτ hPowEqLeTrans_4.ge
  exact ⟨ζ'⟩

end IsGaloisScTheory.HgexpE'EqTheory

end ArtinLSeries
