module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.GaloisResidueFamilies.RationalApproximationBounds.DistLeCard
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound3
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubalgebraBound10
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubmoduleEqvEqZero
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree
public import P.GaloisPrimeEstimates.ModulusChanges.AttachHS
public import P.GaloisResidueFamilies.GaloisStepSchedules.ExceptionalLeLogHeight
public import P.GaloisPrimeEstimates.ModulusChanges.DistEqCone
public import P.ResidueConePoints.PrimewiseSpans.CoeUnionPrimes

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open IsGaloisScTheory.RpowMulNatCastRpowTwoTheory

namespace IsGaloisScTheory.E'EqCeilMonoTheory


set_option maxHeartbeats 800000 in
theorem gamPrimitiveElementConstant_5 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
    ∀ bi : Fin subalgebraInProof.I × Fin R.evalIdentity_12,
      (haveI := subalgebraInProof.neZeroInProof; R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi))) subalgebraInProof.q (X (.inr bi))).firstMoment = 0 ∧
      subalgebraInProof.w.IsHomogeneousSubalgebraCondition (haveI := subalgebraInProof.neZeroInProof; R.ℛ.fractionRingAlgebraMap (logInProof_24 subalgebraInProof.a₀ (R.S (.inr bi))) subalgebraInProof.q (X (.inr bi)))
        (subalgebraInProof.x ^ ((a + 12) * (cH + 1))) (subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 70))) (subalgebraInProof.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := FloorEqIffFloorLtTheory.subalgebraBound_4 (L := L) β₀ A a K₀ Q cH
  obtain ⟨subringInProof_20, hJImpl⟩ := HgexpE'EqTheory.subalgebraBound_16 hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG subringInProof_20), fun gamPrimitiveElementConstant_8 hc gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨algebraMapIdentity_13, instFintypeInProof⟩ := hF gamPrimitiveElementConstant_8 (le_trans (le_max_left _ _) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨aevalInProof_93, coverInProof_2⟩ := hG gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) gam_2 primitiveElementConstantImpl c B
  obtain ⟨hLeTransIdentity_7, hAddEqFromBlocks⟩ := hJImpl gamPrimitiveElementConstant_8 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) gam_2 primitiveElementConstantImpl c B
  refine ⟨max (max algebraMapIdentity_13 aevalInProof_93) (max hLeTransIdentity_7 (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun subalgebraInProof R hx X Xb hJU bi => ?_⟩
  have := subalgebraInProof.neZeroInProof
  have hxF : algebraMapIdentity_13 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hSubalgebraEqLeTrans : aevalInProof_93 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : hLeTransIdentity_7 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ subalgebraInProof.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, initInProof_2, hAdm, -⟩ := instFintypeInProof subalgebraInProof R hxF
  obtain ⟨g, -, -, -, -, hdiscInProof_2⟩ := coverInProof_2 subalgebraInProof R hSubalgebraEqLeTrans bi
  have J := fun τ => (hAddEqFromBlocks subalgebraInProof R hxJ bi τ).some
  have hXLeExp : IsUniformLocal (X (.inr bi)) := R.artinLSeries_28 hJU (.inr bi)
  have hDLeN : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have hd1Impl : (1 : ℝ) ≤ d := by exact_mod_cast hDLeN
  have hx1 : 1 ≤ subalgebraInProof.x := by linarith
  have hx0 : 0 < subalgebraInProof.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ subalgebraInProof.x := by linarith
  have ha : 0 ≤ a := R.hANonneg
  have hD1 : (1 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := by exact_mod_cast subalgebraInProof.w.oneLeCard
  have hCardEqSubalgebra : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.w.algebraMapInProof := subalgebraInProof.w.cardLeAlgebraMap
  have hOneLeC_2 : 1 ≤ subalgebraInProof.w.algebraMapInProof := hD1.trans hCardEqSubalgebra
  have hLogIdentity_8 : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have hAlgebraMapLeLog : subalgebraInProof.w.algebraMapInProof ≤ subalgebraInProof.x := by
    have h1 : subalgebraInProof.w.algebraMapInProof ≤ subalgebraInProof.w.algebraMapInProof ^ 10 := le_self_pow₀ hOneLeC_2 (by norm_num)
    have h2 := subalgebraInProof.isDedekindDomainNeIsIntegral.algebraMapLeS
    linarith
  have hDx : (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.x := hCardEqSubalgebra.trans hAlgebraMapLeLog
  have hZBound_4 : 100 ≤ R.Z := R.hZBound
  have hZ1 : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ subalgebraInProof.h := (pow_le_pow_right₀ hZ1 (by omega)).trans R.hGamLeSubalgebra
  have hh1Impl : 1 ≤ subalgebraInProof.h := (one_le_pow₀ hZ1).trans hh
  have hc1 : 1 ≤ c := R.hOneLeCH.trans R.hCHLeC
  have hTBound_2 : 100 ≤ subalgebraInProof.sc.T := subalgebraInProof.sc.tEqLeSelfPowLe
  have hMulEqOneLeMulOfOneLeOfOneLe : 1 ≤ subalgebraInProof.h * subalgebraInProof.sc.T := one_le_mul_of_one_le_of_one_le hh1Impl (by linarith)
  have hAppendEqBy : subalgebraInProof.h * subalgebraInProof.sc.T ≤ subalgebraInProof.sc.G := (le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)).trans subalgebraInProof.isDedekindDomainNeIsIntegral.hPowBound_5
  have hLogIdentity_38 : subalgebraInProof.h * subalgebraInProof.sc.T ≤ subalgebraInProof.sc.lo := (le_self_pow₀ hMulEqOneLeMulOfOneLeOfOneLe (by omega)).trans subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2
  have realInProof_47 : 1 ≤ subalgebraInProof.sc.ω.Λ := (one_le_pow₀ hMulEqOneLeMulOfOneLeOfOneLe).trans subalgebraInProof.isDedekindDomainNeIsIntegral.hPowBound
  have hPowEqOneLePow_2 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hxp : 1 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have hSubalgebraEqBy_21 : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ hPowEqOneLePow_2
    calc subalgebraInProof.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.hCardLeZ
  have hxZImpl : subalgebraInProof.x ≤ R.Z := by
    have : subalgebraInProof.x ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one subalgebraInProof.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have hPowEqZeroLe : 0 ≤ 4 * (a + 30) := by linarith
  have hdimLe : subalgebraInProof.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (powBoundInProof_720 hx1 hPowEqZeroLe hSubalgebraEqBy_21 3)
  have ncardInProof_6 : subalgebraInProof.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (powBoundInProof_720 hx1 hPowEqZeroLe hSubalgebraEqBy_21 5)
  have hP2 : subalgebraInProof.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (powBoundInProof_720 hx1 hPowEqZeroLe hSubalgebraEqBy_21 2)
  have hSubalgebraIdentity_45 : subalgebraInProof.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.hSubalgebraBound_2
  have hByIdentity_874 : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ hPowEqOneLePow_2 (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * subalgebraInProof.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.hCardLeZ
  have hZBound_7 : subalgebraInProof.x ^ ((a + 12) * cH) ≤ R.Z := hSubalgebraIdentity_45.trans hByIdentity_874
  have hOneBound_53 : 1 ≤ subalgebraInProof.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have hScEqHT : 100 ≤ R.sc'.T := R.sc'.tEqLeSelfPowLe
  have hValueNeZero_25 : 0 < R.sc'.T := by linarith
  have hcTImpl : 1 ≤ gam_2 := by
    rcases Nat.eq_zero_or_pos gam_2 with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.tEqLeSelfPowLe
      have h2 : R.sc'.T = 1 := R.hScEqGam.trans (key gam_2 h0)
      linarith
    · exact h0
  have hScEqLeSelfPow : R.Z ≤ R.sc'.T := by rw [R.hScEqGam]; exact le_self_pow₀ hZ1 (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsTImpl : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ hValueNeZero_25.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) hScEqHT
  have hScEqOneDiv : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.addLeLog
  have tendstoAtTop_25 : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right hScEqOneDiv hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.valuePos.le hValueNeZero_25.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.hPowBound_2
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have hCardEqBy : ZeroFreeHalfPlane.binEntropyBound (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    mulLePow_64 R.sc'.valuePos_2.le hs0 hs1 hsTImpl tendstoAtTop_25
  have hScEqBy_8 : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.hMatrixBound_6)
  have hEBound : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [hsTImpl]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right hScEqBy_8 (by positivity)
  have hs2Impl : s ^ 2 ≤ subalgebraInProof.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) hScEqLeSelfPow 2))
  have hn : subalgebraInProof.sc.n ≤ subalgebraInProof.mvPolynomialInProof_5 := by
    have logInProof_152 : 1 ≤ Real.log subalgebraInProof.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : subalgebraInProof.x ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ logInProof_152)
    rw [subalgebraInProof.isDedekindDomainNeIsIntegral.n_eq]
    exact Nat.ceil_mono h1
  have hScEqBy_22 : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have filterInProof_54 : 0 < R.scInProof_4.β := by
      refine lt_of_lt_of_le ?_ R.hSubalgebraBound_6
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : subalgebraInProof.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : subalgebraInProof.x ≤ subalgebraInProof.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one subalgebraInProof.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.hSubalgebraBound_2.trans (le_self_pow₀ hPowEqOneLePow_2 (by norm_num)))
    have hLoBound_3 : R.scInProof_4.β ≤ R.sc'.lo := by
      rw [R.hScEqSubalgebra]
      have hq2Impl : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : subalgebraInProof.h * subalgebraInProof.x / (R.q₀ : ℝ) ^ 2 ≤ subalgebraInProof.h := by
        rw [div_le_iff₀ hq2Impl]; nlinarith
      have h2 : subalgebraInProof.h ≤ subalgebraInProof.h * subalgebraInProof.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.hSubalgebraBound_5]
    exact (inv_anti₀ filterInProof_54 hLoBound_3).trans R.subalgebraMatrix_3.1.1.2
  have submoduleZMod_124 : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ subalgebraInProof.sc.n),
      subalgebraInProof.w.DigitsCondition P subalgebraInProof.sc.n R.sc'.τ E (subalgebraInProof.w.submoduleInProof_5 τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ subalgebraInProof.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have errInProof_14 : P ∈ subalgebraInProof.w.submoduleAddSubmonoid := subalgebraInProof.isDedekindDomainNeIsIntegral.thinInProof.2.1 (by rw [← R.hScEqSubalgebra_2]; exact hP)
    have hPY : (P : ℝ) ≤ R.sc'.Y := (R.sc'.existsComputableEffectiveCase P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have hHahnSeriesIdentity : 1 ≤ R.sc'.Y := hP1.trans hPY
    have hOneLeLo : 1 ≤ R.sc'.lo := by rw [R.hScEqSubalgebra]; linarith
    have hSumMemRange : ((P : ℝ) ^ subalgebraInProof.sc.n) * R.sc'.lo ≤ subalgebraInProof.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hPY _).trans (pow_le_pow_right₀ hHahnSeriesIdentity hn))
        (by linarith)).trans hAdm.1
    have hPowEqPowPos_4 : 0 ≤ (P : ℝ) ^ subalgebraInProof.sc.n := by positivity
    have hm : (P : ℕ) ^ subalgebraInProof.sc.n ≤ subalgebraInProof.q := by
      have h : ((P : ℝ) ^ subalgebraInProof.sc.n) ≤ subalgebraInProof.q := (le_mul_of_one_le_right hPowEqPowPos_4 hOneLeLo).trans hSumMemRange
      exact_mod_cast h
    obtain ⟨E, squarefreeInProof_10, hValuePos_60⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.zModLePow_2 subalgebraInProof.w (β := τ) (σ := Unit) (q := fun _ => subalgebraInProof.q)
      (X := fun _ => X (.inr bi)) (ZeroFreeHalfPlane.Field.QuantitativeImpl.CoeUnionPrimesTheory.submoduleIndepEquivGt_2 hXLeExp) errInProof_14 (n := subalgebraInProof.sc.n) (fun _ => hm)
    refine ⟨E (), (iffCardSubmoduleIndep.mp squarefreeInProof_10).1 (), (hValuePos_60 ()).trans ?_⟩
    have hq0Impl : (0 : ℝ) < subalgebraInProof.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne subalgebraInProof.q)
    show (((P : ℕ) ^ subalgebraInProof.sc.n : ℕ) : ℝ) / (subalgebraInProof.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ hq0Impl]
    push_cast
    have hLoNonneg_2 : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ subalgebraInProof.sc.n = (P : ℝ) ^ subalgebraInProof.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ subalgebraInProof.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right hSumMemRange (inv_nonneg.2 hLoNonneg_2.le)
      _ ≤ subalgebraInProof.q * R.sc'.τ := mul_le_mul_of_nonneg_left hScEqBy_22 hq0Impl.le
      _ = R.sc'.τ * subalgebraInProof.q := mul_comm _ _
  have hValueNonneg_51 : 0 < subalgebraInProof.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have hOneBound_35 : subalgebraInProof.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : subalgebraInProof.x ^ (-2 : ℝ) = (subalgebraInProof.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : subalgebraInProof.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card subalgebraInProof.w.D) := by
    have h1 : subalgebraInProof.x ^ (-(20 * (a + 12))) ≤ subalgebraInProof.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card subalgebraInProof.w.D : ℝ) ≤ subalgebraInProof.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ subalgebraInProof.x by linarith) hx0.le
      rw [sq]; linarith
    calc subalgebraInProof.x ^ (-(20 * (a + 12))) * (20 * Fintype.card subalgebraInProof.w.D) ≤ (subalgebraInProof.x ^ 2)⁻¹ * subalgebraInProof.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hAevalEqPow : subalgebraInProof.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ subalgebraInProof.sc.T := by
    have h := R.hSubalgebraBound_7
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have sqrtCard_3 : subalgebraInProof.x ^ ((a + 12) * cH) ≤ max R.sc'.G subalgebraInProof.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (hAevalEqPow.trans (subalgebraInProof.sc.maxBound.trans (le_max_right _ _)))
  have hBBound_6 : subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79)) ≤ max R.sc'.G subalgebraInProof.sc.G := by
    have h1 : subalgebraInProof.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : subalgebraInProof.h ≤ subalgebraInProof.h * subalgebraInProof.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79)) ≤ subalgebraInProof.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (hAppendEqBy.trans (le_max_right _ _)))
  have hValueNonneg_27 : (max R.sc'.G subalgebraInProof.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G subalgebraInProof.sc.G with h | h
    · rw [max_eq_right h, R.hScEqSubalgebra_2]
      have hee : subalgebraInProof.sc.e ≤ R.sc'.e :=
        R.addLeLog.trans (div_le_self R.sc'.valuePos.le (one_le_pow₀ (by linarith)))
      have hG0Impl : 0 ≤ subalgebraInProof.sc.G := by linarith [subalgebraInProof.sc.maxBound]
      calc (subalgebraInProof.sc.G / R.sc'.e) ^ 20 ≤ (subalgebraInProof.sc.G / subalgebraInProof.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg hG0Impl R.sc'.valuePos.le) (div_le_div_of_nonneg_left hG0Impl subalgebraInProof.sc.valuePos hee) 20
        _ ≤ subalgebraInProof.sc.ω.Λ := subalgebraInProof.sc.hPowBound
    · rw [max_eq_left h]; exact R.sc'.hPowBound
  have hdist := ScApproxTheory.distLeCard_28 R.ℛ (by have := R.hMatrixBound_6; omega) (initInProof_2 (.inr bi)) hAdm hn J
    (fun τ => (hdiscInProof_2 τ).1) hOneBound_35 (le_max_left R.sc'.G subalgebraInProof.sc.G) hValueNonneg_27 sqrtCard_3 hBBound_6 hε hXLeExp submoduleZMod_124
  have hMaxIdentity_30 : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ subalgebraInProof.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans realInProof_47
  obtain ⟨hsum, -⟩ := subalgebraInProof.w.spanGtDist (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) hDLeN (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) subalgebraInProof.sc.ω
    subalgebraInProof.isDedekindDomainNeIsIntegral.thinInProof.2.1 (R₀ := subalgebraInProof.x ^ ((a + 12) * cH)) (B₀ := subalgebraInProof.h * subalgebraInProof.x ^ (-(10 * a + 79)))
    (e₀ := subalgebraInProof.x ^ (-(20 * (a + 12)))) (S := d * (subalgebraInProof.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => IsPolarToInvariants.eNNRealLeBall ((J τ).topInProof_2 _ hXLeExp)) (fun τ _ => (J τ).approx _ hXLeExp) (fun _ _ => le_rfl)
    hOneBound_53 (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) hValueNonneg_51 hOneBound_35
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (hMaxIdentity_30 _)
  simp only [one_smul] at hsum
  have happ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.evalBoundInProof_4 subalgebraInProof.w hsum hdist
  refine ⟨IsPolarToInvariants.eNNRealLeBall (R.ℛ.topInProof_2 (X (.inr bi)) (initInProof_2 (.inr bi)) hAdm hXLeExp),
    ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono subalgebraInProof.w happ ?_ ?_ ?_⟩
  · exact sqrtBound_4 hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact exceptionalLeLogHeight hx1 ha hd1Impl hdx hZBound_4 hh hxZImpl (by linarith) (hAlgebraMapLeLog.trans hxZImpl) hOneBound_53 hZBound_7 hdimLe ncardInProof_6
  · exact numberFieldNonneg (by linarith) ha (by linarith) (by linarith) hDx (Real.sqrt_nonneg _) hCardEqBy hEBound hs2Impl

end IsGaloisScTheory.E'EqCeilMonoTheory

end ArtinLSeries
