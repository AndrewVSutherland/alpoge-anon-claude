module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.Vright
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.VarInsertSubsetIff
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.AlgebraMapMapRingHom
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SpanLeCard
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LogCardLeLog
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubIff
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValuationSubringPrimes
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValueEqZero
public import P.RationalPointApproximation.BoxShearEstimates.EvalAddMonoidHomModEqOfLt
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.IteTrueCardSubtype

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsGaloisScTheory

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory

set_option maxHeartbeats 800000 in
theorem gamPrimitiveElementConstant_6 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
    haveI := subalgebraInProof.neZeroInProof
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.primeInProof_3.ne_zero⟩
    IsUniformLocal (ExpIdentityCarrier_2 R X Xb) ∧ IsUniformLocal (Vright R X Xb) ∧ Real.log (Fintype.card (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D (Q ^ R.r')) × (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨ofNatCond_2, complexInProof_9⟩ := SubalgebraGamPrimitiveElementData.algebraMapMapRingHom (L := L) β₀ A a K₀ Q cH
  refine ⟨ofNatCond_2, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  obtain ⟨valuePos_6, hSubalgebraEqLeTrans_2⟩ := complexInProof_9 gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have hd1Impl : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hd0Impl : (0 : ℝ) ≤ d := by linarith
  obtain ⟨subalgebraInProof_4, hE0⟩ : ∃ subalgebraInProof_4 : ℝ, subalgebraInProof_4 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max valuePos_6 16, fun subalgebraInProof R hx X Xb hJU => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.primeInProof_3.ne_zero⟩
  have hSubalgebraEqLeTrans_3 : (16 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hSubgroupIdentity_2⟩ := hSubalgebraEqLeTrans_2 subalgebraInProof R (le_trans (le_max_left _ _) hx)
  have hx1 : (1 : ℝ) ≤ subalgebraInProof.x := by linarith
  have hx0 : (0 : ℝ) < subalgebraInProof.x := by linarith
  have hLogEqLogNonneg_20 : 0 ≤ Real.log subalgebraInProof.x := Real.log_nonneg hx1
  have hLogEqLogPos_6 : 0 < Real.log subalgebraInProof.x := Real.log_pos (by linarith)
  have hLogLeLx : Real.log subalgebraInProof.x ≤ subalgebraInProof.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.hOneLeCH R.hCHLeC
  have hT : (100 : ℝ) ≤ subalgebraInProof.sc.T := subalgebraInProof.sc.tEqLeSelfPowLe
  have isPreconnectedInProof_12 : subalgebraInProof.sc.T ≤ subalgebraInProof.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hSubalgebraEqLeTrans_5 : subalgebraInProof.sc.T ≤ subalgebraInProof.h := le_trans isPreconnectedInProof_12 subalgebraInProof.isDedekindDomainNeIsIntegral.hPowLeH
  have hh : 0 < subalgebraInProof.h := by linarith
  have hhT : subalgebraInProof.h ≤ subalgebraInProof.h * subalgebraInProof.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have hSubalgebraIdentity_15 : subalgebraInProof.h ≤ subalgebraInProof.sc.lo :=
    le_trans hhT (le_trans (le_self_pow₀ (by nlinarith) (by omega)) subalgebraInProof.isDedekindDomainNeIsIntegral.mulBoundInProof_2)
  have hOneLeLo : (1 : ℝ) ≤ subalgebraInProof.sc.lo := by linarith
  have ha0 : 0 < subalgebraInProof.a₀ := by show 0 < subalgebraInProof.h * subalgebraInProof.x; exact mul_pos hh hx0
  have hNormEqNormPosIff : (0 : ℝ) < R.q₀ := by exact_mod_cast R.primeInProof_2.pos
  have hLtOfLtOfLeIdentity_7 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.one_lt.le
  have hE1 : 1 ≤ subalgebraInProof_4 := by
    have ha := R.hANonneg
    have hCLeH : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
    rw [hE0]; nlinarith
  have hxq : subalgebraInProof.x ≤ (R.q₀ : ℝ) :=
    calc subalgebraInProof.x = subalgebraInProof.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ subalgebraInProof.x ^ subalgebraInProof_4 := Real.rpow_le_rpow_of_exponent_le hx1 hE1
      _ ≤ R.q₀ := by rw [hE0]; exact R.hSubalgebraBound_2
  have hLogIdentity_36 : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le hNormEqNormPosIff]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hLqNonneg : 0 ≤ Real.log R.q₀ := by linarith
  have hSubalgebraIdentity_10 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ subalgebraInProof.sc.n := by simp [SubalgebraGamPrimitiveElementData.q']
  have hPosOfNeZeroIdentity_2 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have hLogEqBy_11 : (1 : ℝ) ≤ subalgebraInProof.sc.lo ^ 3 := one_le_pow₀ hOneLeLo
  have realInProof_54 : (R.q' : ℝ) * subalgebraInProof.sc.lo ^ 3 ≤ subalgebraInProof.q := by rw [hSubalgebraIdentity_10]; exact R.hSubalgebraBound_3
  have hLeTransIdentity_42 : (R.q' : ℝ) ≤ subalgebraInProof.q := by nlinarith
  have hLogEqLogLeLog_16 : Real.log R.q' ≤ Real.log subalgebraInProof.q := Real.log_le_log hPosOfNeZeroIdentity_2 hLeTransIdentity_42
  have logInProof_150 : Real.log subalgebraInProof.q ≤ 2 * subalgebraInProof.x ^ 2 := subalgebraInProof.logBound_14
  have hN : (subalgebraInProof.N : ℝ) ≤ subalgebraInProof.I * subalgebraInProof.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin subalgebraInProof.N)))
      (t := (Finset.univ : Finset (Fin subalgebraInProof.I))) (f := subalgebraInProof.detEqFromCols) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (subalgebraInProof.N : ℝ) = ∑ b : Fin subalgebraInProof.I,
        (((Finset.univ.filter fun ν => subalgebraInProof.detEqFromCols ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin subalgebraInProof.I, (((Finset.univ.filter fun ν => subalgebraInProof.detEqFromCols ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin subalgebraInProof.I, subalgebraInProof.x := Finset.sum_le_sum fun b _ => subalgebraInProof.hUnivLeX b
      _ = subalgebraInProof.I * subalgebraInProof.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.evalIdentity_12 : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold SubalgebraGamPrimitiveElementData.evalIdentity_12 SubalgebraGamPrimitiveElementData.shiftLastCoord SubalgebraGamPrimitiveElementData.valuationBound_2
    have hη : 0 < subalgebraInProof.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) subalgebraInProof.hPowBound_8
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hValuePos_9
    exact logLeMul_3 (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans subalgebraInProof.hLe_3 (by norm_num))) hLogIdentity_36
  have hI0 : (0 : ℝ) ≤ subalgebraInProof.I := Nat.cast_nonneg _
  have hCardIdentity_6 : (Fintype.card R.cardCharZero : ℝ) + subalgebraInProof.I ≤ subalgebraInProof.I * (subalgebraInProof.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.cardCharZero = subalgebraInProof.N + subalgebraInProof.I * R.evalIdentity_12 := by
      simp [SubalgebraGamPrimitiveElementData.cardCharZero, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have hDBound : (Fintype.card subalgebraInProof.w.D : ℝ) = d := by rw [hd, IsGaloisBigOperatorsTheory.cardIdentity_27 subalgebraInProof.w.toSubmoduleMaskElimMaskData]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (subalgebraInProof.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg hd0Impl (by linarith : (0 : ℝ) ≤ subalgebraInProof.x + 3 * Real.log R.q₀ + 1); linarith
  have hbig : ((Fintype.card R.cardCharZero : ℝ) + subalgebraInProof.I) * (d * (2 * subalgebraInProof.x ^ 2)) ≤ subalgebraInProof.I * (subalgebraInProof.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right hCardIdentity_6 (mul_nonneg hd0Impl (by positivity : (0 : ℝ) ≤ 2 * subalgebraInProof.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.cardCharZero := Nat.cast_nonneg _
  have hUp : IsUniformLocal fun o => ((fun k => X k o), fun b => Xb b o) := hJU
  have hUbImpl : IsUniformLocal (fun o b => Xb b o) := submoduleHASubmodule (E := fun o k => X k o) hUp
  have hCardNeZero_2 : ∀ b, IsUniformLocal (Xb b) := fun b => ((iffCardSubmoduleIndep (E := fun b o => Xb b o)).1 hUbImpl).1 b
  let e : (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) × (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q') ≃
      (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) × (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) subalgebraInProof.q (-lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (z.2 (R.subalgebraInProof_18 k))), z.2)
      invFun := fun z => (fun k => z.1 k - expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) subalgebraInProof.q (-lieLeNorm (subalgebraInProof.w.linearIndependentMemSubmodule 1) (z.2 (R.subalgebraInProof_18 k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hUe : IsUniformLocal (pairVariables (fun o k => R.submoduleExpIdentity_16 X Xb k o) (fun o b => Xb b o)) := submoduleIndep hUp e
  have hSuppLogBound : IsUniformLocal (fun o k => R.submoduleExpIdentity_16 X Xb k o) := submoduleSubmoduleHA hUe
  refine ⟨hSuppLogBound, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold SubalgebraGamPrimitiveElementData.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q') →+ (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ subalgebraInProof.w.D) (Fin subalgebraInProof.I)
    have hfsImpl : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have hbal_2 : SubmoduleCondition_3 f := ArtinLSeries.BoxShearEstimates.RangeEqTopOfSurjectiveEvalAddTheory_2.cardKer f hfsImpl
    have hMulMemAdjoin := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.swap hUe
    have h2 := ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.indHf hMulMemAdjoin hbal_2 (ArithmeticProofFramework.ResidueGeometry.uniqueApplySymmApply (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o) j = φ (Xb b o j)
    simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5]
    rw [ArtinLSeries.LocalResolutionData.SumProductRightUnivProductUnivTheory.zModIdentity_107]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q)) = R.cardSubalgebra := by
      unfold SubalgebraGamPrimitiveElementData.cardSubalgebra
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact hSubgroupIdentity_2
  ·
    have hc2Impl : Real.log (Fintype.card ((Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D (Q ^ R.r')) × (R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q))) =
        subalgebraInProof.I * (Fintype.card subalgebraInProof.w.D * (R.r' * Real.log Q)) + R.cardSubalgebra := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold SubalgebraGamPrimitiveElementData.cardSubalgebra
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [hc2Impl]
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast R.primeInProof_3.pos
    have negYInProof : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [hSubalgebraIdentity_10]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hLtOfLtOfLeIdentity_7)
    have hLogEqBy_273 : R.r' * Real.log Q ≤ Real.log subalgebraInProof.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) negYInProof).trans hLogEqLogLeLog_16
    have hLogEqSubalgebra : 0 ≤ Real.log subalgebraInProof.q := by linarith [subalgebraInProof.hPowLeLog, sq_nonneg subalgebraInProof.x]
    have hHe : R.cardSubalgebra = Fintype.card R.cardCharZero * (Fintype.card subalgebraInProof.w.D * Real.log subalgebraInProof.q) := by
      unfold SubalgebraGamPrimitiveElementData.cardSubalgebra; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card subalgebraInProof.w.D := Nat.cast_nonneg _
    have hsum : subalgebraInProof.I * (Fintype.card subalgebraInProof.w.D * (R.r' * Real.log Q)) + R.cardSubalgebra ≤
        ((Fintype.card R.cardCharZero : ℝ) + subalgebraInProof.I) * (d * (2 * subalgebraInProof.x ^ 2)) := by
      rw [hHe, hDBound]
      have h1 : subalgebraInProof.I * (d * (R.r' * Real.log Q)) ≤ subalgebraInProof.I * (d * (2 * subalgebraInProof.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLogEqBy_273.trans logInProof_150) hd0Impl) hI0
      have h2 : (Fintype.card R.cardCharZero : ℝ) * (d * Real.log subalgebraInProof.q) ≤ Fintype.card R.cardCharZero * (d * (2 * subalgebraInProof.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logInProof_150 hd0Impl) hP0
      linarith
    refine hsum.trans (hbig.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have hG1Impl : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have hq2Impl : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.primeInProof_2.two_le
    have hPowEqBy_697 : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) hq2Impl G
    have hLogEqLogNonneg_4 : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos hNormEqNormPosIff).trans (by linarith)
    have frameInProof_12 : S ≤ 2 * d * (5 * R.q₀) := by
      have hinImpl : subalgebraInProof.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left hinImpl (by linarith)
    have hxa : subalgebraInProof.x ^ a * subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.hANonneg])
    have hMapDivIdentity_2 : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have h8Impl : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) hq2Impl 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have hEncodeBoundDistinct : 0 ≤ subalgebraInProof.x ^ a := Real.rpow_nonneg hx0.le _
    have hSubalgebraEqRpowNonneg_2 : 0 ≤ subalgebraInProof.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have hZImpl := R.hCardLeZ
    rw [← hG] at hZImpl
    calc (subalgebraInProof.I : ℝ) * (subalgebraInProof.x ^ 2 * S) ≤ subalgebraInProof.x ^ a * (subalgebraInProof.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul subalgebraInProof.bMembership_3 (mul_le_mul_of_nonneg_left frameInProof_12 (by positivity)) (by positivity) hEncodeBoundDistinct
      _ = 10 * (d * R.q₀) * (subalgebraInProof.x ^ a * subalgebraInProof.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * subalgebraInProof.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPowEqBy_697 (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * subalgebraInProof.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * subalgebraInProof.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right hMapDivIdentity_2 hSubalgebraEqRpowNonneg_2
      _ ≤ R.Z := hZImpl

end IsGaloisScTheory

end ArtinLSeries
