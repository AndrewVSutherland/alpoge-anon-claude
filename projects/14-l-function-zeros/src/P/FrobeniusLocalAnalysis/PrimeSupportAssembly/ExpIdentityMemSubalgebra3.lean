module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ShiftLastCoord
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SpanLeCard
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LogCardLeLog
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SqrtBound
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.SubIff
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.ValuationSubringPrimes
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValueEqZero

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.SumMapLeLogIffExpLeTheory

theorem uLeV_4 {u v : ℝ} (hvImpl : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem sqrtBound_8 {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

end ArtinLSeries.SumMapLeLogIffExpLeTheory

namespace ArtinLSeries

open MeasureTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem SubalgebraGamPrimitiveElementData.expIdentityMemSubalgebra_3 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ gamPrimitiveElementConstant_8 : ℕ, c₀ ≤ gamPrimitiveElementConstant_8 → ∀ (gam_2 primitiveElementConstantImpl c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (subalgebraInProof : QuantitativeNeZeroStartScData L β₀ A a c B) (R : SubalgebraGamPrimitiveElementData subalgebraInProof K₀ Q cH gam_2 gamPrimitiveElementConstant_8 primitiveElementConstantImpl), x₀ ≤ subalgebraInProof.x →
    ∀ v : R.supp → Fin subalgebraInProof.I → LocalResolutionData.PrimesResLargeErrData L, (∀ p b, (R.L' p).SubringLocalResolutionDataCondition subalgebraInProof.mvPolynomialInProof_5 (subalgebraInProof.bMembership p.1) (v p b)) →
    ∀ (X : R.cardCharZero → MixedSampleSpace → expIdentity subalgebraInProof.w.D subalgebraInProof.q) (Xb : Fin subalgebraInProof.I → MixedSampleSpace → expIdentity subalgebraInProof.w.D R.q'), R.HaveISubalgebraCondition X Xb →
      ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) +
          ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) ≤
        subalgebraInProof.a₀ * subalgebraInProof.x ^ 5 * Real.sqrt subalgebraInProof.I := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, hc2Impl⟩ := NEqNumLeTheory.subIff_2 (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun gamPrimitiveElementConstant_8 hOneBound_41 gam_2 primitiveElementConstantImpl c B => ?_⟩
  have hc4Impl : 4 ≤ gamPrimitiveElementConstant_8 := le_trans (le_max_left _ _) hOneBound_41
  obtain ⟨x2Impl, hx2⟩ := hc2Impl gamPrimitiveElementConstant_8 (le_trans (le_max_right _ _) hOneBound_41) gam_2 primitiveElementConstantImpl c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have hd1Impl : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hd0Impl : (0 : ℝ) ≤ d := by linarith
  obtain ⟨subalgebraInProof_4, hE0⟩ : ∃ subalgebraInProof_4 : ℝ, subalgebraInProof_4 = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨SubalgebraAddBoundMatrixIdentityData, hZ0⟩ : ∃ SubalgebraAddBoundMatrixIdentityData : ℝ,
      SubalgebraAddBoundMatrixIdentityData = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨powBoundInProof_2, -, hx3⟩ := SumMapLeLogIffExpLeTheory.sqrtBound_17 d (max 1 subalgebraInProof_4) (max 1 SubalgebraAddBoundMatrixIdentityData) (Real.log K₀) hd1Impl
    (le_max_left _ _) (le_max_left _ _) (Real.log_natCast_nonneg K₀)
  refine ⟨max (max x2Impl powBoundInProof_2) 16, fun subalgebraInProof R hx v hvImpl X Xb hJU => ?_⟩
  haveI := subalgebraInProof.neZeroInProof
  have hSubalgebraEqLeTrans_12 : x2Impl ≤ subalgebraInProof.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hSubalgebraEqLeTrans_10 : powBoundInProof_2 ≤ subalgebraInProof.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hSubalgebraEqLeTrans_3 : (16 : ℝ) ≤ subalgebraInProof.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, hHcardHstalk, -⟩ := hx2 subalgebraInProof R hSubalgebraEqLeTrans_12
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
  have hSubalgebraEqBy_15 : (subalgebraInProof.mvPolynomialInProof_5 : ℝ) ≤ subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 + 1 := by
    unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have hSubalgebraEqUnfold_2 : 1 ≤ subalgebraInProof.mvPolynomialInProof_5 := by unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos hLogEqLogPos_6 2))
  have hSubalgebraIdentity_20 : (1 : ℝ) ≤ subalgebraInProof.mvPolynomialInProof_5 := by exact_mod_cast hSubalgebraEqUnfold_2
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
  have hLogEqBy_154 : Real.log R.q₀ ≤ Real.log 2 + max 1 subalgebraInProof_4 * Real.log subalgebraInProof.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * subalgebraInProof.x ^ subalgebraInProof_4) :=
      Real.log_le_log hNormEqNormPosIff (by rw [hE0]; exact R.hSubalgebraBound)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 subalgebraInProof_4) hLogEqLogNonneg_20
    linarith
  have hZBound_4 : (100 : ℝ) ≤ R.Z := R.hZBound
  have hLogEqLogNonneg_36 : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have hLogEqBy_171 : Real.log R.Z ≤ max 1 SubalgebraAddBoundMatrixIdentityData * Real.log subalgebraInProof.x := by
    have h1 := Real.log_le_log (by linarith) R.sBound_2
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log subalgebraInProof.x ≤
        max 1 SubalgebraAddBoundMatrixIdentityData * Real.log subalgebraInProof.x :=
      mul_le_mul_of_nonneg_right (by rw [← hZ0]; exact le_max_right 1 SubalgebraAddBoundMatrixIdentityData) hLogEqLogNonneg_20
    push_cast at h1 h2 ⊢
    linarith
  have hSubalgebraEqBy_8 : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ R.Z := by
    have h3 : subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 3 := by
      have : Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x ^ 2 := pow_le_pow_left₀ hLogEqLogNonneg_20 hLogLeLx 2
      calc subalgebraInProof.x * Real.log subalgebraInProof.x ^ 2 ≤ subalgebraInProof.x * subalgebraInProof.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = subalgebraInProof.x ^ 3 := by ring
    have h4 : subalgebraInProof.x ^ (3 : ℕ) ≤ subalgebraInProof.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.hANonneg
      push_cast
      linarith
    have h5 : subalgebraInProof.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ hLtOfLtOfLeIdentity_7)) R.hCardLeZ
    linarith
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast R.primeInProof_3.pos
  have hLogEqLogNatCastNonneg_11 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have hLogEqLogLeLog_45 : Real.log (Q : ℝ) ≤ Real.log K₀ := Real.log_le_log hQPos (by exact_mod_cast R.hQBound)
  have hbrImpl := hx3 subalgebraInProof.x hSubalgebraEqLeTrans_10 (Real.log R.q₀) (Real.log R.Z) subalgebraInProof.mvPolynomialInProof_5 (Real.log Q) hLqNonneg hLogEqBy_154 hLogEqLogNonneg_36 hLogEqBy_171
    (Nat.cast_nonneg _) hSubalgebraEqBy_15 hLogEqLogNatCastNonneg_11 hLogEqLogLeLog_45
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
  have hSubalgebraEqCardSubalgebra : radius (R.subalgebraInProof_13 X Xb) ^ 2 = R.cardSubalgebra := by
    unfold SubalgebraGamPrimitiveElementData.subalgebraInProof_13
    rw [radius_sq_entropyFiltration_eq_entropy hSuppLogBound.1, logIdentity_4 hSuppLogBound]
    unfold SubalgebraGamPrimitiveElementData.cardSubalgebra
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have hSubgroupIdentity_2 : R.cardSubalgebra ≤ subalgebraInProof.I * (subalgebraInProof.x ^ 2 * S) := by
    unfold SubalgebraGamPrimitiveElementData.cardSubalgebra
    rw [hDBound]
    have h1 := mul_le_mul_of_nonneg_left logInProof_150 (mul_nonneg hP0 hd0Impl)
    have h0 := mul_nonneg hI0 (mul_nonneg hd0Impl (by positivity : (0 : ℝ) ≤ 2 * subalgebraInProof.x ^ 2))
    linarith
  have analyticAtInProof_74 : radius (R.subalgebraInProof_13 X Xb) ≤ Real.sqrt subalgebraInProof.I * (subalgebraInProof.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (valueNonneg (R.subalgebraInProof_13 X Xb))]
    exact SumMapLeLogIffExpLeTheory.sqrtBound_8 hI0 hx0.le (by rw [hSubalgebraEqCardSubalgebra]; exact hSubgroupIdentity_2)
  have hfunImpl : IsDeterminedBy (fun o => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o)),
      fun k => R.submoduleExpIdentity_16 X Xb k o)) (fun o => ((fun k => X k o), fun b => Xb b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have eqnsInProof_3 : ∀ b, Xb b ω = Xb b ω' := fun b => congrFun h2 b
    simp only [SubalgebraGamPrimitiveElementData.submoduleExpIdentity_16, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleSubfieldZMod, ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, hX, eqnsInProof_3]
  have hL2 : Loc (fun o => ((fun b => expIdentity_2 (subalgebraInProof.w.linearIndependentMemSubmodule 1) (Q ^ R.r') (subalgebraInProof.w.submoduleInProof_5 1 (Xb b) o)),
      fun k => R.submoduleExpIdentity_16 X Xb k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => hfunImpl ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.cardCharZero → expIdentity subalgebraInProof.w.D subalgebraInProof.q) × (Fin subalgebraInProof.I → expIdentity subalgebraInProof.w.D R.q'))) =
      Fintype.card R.cardCharZero * (Fintype.card subalgebraInProof.w.D * Real.log subalgebraInProof.q) +
        subalgebraInProof.I * (Fintype.card subalgebraInProof.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have hSubalgebraEqBy_13 : radius (R.NumberFieldLamCondition X Xb) ^ 2 ≤ subalgebraInProof.I * (subalgebraInProof.x ^ 2 * S) := by
    unfold SubalgebraGamPrimitiveElementData.NumberFieldLamCondition
    rw [radius_sq_entropyFiltration_eq_entropy hL2]
    refine le_trans (logIdentityCardBoundLe hUp.1 hfunImpl) ?_
    rw [logIdentity_4 hUp, hcard, hDBound]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left logInProof_150 hd0Impl) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLogEqLogLeLog_16.trans logInProof_150) hd0Impl) hI0
    linarith only [e1, e2, hbig]
  have hMap_2 : radius (R.NumberFieldLamCondition X Xb) ≤ Real.sqrt subalgebraInProof.I * (subalgebraInProof.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (valueNonneg (R.NumberFieldLamCondition X Xb))]
    exact SumMapLeLogIffExpLeTheory.sqrtBound_8 hI0 hx0.le hSubalgebraEqBy_13
  have hwt : ∀ p : valuationSubringInProof L, 0 ≤ subalgebraInProof.w.logCard p := fun p => by
    simp only [Ext.logCard]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hPle : ∀ p ∈ R.logLeFinrank, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.hQBound; omega
  have hmn : subalgebraInProof.mvPolynomialInProof_5 ≤ R.sc'.n := by rw [R.n'_eq]; unfold QuantitativeNeZeroStartScData.mvPolynomialInProof_5; exact Nat.ceil_mono hSubalgebraEqBy_8
  obtain ⟨mvPowerSeries, hInsertNotMem⟩ : ∃ mvPowerSeries : ℝ, mvPowerSeries = Real.sqrt (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.Z + 1) := ⟨_, rfl⟩
  have hLogEqAddNonneg : 0 ≤ d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg hd0Impl (Nat.cast_nonneg subalgebraInProof.mvPolynomialInProof_5)) hLogEqLogNonneg_36) zero_le_one
  have hptImpl : ∀ p ∈ R.logLeFinrank, radius (R.submoduleEqv p.1 p.2 (v p) X Xb) ≤
      subalgebraInProof.bMembership p.1 * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S)) := by
    intro p hp
    have ncardInProof_6 : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).mBound
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [ncardInProof_6]
    have hbEq : 0 < subalgebraInProof.bMembership p.1 := by
      unfold QuantitativeNeZeroStartScData.bMembership; exact div_pos (mul_pos (by linarith only [hSubalgebraIdentity_20]) ha0) hP0
    have epInProof_3 := R.hZBound_2 p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [hZBound_4] : (1 : ℝ) ≤ R.Z) (by omega : gamPrimitiveElementConstant_8 ≠ 0)) epInProof_3.2.1
    have hSStrictBound : (R.L' p).g.β ≤ subalgebraInProof.bMembership p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.hEqInProof_5, R.β_eq]
      unfold QuantitativeNeZeroStartScData.bMembership QuantitativeNeZeroStartScData.a₀
      have realInProof_31 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast hPle p hp
        exact le_trans this (pow_le_pow_right₀ hLtOfLtOfLeIdentity_7 (by norm_num))
      have hhx : 0 < subalgebraInProof.h * subalgebraInProof.x := mul_pos hh hx0
      calc subalgebraInProof.h * subalgebraInProof.x / (R.q₀ : ℝ) ^ 3 ≤ subalgebraInProof.h * subalgebraInProof.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 realInProof_31
        _ ≤ subalgebraInProof.mvPolynomialInProof_5 * (subalgebraInProof.h * subalgebraInProof.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le hSubalgebraIdentity_20) hP0.le
    have addBoundCls : ∀ b, lamInProof subalgebraInProof.w R.sc' R.matrixInProof_11 R.B' subalgebraInProof.mvPolynomialInProof_5 ((R.L' p).coneAckMembershipNe (v p b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := hvImpl p b
      exact ⟨hSubalgebraEqUnfold_2, hmn, (R.L' p).g, (R.L' p).logBound, (R.L' p).hMulLeB, hon⟩
    have hb : ∀ b, radius ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) ^ 2 ≤
        subalgebraInProof.bMembership p.1 ^ 2 * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := hvImpl p b
      have := SumMapLeLogIffExpLeTheory.powLeCard_6 (R.L' p) R.hMatrixBound_6 hZT hbEq hon hSubalgebraEqUnfold_2 hmn hAv hSStrictBound hHcardHstalk (hCardNeZero_2 b)
      rw [hd]; exact this
    have hy : ∀ b, IsPolarToInvariants ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) := fun b =>
      (R.ℛ.topInProof_2 (Xb b) (addBoundCls b) hHcardHstalk (hCardNeZero_2 b)).smul _
    have hf : ∀ b, IsFixedByStabilizer (Xb b) ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) := fun b =>
      SumMapLeLogIffExpLeTheory.submoduleMatrix_7 subalgebraInProof.w (R.ℛ.fix (Xb b) (addBoundCls b) hHcardHstalk (hCardNeZero_2 b)) _
    have prodMulDistribHprod := SumMapLeLogIffExpLeTheory.spanEqSum_2 subalgebraInProof.w (X := Xb) hUbImpl
      (fun b => (R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) hy hf
    have hSpanBound : radius (boxSum Finset.univ fun b => (R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) ≤
        subalgebraInProof.bMembership p.1 * (Real.sqrt subalgebraInProof.I * mvPowerSeries) := by
      apply SumMapLeLogIffExpLeTheory.uLeV_4
        (mul_nonneg hbEq.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [hInsertNotMem]; exact Real.sqrt_nonneg _)))
      rw [prodMulDistribHprod]
      calc ∑ b, radius ((R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) ^ 2
          ≤ ∑ _b : Fin subalgebraInProof.I, subalgebraInProof.bMembership p.1 ^ 2 * (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (subalgebraInProof.bMembership p.1 * (Real.sqrt subalgebraInProof.I * mvPowerSeries)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, hInsertNotMem, Real.sq_sqrt hLogEqAddNonneg]
            ring
    calc radius (R.submoduleEqv p.1 p.2 (v p) X Xb)
        ≤ radius (boxSum Finset.univ fun b => (R.L' p).A • R.ℛ.fractionRingAlgebraMap ((R.L' p).coneAckMembershipNe (v p b)) R.q' (Xb b)) +
            radius ((subalgebraInProof.bMembership p.1).toNNReal • R.subalgebraInProof_13 X Xb) := SumMapLeLogIffExpLeTheory.spanLeCard _ _
      _ ≤ subalgebraInProof.bMembership p.1 * (Real.sqrt subalgebraInProof.I * mvPowerSeries) + subalgebraInProof.bMembership p.1 * (Real.sqrt subalgebraInProof.I * (subalgebraInProof.x * Real.sqrt S)) := by
            rw [valuationIdentity_3, Real.coe_toNNReal _ hbEq.le]
            exact add_le_add hSpanBound (mul_le_mul_of_nonneg_left analyticAtInProof_74 hbEq.le)
      _ = subalgebraInProof.bMembership p.1 * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S)) := by ring
  have hExpBound_14 : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 / ((p.1.1.P : ℕ) : ℝ) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) := by
    have h := SumMapLeLogIffExpLeTheory.logCardLeLog subalgebraInProof.w (R.q₀ ^ 2) (R.logLeFinrank.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact hPle p' hp')
    rw [Finset.sum_map] at h
    have hl : Real.log (((R.q₀ ^ 2 : ℕ) : ℕ) : ℝ) = 2 * Real.log R.q₀ := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hl] at h
    exact h
  have hSubalgebraEqLog : ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 ≤ Real.log (Q : ℝ) := by
    have h := SumMapLeLogIffExpLeTheory.logCardLeLog_2 subalgebraInProof.w Q (R.suppInProof_2.map (Function.Embedding.subtype _))
      (by
        intro p hp
        obtain ⟨p', hp', rfl⟩ := Finset.mem_map.1 hp
        exact (Finset.mem_filter.1 hp').2)
    rw [Finset.sum_map] at h
    exact h
  have hK0 : 0 ≤ subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (by rw [hInsertNotMem]; exact Real.sqrt_nonneg _) (mul_nonneg hx0.le (Real.sqrt_nonneg _))))
  have hcnt : ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) ≤
      2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
        (subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S))) :=
    calc ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb)
        ≤ ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 / ((p.1.1.P : ℕ) : ℝ) *
            (subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S))) :=
          Finset.sum_le_sum fun p hp => by
            have h1 := mul_le_mul_of_nonneg_left (hptImpl p hp) (hwt p.1)
            unfold QuantitativeNeZeroStartScData.bMembership at h1
            calc _ ≤ _ := h1
              _ = _ := by ring
      _ = (∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 / ((p.1.1.P : ℕ) : ℝ)) *
            (subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S))) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hExpBound_14 hK0
  have hQMembership : 0 ≤ subalgebraInProof.spanInsert_2 := by unfold QuantitativeNeZeroStartScData.spanInsert_2; exact mul_nonneg (by positivity) ha0.le
  have hQ : ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb) ≤
      Real.log (Q : ℝ) * (subalgebraInProof.spanInsert_2 * (Real.sqrt subalgebraInProof.I * (subalgebraInProof.x * Real.sqrt S))) := by
    rw [← Finset.sum_mul]
    have hu : radius (R.subalgebraInProof_21 X Xb) ≤ subalgebraInProof.spanInsert_2 * (Real.sqrt subalgebraInProof.I * (subalgebraInProof.x * Real.sqrt S)) := by
      unfold SubalgebraGamPrimitiveElementData.subalgebraInProof_21
      rw [valuationIdentity_3, Real.coe_toNNReal _ hQMembership]
      exact mul_le_mul_of_nonneg_left hMap_2 hQMembership
    exact mul_le_mul hSubalgebraEqLog hu (valueNonneg _) hLogEqLogNatCastNonneg_11
  have hI' : 0 ≤ subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
  calc ∑ p ∈ R.logLeFinrank, subalgebraInProof.w.logCard p.1 * radius (R.submoduleEqv p.1 p.2 (v p) X Xb) +
        ∑ p ∈ R.suppInProof_2, subalgebraInProof.w.logCard p.1 * radius (R.subalgebraInProof_21 X Xb)
      ≤ 2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀) *
          (subalgebraInProof.mvPolynomialInProof_5 * subalgebraInProof.a₀ * (Real.sqrt subalgebraInProof.I * (mvPowerSeries + subalgebraInProof.x * Real.sqrt S))) +
        Real.log (Q : ℝ) * (subalgebraInProof.spanInsert_2 * (Real.sqrt subalgebraInProof.I * (subalgebraInProof.x * Real.sqrt S))) := add_le_add hcnt hQ
    _ = subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I *
          ((subalgebraInProof.mvPolynomialInProof_5 : ℝ) * (2 * Real.log R.q₀ * (1 + 2 * Real.log R.q₀)) *
              (Real.sqrt (d * subalgebraInProof.mvPolynomialInProof_5 * Real.log R.Z + 1) +
                subalgebraInProof.x * Real.sqrt (2 * d * (subalgebraInProof.x + 3 * Real.log R.q₀ + 1))) +
            Real.log (Q : ℝ) * (2 * subalgebraInProof.x ^ 2) * (subalgebraInProof.x * Real.sqrt (2 * d * (subalgebraInProof.x + 3 * Real.log R.q₀ + 1)))) := by
        rw [← hS, ← hInsertNotMem]; unfold QuantitativeNeZeroStartScData.spanInsert_2; ring
    _ ≤ subalgebraInProof.a₀ * Real.sqrt subalgebraInProof.I * subalgebraInProof.x ^ 5 := mul_le_mul_of_nonneg_left hbrImpl hI'
    _ = subalgebraInProof.a₀ * subalgebraInProof.x ^ 5 * Real.sqrt subalgebraInProof.I := by ring

end ArtinLSeries
