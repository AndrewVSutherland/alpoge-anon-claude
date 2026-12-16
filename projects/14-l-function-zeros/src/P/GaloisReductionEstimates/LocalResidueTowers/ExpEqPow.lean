module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LogToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.FinrankBoundGt

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.ExpLogEqAbsHmmTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expBound_249 {x B : ℝ} (h : Real.log x ≤ B) : |x| ≤ Real.exp B := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using (Real.exp_pos B).le
  · rw [← Real.exp_log_eq_abs hx]
    exact Real.exp_le_exp.mpr h

theorem qLeAdd_3 (q d : ℕ) (hd : 0 < d) : q ≤ d * (q / d + 1) ∧ d * (q / d + 1) ≤ q + d := by
  have h1 := Nat.div_add_mod q d
  have h2 := Nat.mod_lt q hd
  rw [mul_add, mul_one]
  generalize d * (q / d) = t at h1 ⊢
  generalize q % d = s at h1 h2
  omega

theorem powPos_2 (u Ω P : ℕ) (hP : 1 < P) (mvPowerSeriesPderiv : 1 ≤ Ω) (hUBound_7 : Ω ≤ u) :
    ∃ a : ℕ, u ≤ Ω * P ^ a ∧ Ω * P ^ a ≤ P * u := by
  have hex : ∃ a : ℕ, u ≤ Ω * P ^ a :=
    ⟨u, (Nat.lt_pow_self hP : u < P ^ u).le.trans (le_mul_of_one_le_left (Nat.zero_le _) mvPowerSeriesPderiv)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero, mul_one]
    exact hUBound_7.trans (le_mul_of_one_le_left (Nat.zero_le _) hP.le)
  · have hminImpl : ¬ u ≤ Ω * P ^ (Nat.find hex - 1) := Nat.find_min hex (by omega)
    have hs : Nat.find hex = Nat.find hex - 1 + 1 := by omega
    rw [hs, pow_succ, ← mul_assoc, mul_comm P u]
    exact Nat.mul_le_mul_right P (not_le.mp hminImpl).le

set_option maxHeartbeats 800000 in
theorem expEqPow_6 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m m' r q : ℕ), 1 ≤ m → m ≤ m' → 1 ≤ r → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n →
      IntegralIdentityLogCondition E.w E.sc m q → E.NumberFieldCloseLogHeightSetupData m r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) →
      ∃ S : LogCondition_3, S.P = E.P ∧ S.υ = E.υ ∧ S.r = r ∧ q ≤ S.Ω ∧ (S.Ω : ℝ) - q ≤ (E.P : ℝ) ^ r ∧
        IntegralIdentityLogCondition E.w E.sc m (S.N 0) ∧ IntegralIdentityLogCondition E.w E.sc m S.Ω ∧ (∀ j ≤ r, IntegralIdentityLogCondition E.w E.sc m' (S.N j)) ∧
        IntegralIdentityLogCondition E.w E.sc m' S.ForAllDataFrameCondition ∧ (∀ j ≤ r, E.NumberFieldCloseLogHeightSetupData m r (S.N j)) ∧ E.NumberFieldCloseLogHeightSetupData m r S.Ω ∧ E.Υ * S.ForAllDataFrameCondition ≤ S.N r ∧
        E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ S.ForAllDataFrameCondition ∧ E.Υ * S.Ω ≤ S.ForAllDataFrameCondition ∧ S.N 0 * E.Υ ≤ E.top ∧
        (S.Ω : ℝ) * E.Υ ≤ 2 * Real.exp (E.Z ^ 2) := by
  refine ⟨7, ?_⟩
  intro E hE m m' r q hm hmm' hr hIsLittleOLogRpowAtTop realInProof_34 hmn hAdm hPosIdentity hqX
  obtain ⟨hS1, hS2, -⟩ := hPosIdentity
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hPosOfMulPosRightIdentity : 0 < E.P := by omega
  have hP1 : 1 < E.P := by omega
  have hFind_5 : (5 : ℝ) ≤ E.P := by exact_mod_cast ncardInProof_6
  have hFind_3 : (1 : ℝ) < E.P := by linarith
  have hPowEqPowPos_19 : (0 : ℝ) < E.P := by linarith
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) ≤ E.Z := by linarith
  have hZZ : 2 * E.Z ≤ E.Z ^ 2 := by nlinarith
  have hPowEqPowPos_13 : 0 < E.Υ := pow_pos hPosOfMulPosRightIdentity _
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := hPowEqPowPos_13
  have hPowEqLocalResolutionData : (E.Υ : ℝ) = (E.P : ℝ) ^ E.υ := by simp [LocalResolutionData.Υ]
  have hFind_6 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast hOneLeIffNeZeroIdentity
  have hPowEqOneLePow_43 : 1 ≤ E.P ^ r := Nat.one_le_pow _ _ hPosOfMulPosRightIdentity
  have hPowEqLeTrans_68 : E.P ^ r ≤ q := le_trans (le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hPowEqPowPos_13)) hS2
  have hq1Impl : 1 ≤ q := hPowEqOneLePow_43.trans hPowEqLeTrans_68
  set K : ℕ := ⌈E.Z ^ 2⌉₊ with hLogIdentity_4
  have boundedDegree_145 : E.Z ^ 2 ≤ K := Nat.le_ceil _
  have hKr : (K : ℝ) ≤ E.Z ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hsZ : Real.sqrt E.Z ≤ E.Z := by
    calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = E.Z := Real.sqrt_sq hZ0
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hB : Real.exp (E.Z ^ 2) ≤ (E.P : ℝ) ^ K := by
    calc Real.exp (E.Z ^ 2) ≤ Real.exp (K : ℝ) := Real.exp_le_exp.mpr boundedDegree_145
      _ = Real.exp 1 ^ K := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (E.P : ℝ) ^ K :=
        pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) K
  have coeffInProof_55 : (q : ℝ) ≤ Real.exp (E.Z ^ 2) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg q) hFind_6).trans hqX
  have hIrreducibleIdentity : q ≤ E.P ^ K := by
    have h : (q : ℝ) ≤ (E.P : ℝ) ^ K := coeffInProof_55.trans hB
    exact_mod_cast h
  have hSubmoduleDepMembership : |E.sc.Y| ^ m' ≤ Real.exp (E.Z ^ 2) := by
    calc |E.sc.Y| ^ m' ≤ Real.exp (Real.sqrt E.Z) ^ m' :=
          pow_le_pow_left₀ (abs_nonneg _) (expBound_249 E.hLogLeSqrt) _
      _ = Real.exp (m' * Real.sqrt E.Z) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by
          rw [sq]; exact mul_le_mul realInProof_34 hsZ hs0 hZ0)
  have hlo : |E.sc.lo| ≤ Real.exp (Real.sqrt E.Z) := expBound_249 E.hLogLeSqrt_2
  have hArithmeticIdentity : E.υ ≤ K + 1 := by
    have hLogEqBy_2 : E.sc.lo ^ 2 ≤ Real.exp (E.Z ^ 2) := by
      calc E.sc.lo ^ 2 = |E.sc.lo| * |E.sc.lo| := by rw [← sq_abs, sq]
        _ ≤ Real.exp (Real.sqrt E.Z) * Real.exp (Real.sqrt E.Z) :=
          mul_le_mul hlo hlo (abs_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (Real.sqrt E.Z + Real.sqrt E.Z) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (E.Z ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h1 : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) ^ (K + 1) := by
      calc (E.P : ℝ) ^ E.υ ≤ E.P * E.sc.lo ^ 2 := E.hPowBound_21
        _ ≤ E.P * (E.P : ℝ) ^ K := by gcongr; exact hLogEqBy_2.trans hB
        _ = (E.P : ℝ) ^ (K + 1) := by ring
    exact (pow_le_pow_iff_right₀ hFind_3).mp h1
  have hNormLeK : r ≤ K := by
    have h : (r : ℝ) ≤ K := by
      have : (r : ℝ) ≤ m' := by exact_mod_cast hIsLittleOLogRpowAtTop
      linarith
    exact_mod_cast h
  have hLeSelfPowIdentity : |E.sc.lo| ≤ E.Υ := by
    have h2 : E.sc.lo ^ 2 ≤ E.Υ := by rw [hPowEqLocalResolutionData]; exact E.hPowBound_9
    rcases le_or_gt |E.sc.lo| 1 with h | h
    · linarith
    · calc |E.sc.lo| ≤ |E.sc.lo| ^ 2 := le_self_pow₀ h.le two_ne_zero
        _ = E.sc.lo ^ 2 := sq_abs _
        _ ≤ E.Υ := h2
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = q / E.P ^ r + 1 := ⟨_, rfl⟩
  have hPosIffNeZeroIdentity : 0 < w := by rw [hw]; exact Nat.succ_pos _
  obtain ⟨hQEqMul, hAevalIdentity_12⟩ := qLeAdd_3 q (E.P ^ r) (by omega)
  rw [← hw] at hQEqMul hAevalIdentity_12
  obtain ⟨Ω, mvPowerSeriesPderiv⟩ : ∃ Ω : ℕ, Ω = E.P ^ r * w := ⟨_, rfl⟩
  rw [← mvPowerSeriesPderiv] at hQEqMul hAevalIdentity_12
  have hMulIdentity_293 : Ω ≤ 2 * q := by omega
  have hOneBound_33 : 1 ≤ Ω := hq1Impl.trans hQEqMul
  have hPowEqBy_367 : Ω ≤ E.P ^ (K + 1) := by
    calc Ω ≤ 2 * q := hMulIdentity_293
      _ ≤ E.P * E.P ^ K := Nat.mul_le_mul (by omega) hIrreducibleIdentity
      _ = E.P ^ (K + 1) := by ring
  have hPowEqPowLePowRight_136 : E.Υ ≤ E.P ^ (K + 1) := Nat.pow_le_pow_right hPosOfMulPosRightIdentity hArithmeticIdentity
  obtain ⟨ForAllDataFrameCondition, hNUImpl⟩ : ∃ ForAllDataFrameCondition : ℕ,
      ForAllDataFrameCondition = ⌈max (|E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) ((E.Υ : ℝ) * Ω)⌉₊ := ⟨_, rfl⟩
  have hPowIdentity_926 : |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 ≤ ForAllDataFrameCondition :=
    hNUImpl ▸ (le_max_left _ _).trans (Nat.le_ceil _)
  have hMulEqLeMaxRight_4 : (E.Υ : ℝ) * Ω ≤ ForAllDataFrameCondition := hNUImpl ▸ (le_max_right _ _).trans (Nat.le_ceil _)
  have hMulIdentity_265 : E.Υ * Ω ≤ ForAllDataFrameCondition := by exact_mod_cast hMulEqLeMaxRight_4
  have hIdealEqBy_6 : 1 ≤ ForAllDataFrameCondition := le_trans (Nat.mul_le_mul hOneLeIffNeZeroIdentity hOneBound_33) hMulIdentity_265
  have hPowEqBy_383 : ForAllDataFrameCondition ≤ E.P ^ (4 * K + 2) := by
    rw [hNUImpl, Nat.ceil_le]
    have hPowEqPowLePowRight_175 : (E.P : ℝ) ^ r ≤ (E.P : ℝ) ^ K := pow_le_pow_right₀ hFind_3.le hNormLeK
    have hPowIdentity_517 : (E.Υ : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast hPowEqPowLePowRight_136
    have hPowIdentity_784 : (Ω : ℝ) ≤ (E.P : ℝ) ^ (K + 1) := by exact_mod_cast hPowEqBy_367
    push_cast
    apply max_le
    · calc |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
          ≤ (E.P : ℝ) ^ K * (E.P : ℝ) ^ K * ((E.P : ℝ) ^ (K + 1)) ^ 2 := by
            gcongr
            exact hSubmoduleDepMembership.trans hB
        _ = (E.P : ℝ) ^ (4 * K + 2) := by ring
    · calc (E.Υ : ℝ) * Ω ≤ (E.P : ℝ) ^ (K + 1) * (E.P : ℝ) ^ (K + 1) := by gcongr
        _ = (E.P : ℝ) ^ (2 * K + 2) := by ring
        _ ≤ (E.P : ℝ) ^ (4 * K + 2) := pow_le_pow_right₀ hFind_3.le (by omega)
  obtain ⟨a, hPowPos_11, hPowPos_6⟩ := powPos_2 (E.Υ * ForAllDataFrameCondition) Ω E.P hP1 hOneBound_33
    ((le_mul_of_one_le_left (Nat.zero_le _) hOneLeIffNeZeroIdentity).trans (hMulIdentity_265.trans (le_mul_of_one_le_left (Nat.zero_le _) hOneLeIffNeZeroIdentity)))
  let S : LogCondition_3 := ⟨E.P, w, E.υ, a, r, ForAllDataFrameCondition, by omega, hPosIffNeZeroIdentity, hr, hIdealEqBy_6⟩
  have hBaseEqHCsubN : S.Ω = Ω := by rw [mvPowerSeriesPderiv]; rfl
  have hCsubN : ∀ j, S.N j = Ω * E.P ^ (a + (r - j) * (E.υ + 1)) := fun j => by rw [← hBaseEqHCsubN]; rfl
  have hFind_7 : S.ForAllDataFrameCondition = ForAllDataFrameCondition := rfl
  have hSubgroupBound : K ^ 2 + 8 * K + 5 ≤ ⌈E.Z ^ 5⌉₊ := by
    have h : ((K ^ 2 + 8 * K + 5 : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      have h1 : (K : ℝ) ^ 2 ≤ (E.Z ^ 2 + 1) ^ 2 := pow_le_pow_left₀ hK0 hKr 2
      have hy : (1 : ℝ) ≤ E.Z ^ 2 := by linarith
      have hyyImpl : E.Z ^ 2 ≤ (E.Z ^ 2) ^ 2 := le_self_pow₀ hy two_ne_zero
      have h5 : (E.Z ^ 2) ^ 2 * 100 ≤ E.Z ^ 5 := by
        have : E.Z ^ 5 = (E.Z ^ 2) ^ 2 * E.Z := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hZImpl (by positivity)
      linarith
    exact_mod_cast h.trans (Nat.le_ceil _)
  have hTopEqBy_7 : S.N 0 * E.Υ ≤ E.top := by
    have hexpImpl : r * (E.υ + 1) ≤ K * (K + 2) := Nat.mul_le_mul hNormLeK (by omega)
    rw [hCsubN]
    calc Ω * E.P ^ (a + (r - 0) * (E.υ + 1)) * E.Υ
        = Ω * E.P ^ a * E.P ^ (r * (E.υ + 1)) * E.Υ := by rw [Nat.sub_zero, pow_add]; ring
      _ ≤ E.P * (E.Υ * ForAllDataFrameCondition) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hPowPos_6 (Nat.pow_le_pow_right hPosOfMulPosRightIdentity hexpImpl)) hPowEqPowLePowRight_136
      _ ≤ E.P * (E.P ^ (K + 1) * E.P ^ (4 * K + 2)) * E.P ^ (K * (K + 2)) * E.P ^ (K + 1) := by
          gcongr
      _ = E.P ^ (K ^ 2 + 8 * K + 5) := by ring
      _ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := Nat.pow_le_pow_right hPosOfMulPosRightIdentity hSubgroupBound
  have hFind : ∀ j, S.N j ≤ S.N 0 := fun j => by
    rw [hCsubN, hCsubN]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right hPosOfMulPosRightIdentity
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have hFind_9 : ∀ j, S.N r ≤ S.N j := fun j => by
    rw [hCsubN, hCsubN]
    exact Nat.mul_le_mul_left Ω (Nat.pow_le_pow_right hPosOfMulPosRightIdentity
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) a))
  have hFind_2 : ∀ j, Ω ≤ S.N j := fun j => by
    rw [hCsubN]; exact le_mul_of_one_le_right (Nat.zero_le _) (Nat.one_le_pow _ _ hPosOfMulPosRightIdentity)
  have hTopEqLeMulOfOneLeRight : S.N 0 ≤ E.top := (le_mul_of_one_le_right (Nat.zero_le _) hOneLeIffNeZeroIdentity).trans hTopEqBy_7
  have hLogBound : E.Υ * ForAllDataFrameCondition ≤ S.N r := by
    rw [hCsubN, Nat.sub_self, zero_mul, add_zero]; exact hPowPos_11
  have differentiableOnEqExp : ∀ N : ℕ, 1 ≤ N → N ≤ E.top → (Fintype.card E.w.D : ℝ) * Real.log N ≤ E.sc.T := by
    intro N hN1 hNt
    have hLeTransIdentity_12 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hPowEqBy_771 : (N : ℝ) ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
      have : N ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := hNt
      exact_mod_cast this
    have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have hLogLeS : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hPowEqPowPos_19 _) E.pow_le
    have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hLogEqLogNonneg_34 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log E.P :=
      mul_nonneg hd0Impl (Real.log_nonneg hFind_3.le)
    have hu : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ (by linarith)
    calc (Fintype.card E.w.D : ℝ) * Real.log N
        ≤ (Fintype.card E.w.D : ℝ) * Real.log ((E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hPowEqBy_771) hd0Impl
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by
          rw [Real.log_pow]; ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le (hLogLeS.trans hCardEqBy_3) hLogEqLogNonneg_34 (by positivity)
      _ ≤ E.Z ^ 7 := by
          linarith [mul_nonneg (mul_nonneg hZ0 (by linarith : (0 : ℝ) ≤ E.Z ^ 5)) (by linarith : (0 : ℝ) ≤ E.Z - 2),
            le_mul_of_one_le_right hZ0 hu]
      _ ≤ E.sc.T := hE.2.1
  have hTopIdentity_31 : ForAllDataFrameCondition ≤ E.top :=
    (le_mul_of_one_le_left (Nat.zero_le _) hOneLeIffNeZeroIdentity).trans (hLogBound.trans ((hFind_9 0).trans hTopEqLeMulOfOneLeRight))
  have hPowEqLeMulOfOneLeRight : E.sc.Y ^ m' * E.sc.lo ≤ ForAllDataFrameCondition := by
    have hY0Impl : 0 ≤ |E.sc.Y| ^ m' := pow_nonneg (abs_nonneg _) _
    have hPowEqOneLeMulOfOneLeOfOneLe_5 : (1 : ℝ) ≤ (E.P : ℝ) ^ r * E.Υ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hFind_3.le) hFind_6
    calc E.sc.Y ^ m' * E.sc.lo ≤ |E.sc.Y ^ m' * E.sc.lo| := le_abs_self _
      _ = |E.sc.Y| ^ m' * |E.sc.lo| := by rw [abs_mul, abs_pow]
      _ ≤ |E.sc.Y| ^ m' * E.Υ := mul_le_mul_of_nonneg_left hLeSelfPowIdentity hY0Impl
      _ ≤ |E.sc.Y| ^ m' * E.Υ * ((E.P : ℝ) ^ r * E.Υ) :=
          le_mul_of_one_le_right (mul_nonneg hY0Impl (by positivity)) hPowEqOneLeMulOfOneLeOfOneLe_5
      _ = |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 := by ring
      _ ≤ ForAllDataFrameCondition := hPowIdentity_926
  have hFind_8 : ∀ N : ℕ, q ≤ N → N ≤ S.N 0 → E.NumberFieldCloseLogHeightSetupData m r N := fun N h1 h2 =>
    And.intro (hS1.trans (by exact_mod_cast h1)) (And.intro (hS2.trans h1)
      (Or.inl ((Nat.mul_le_mul_right _ h2).trans hTopEqBy_7)))
  refine ⟨S, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTopEqBy_7, ?_⟩
  · rw [hBaseEqHCsubN]; exact hQEqMul
  · rw [hBaseEqHCsubN]
    have : (Ω : ℝ) ≤ q + (E.P ^ r : ℕ) := by exact_mod_cast hAevalIdentity_12
    push_cast at this
    linarith
  · exact And.intro (hAdm.1.trans (by exact_mod_cast hQEqMul.trans (hFind_2 0)))
      (differentiableOnEqExp _ (hq1Impl.trans (hQEqMul.trans (hFind_2 0))) hTopEqLeMulOfOneLeRight)
  · rw [hBaseEqHCsubN]
    exact And.intro (hAdm.1.trans (by exact_mod_cast hQEqMul))
      (differentiableOnEqExp _ hOneBound_33 ((hFind_2 0).trans hTopEqLeMulOfOneLeRight))
  · intro j _
    have hFind_4 : ForAllDataFrameCondition ≤ S.N j :=
      (le_mul_of_one_le_left (Nat.zero_le _) hOneLeIffNeZeroIdentity).trans (hLogBound.trans (hFind_9 j))
    exact And.intro (hPowEqLeMulOfOneLeRight.trans (by exact_mod_cast hFind_4))
      (differentiableOnEqExp _ (hOneBound_33.trans (hFind_2 j)) ((hFind j).trans hTopEqLeMulOfOneLeRight))
  · rw [hFind_7]
    exact And.intro hPowEqLeMulOfOneLeRight (differentiableOnEqExp _ hIdealEqBy_6 hTopIdentity_31)
  · intro j _
    exact hFind_8 _ (hQEqMul.trans (hFind_2 j)) (hFind j)
  · rw [hBaseEqHCsubN]
    exact hFind_8 _ hQEqMul (hFind_2 0)
  · rw [hFind_7]; exact hLogBound
  · rw [hFind_7]
    have hY : E.sc.Y ^ m' ≤ |E.sc.Y| ^ m' := (le_abs_self _).trans (abs_pow _ _).le
    calc E.sc.Y ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2
        ≤ |E.sc.Y| ^ m' * (E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (by positivity)) (by positivity)
      _ ≤ (ForAllDataFrameCondition : ℝ) := hPowIdentity_926
  · rw [hFind_7, hBaseEqHCsubN]; exact hMulIdentity_265
  · rw [hBaseEqHCsubN]
    have h2 : (Ω : ℝ) ≤ 2 * q := by exact_mod_cast hMulIdentity_293
    calc (Ω : ℝ) * E.Υ ≤ 2 * q * E.Υ := by gcongr
      _ = 2 * ((q : ℝ) * E.Υ) := by ring
      _ ≤ 2 * Real.exp (E.Z ^ 2) := by linarith

end ArtinLSeries.LocalResolutionData.ExpLogEqAbsHmmTheory

end
