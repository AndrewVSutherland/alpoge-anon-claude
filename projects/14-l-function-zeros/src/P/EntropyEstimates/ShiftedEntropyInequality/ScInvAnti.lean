module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ShiftedEntropyInequality.NeZeroLeLog
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

def iocExp (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + hMap : ℕ) : ℝ) * g.η))

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} in
def famInProof_10 {sc' : UltrafilterTendstoAtTopRepData} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) a) : FamImpl w (AffineHeightSubfieldCondition (κ := κ) Q') :=
  FamilyOperations.univCard (5 * m) (famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v)

private theorem mulLeMulOfNonnegLeftCastNonneg_2 {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.ValFrameCondition Y ζ) (hζ : ζ ≤ ζ') : ω.ValFrameCondition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem oneLePowCoefficientNorm_2 {c k j : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {T : ℝ} (hW : SubringOrderExponentTestData c sc g T) (coefficientNormInProof : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : SubringOrderExponentTestData j sc g (T ^ k) := by
  obtain ⟨hK, expInProof_150, hPowBound_72, hlo, hΛ, hScInProof_43, consValFinOne, hOneIdentity_12⟩ := hW
  have hAddBound_15 : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hTT : T ≤ T ^ k := le_self_pow₀ coefficientNormInProof (by omega)
  have hpowImpl : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ coefficientNormInProof hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ hBaseIdentity_4 hkj
  refine ⟨hK.trans hTT, expInProof_150.trans hTT, hpowImpl.trans hPowBound_72, hb.trans hlo, hb.trans hΛ, hScInProof_43,
    mulLeMulOfNonnegLeftCastNonneg_2 consValFinOne (inv_anti₀ (by positivity) hpowImpl), hOneIdentity_12⟩

private theorem logLeX_4 {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def existsTop (sc : UltrafilterTendstoAtTopRepData) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData :=
  { sc with
    n := m
    nBound := h1
    hLogLeT := logLeX_4 hm (by linarith [sc.tEqLeSelfPowLe]) sc.hLogLeT
    e := (sc.T ^ k)⁻¹
    valuePos := inv_pos.2 (pow_pos (by linarith [sc.tEqLeSelfPowLe]) k)
    addLeLog := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.tEqLeSelfPowLe]) (le_self_pow₀ (by linarith [sc.tEqLeSelfPowLe]) (by omega))
    hPowBound_2 := hτ
    hPowBound := hΛ }

private theorem existsTop_4 {c j k m : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : padicAlgCl c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (hKBound_7 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : padicAlgCl j (existsTop sc m k h1 hm hk hτ hΛ) g := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  obtain ⟨hExpBound_10, logInProof_151, -⟩ := h.subfieldIdentity_2
  obtain ⟨⟨⟨-, hArithmeticActionMemSubmodule⟩, hW⟩, hbig, invAnti, -⟩ := h
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have logInProof_149 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hjk)
  have hLogEqRpowNonneg : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := logLeX_4 hm (Real.rpow_nonneg hT0Impl.le _) logInProof_151
  have hE2Nonneg : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof hKBound_7)
  exact ⟨⟨⟨he, hArithmeticActionMemSubmodule⟩, SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof hj⟩, (pow_le_pow_right₀ logInProof_149 hj).trans hbig,
    (pow_le_pow_right₀ hG1Impl hj).trans invAnti, ⟨hExpBound_10, hLogEqRpowNonneg, hE2Nonneg⟩⟩

private theorem iocExpIdentity (g : TendstoFinsetSumCondition) (i₀ kl hMap : ℕ) : RLeIndicatorTheory.iocExp g i₀ kl hMap = iocExp g i₀ kl hMap := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.hValuePos_2.le)) g.hValuePos.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + hMap)
  unfold RLeIndicatorTheory.iocExp iocExp
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, TendstoFinsetSumCondition.tendstoGtElimDistinct, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem neZeroLeSc_5 (hH : NeZeroMeasurableConditionCondition) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    (∀ (α : matrixInProof_2 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q₀ (icoIndicator_2 g i₀ kl hMap α))) →
    ∀ qInProof : ℝ, Real.log qInProof ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : UltrafilterTendstoAtTopRepData) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      padicAlgCl c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      UnivFilterCondition_2 ((g.β * sc.T) ^ c') Q' ∧ (∀ i, qInProof * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : matrixInProof_2 κ m, w.AtTopMeasureCondition sc (Q' α.2) (icoIndicator_2 g i₀ kl hMap α)) ∧
      Nonempty (∀ i, w.AtTopMeasureCondition sc' (Q' i)
        (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q', IsUniformLocal B := by
  obtain ⟨idealInProof_17, subringInProof_20, hJImpl⟩ := RLeIndicatorTheory.neZeroLeLog_2 hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (subringInProof_20 + c' + 21) * (subringInProof_20 + 1) := ⟨_, rfl⟩
  have hD : 3000 * (subringInProof_20 + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have realInProof_40 : (subringInProof_20 + c' + 20) * subringInProof_20 ≤ c := by
    have hA : (subringInProof_20 + c' + 21) * (subringInProof_20 + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have hPowNePowNeZero_2 : (subringInProof_20 + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨idealInProof_17 + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS hsigImpl qInProof matrixInProof_955
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hW := hE.logBound.2
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hW.2.2.1
  have hBaseIdentity_4 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans sc.maxBound
  have hG0Impl : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.hOneLeM
  have hmn : m ≤ sc.n := hS.hMLeR.trans hS.r_le_n
  have hk1Impl : 1 ≤ subringInProof_20 + c' + 20 := by omega
  have ncardInProof_5 : sc.T ^ (subringInProof_20 + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have qIdentity : sc.e ≤ (sc.T ^ (subringInProof_20 + c' + 20))⁻¹ := hE.logBound.1.1.trans (inv_anti₀ (pow_pos hT0Impl _) ncardInProof_5)
  have hτ' : sc.τ ≤ ((sc.T ^ (subringInProof_20 + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le)
      (div_le_div_of_nonneg_right qIdentity hT0Impl.le) 4)
  have hValueNonneg_27 : (sc.G / (sc.T ^ (subringInProof_20 + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (subringInProof_20 + c' + 20) ≤ sc.G ^ (subringInProof_20 + c' + 20 + 1) := by
      rw [show sc.G ^ (subringInProof_20 + c' + 20 + 1) = sc.G * sc.G ^ (subringInProof_20 + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl.le sc.maxBound _) hG0Impl.le
    calc (sc.G / (sc.T ^ (subringInProof_20 + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (subringInProof_20 + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (subringInProof_20 + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((subringInProof_20 + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hG1Impl hPowNePowNeZero_2
      _ ≤ sc.ω.Λ := hE.hPowBound
  have hELeJ : padicAlgCl subringInProof_20 (existsTop sc m (subringInProof_20 + c' + 20) hm1 hmn hk1Impl hτ' hValueNonneg_27) g :=
    existsTop_4 hE (by omega) (by omega) (by omega) hm1 hmn hk1Impl hτ' hValueNonneg_27
  have hEcImpl : padicAlgCl c' (existsTop sc m (subringInProof_20 + c' + 20) hm1 hmn hk1Impl hτ' hValueNonneg_27) g :=
    existsTop_4 hE (by omega) (by omega) (by omega) hm1 hmn hk1Impl hτ' hValueNonneg_27
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hε0 := hS.ε_pos
  have hValueNonneg_48 : (1 : ℝ) ≤ ((idealInProof_17 + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg idealInProof_17 : (0 : ℝ) ≤ idealInProof_17), hS.cardDepLe]
  have hS' : PairFilterLogUpdateCommData idealInProof_17 subringInProof_20 (existsTop sc m (subringInProof_20 + c' + 20) hm1 hmn hk1Impl hτ' hValueNonneg_27) g ε Θ m κ m N ϖ i₀ kl hMap := by
    refine ⟨hS.ε_pos, hS.cardDepLe, hS.hLe_3, hS.hPowIdentity, le_rfl, hm1, le_rfl, ?_, hS.realInProof_6, hS.hLe_36, hS.hLogBound_13,
      hS.leTransLe, ?_, ?_, hS.nBound_2, hS.hAddBound_4, hS.hExpIdentity, hS.hLogIdentity, hS.finCasesEq, ?_, hS.hLogBound_19⟩
    · exact (Nat.cast_le.mpr hS.hMLeR).trans hS.r_le
    · have h := hS.sizeLePow_2
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hS.hPowBound_7
    · refine le_trans ?_ hS.posCardLe
      have hC0Impl : 0 ≤ (idealInProof_17 : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have hIntegrableGtMul : (idealInProof_17 : ℝ) / ε ≤ ((idealInProof_17 + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((idealInProof_17 : ℝ) / ε) ^ m ≤ (((idealInProof_17 + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ hC0Impl hIntegrableGtMul m).trans (pow_le_pow_right₀ hValueNonneg_48 hS.hMLeR)
      exact mul_le_mul h1 (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity) (by positivity)
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hFrameIdentity_4 _) hS.hPowBound_7
    have hLogEqLogLeLog_5 : 0 ≤ Real.log Θ := Real.log_nonneg hOneStrictBound_2
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have hMBound := mul_le_mul_of_nonneg_right hc3 hLogEqLogLeLog_5
    rw [Real.rpow_def_of_pos hT0Impl, ← Real.exp_log (pow_pos hFrameIdentity_4 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hLogEqBy_202 : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.leTransLe]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have hMBound_6 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.hMLeR).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul hMBound_6 hS.hLogBound_13 hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl.le _
      linarith
  have hSubmoduleEqValuationSubring : SubringOrderExponentTestData subringInProof_20 sc g (sc.T ^ (subringInProof_20 + c' + 20)) := oneLePowCoefficientNorm_2 hW coefficientNormInProof hk1Impl realInProof_40
  have hb : (g.β * sc.T ^ (subringInProof_20 + c' + 20)) ^ subringInProof_20 ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (subringInProof_20 + c' + 20) ≤ (g.β * sc.T) ^ (subringInProof_20 + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by omega)) (by positivity)
    calc (g.β * sc.T ^ (subringInProof_20 + c' + 20)) ^ subringInProof_20 ≤ ((g.β * sc.T) ^ (subringInProof_20 + c' + 20)) ^ subringInProof_20 :=
          pow_le_pow_left₀ (by positivity) h1 subringInProof_20
      _ = (g.β * sc.T) ^ ((subringInProof_20 + c' + 20) * subringInProof_20) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hBaseIdentity_4 realInProof_40
  have hCardLeG : sc.τ ≤ ((sc.T ^ (subringInProof_20 + c' + 20)) ^ subringInProof_20)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ coefficientNormInProof)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.valuePos.le hT0Impl.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (subringInProof_20 + c' + 20)) ^ subringInProof_20)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos hT0Impl _) (pow_le_pow_right₀ coefficientNormInProof realInProof_40)
    exact sc.hPowBound_2.trans (h2.trans (h1.trans (hE.logBound.1.1.trans h3)))
  obtain ⟨Q', hAevalGtElim, hQR, hPosOfNeZeroIdentity, hLogIdentity_16, hPowIdentity_101, ⟨Jb⟩, R', hR1, hR2Impl⟩ :=
    hJImpl w (existsTop sc m (subringInProof_20 + c' + 20) hm1 hmn hk1Impl hτ' hValueNonneg_27) g hELeJ ε Θ m κ m N ϖ i₀ kl hMap hS' hLogEqBy_202
      (by show SubringOrderExponentTestData subringInProof_20 sc g ((sc.T ^ (subringInProof_20 + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact hSubmoduleEqValuationSubring)
      (by show (g.β * ((sc.T ^ (subringInProof_20 + c' + 20))⁻¹)⁻¹) ^ subringInProof_20 ≤ sc.G; rw [inv_inv]; exact hb.trans hE.factorialBound)
      (by show sc.τ ≤ ((((sc.T ^ (subringInProof_20 + c' + 20))⁻¹)⁻¹) ^ subringInProof_20)⁻¹; rw [inv_inv]; exact hCardLeG)
      qInProof matrixInProof_955
  have hLogIdentity_115 : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (hLogIdentity_16 i).trans (half_le_self (Real.rpow_nonneg hT0Impl.le _))
  obtain ⟨B, -, -, hB, -⟩ := finsuppIdentity (AffineHeightSubfieldCondition (κ := κ) Q') ∅
  refine ⟨R', existsTop sc m (subringInProof_20 + c' + 20) hm1 hmn hk1Impl hτ' hValueNonneg_27, Q', hAevalGtElim, hR1, hR2Impl, hEcImpl, rfl, rfl, rfl, rfl, hPowIdentity_101, ?_,
    hPosOfNeZeroIdentity, hLogIdentity_16, ?_, ?_, B, hB⟩
  · intro i
    have hPowEqPowPos_3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc qInProof * (g.β * sc.T) ^ c' ≤ max 1 qInProof * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hPowEqPowPos_3
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (hsigImpl α (Q' α.2) (hPosOfNeZeroIdentity _) (hLogIdentity_115 _)).some⟩
  · rw [← iocExpIdentity g i₀ kl hMap]
    exact ⟨Jb⟩

end ArtinLSeries.Filter
