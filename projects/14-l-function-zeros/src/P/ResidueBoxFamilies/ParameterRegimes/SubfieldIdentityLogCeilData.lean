module
public import P.ResidueBoxFamilies.ParameterRegimes.IntermediateFieldMvPolynomial
public import P.ResidueBoxFamilies.OrderReduction.NeZeroMatrixCondition
public import P.ResidueBoxFamilies.OrderReduction.RBound
public import P.ResidueBoxFamilies.ParameterRegimes.AevalCondition
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates
open ArtinLSeries.FilterExpCondition.LtCeilCoeNonnegTheory

structure LamEnvCardCeilData (c : ℕ) (Θ : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] (f : Λ → ℤ → ℕ) (θ : ℝ≥0) {k : ℕ} (ν : Fin k → ℤ) (Hn J ϖ lam : ℝ) (t : ℝ≥0)
    (lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 ceilInProof_2 ceilInProof_3 : ℝ) : Prop where
  ne : Nonempty Λ
  env : padicAlgCl c Θ sc h η (Fintype.card (Λ × Fin (m + 1)))
  hLe_6 : sc.T ^ c ≤ (t : ℝ)
  logInProof_10 : NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) lo (U + 30 * Real.log sc.T) zc
  subInProof : AddMonoidAlgebraCondition η f
  valuationLeOne_2 : ∀ ℓ k, f ℓ k ≤ m
  ratio : Real.exp (logInProof_3 η * η) ≤ 1.9
  hLamBound_2 : 2 * h / lam ≤ θ
  normLeT : θ ≤ 1 / 8
  powLeCur : 3 ≤ k
  submoduleMatrixBound : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
  inj : Function.Injective ν
  nodes : ∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn
  hLogLePow_7 : Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ)
  valuePos_5 : 0 < t
  univIdentity : lam = k * (t : ℝ)
  powBoundInProof_15 : 16 * h ≤ lam
  wLeV : (t : ℝ) ≤ h
  powBoundInProof_9 : 4 ≤ J
  mulBoundInProof_18 : J ≤ sc.T
  hPowEqLog_2 : ϖ ^ 2 = 10 * Real.log J / J
  hValueNonneg_7 : 0 ≤ ϖ
  hPowLeOne : k * Θ ^ c * ϖ ≤ 1
  m_le_n : m ≤ sc.n
  hZcNonneg : 0 ≤ zc
  addLeMul_4 : zc ≤ lo
  floor : zc + c * Real.log sc.T + Real.log 2 ≤ hToNNRealEqCoeToNNReal_2 * Real.log 2
  hLogBound_35 : (m + 1) * Real.log 5 + c * Real.log sc.T ≤ hToNNRealEqCoeToNNReal_2 * Real.log 2
  ceil : hToNNRealEqCoeToNNReal * Real.log 2 ≤ z
  hOneLeZ : 1 ≤ z
  mulLeDim : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  natAbsLeSubgroup : (m : ℝ) ≤ Θ
  hZBound_3 : z ≤ Θ
  hLogBound_34 : Real.log (2 * Hn) ≤ Θ
  rat : FamilyOperations.ElimBoundHRData S₀ S₁ realInProof_39
  hLe_45 : realInProof_39 ≤ sc.T⁻¹
  hLe_42 : ceilInProof_4 ≤ S₁ / 2
  hAddLePow_2 : ceilInProof_4 + 6 ≤ sc.G ^ 5
  hSqrtBound : ceilInProof_4 / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ
  hCardBound_11 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  hLogBound_33 : Real.log S₁ ≤ Θ
  hPowBound_51 : ceilInProof_2 ≤ sc.T ^ (-(1 / 2 : ℝ))
  hOneBound_16 : ceilInProof_3 ≤ 1
  lo_le : lo ≤ 3 * Θ
  monotoneLe : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

def lamSqrt (c : ℕ) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (M k : ℕ) (Θ lam ε ϖ : ℝ) (t : ℝ≥0) (S₀ S₁ : ℝ) : ℝ :=
  M * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
    (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) + 200 * S₁ ^ 6 * Real.log S₀

set_option maxHeartbeats 800000 in
theorem lamGe_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hL : NeZeroMatrixCondition hH) : ∃ c : ℕ, ∀ {Θ : ℝ} {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ} {θ : ℝ≥0} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    {lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 ceilInProof_2 ceilInProof_3 : ℝ},
    LamEnvCardCeilData c Θ w sc h η m f θ ν Hn J ϖ lam t lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 ceilInProof_2 ceilInProof_3 →
    LogIntermediateFieldCondition w sc h η m f θ Hn J hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U (S₀ / 10 ^ 10) ceilInProof_4 ceilInProof_2 ceilInProof_3
      (lamSqrt c sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam ceilInProof_3 ϖ t S₀ S₁)
      (2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁) (100 * realInProof_39 + 30 / t)
      (Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) (Real.log Hn + 50 * Real.log sc.T)
      (100 * ceilInProof_2 + 5 * o₁ sc + 100 / t + Θ * Real.sqrt η) (Real.log Hn + (70 + c) * Real.log sc.T + 20 * Θ) := by
  obtain ⟨c, hc⟩ := hL
  refine ⟨c + 1, ?_⟩
  intro Θ w sc h η m Λ _ _ f θ k ν Hn J ϖ lam t lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 ceilInProof_2 ceilInProof_3 logBound
  intro s e A D R o ε Uc hs uniformPoints hMatrixBound matrixMembership_12 hA1 hA2 hD hDmax hR ho ho' hε hε' hUc hAddLeFoldl st
  haveI := logBound.ne
  have env := logBound.env
  have hη : 0 < η := env.hValuePos_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) env.subfieldIdentity_2.1
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h10Impl : (2 : ℝ) ≤ 10 ^ 5000 :=
    le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : (5000 : ℕ) ≠ 0))
  have hT2Impl : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (le_trans h10Impl env.subfieldIdentity_2.1)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) logBound.rat.hPowBound_6
  have hδr : 0 ≤ realInProof_39 := le_trans (one_div_nonneg.mpr hS₁) logBound.rat.hLe_9
  have hLogEqLogNonneg_42 : 0 ≤ Real.log S₁ := Real.log_nonneg (le_trans (by norm_num) logBound.rat.hPowBound_6)
  have hΘ : 1 ≤ Θ := le_trans logBound.hOneLeZ logBound.hZBound_3
  have ht : (0 : ℝ) < t := NNReal.coe_pos.mpr logBound.valuePos_5
  have hh : 0 < h := lt_of_lt_of_le ht logBound.wLeV
  have hlam : 0 ≤ lam := by linarith [logBound.powBoundInProof_15]
  have hcTImpl : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) hLogBound_37
  have hpowImpl : Θ ^ c ≤ Θ ^ (c + 1) := pow_le_pow_right₀ hΘ (Nat.le_succ c)
  have hPowStrictBound_3 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hη.le _
  have hY : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc) :=
    add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) hPowStrictBound_3) (Real.sqrt_nonneg _)
  have hHn : 0 ≤ Real.log Hn := by
    have hvImpl := logBound.nodes ⟨0, by have := logBound.powLeCur; omega⟩
    have h1 : (1 : ℝ) ≤ (ν ⟨0, by have := logBound.powLeCur; omega⟩ : ℝ) := by exact_mod_cast hvImpl.1
    exact Real.log_nonneg (le_trans h1 hvImpl.2)
  have hfl := logBound.floor
  have hLogBoundIdentity_2 := logBound.hLogBound_35
  have hMonoIdentity_3 := hAddLeFoldl
  push_cast at hfl hLogBoundIdentity_2 hMonoIdentity_3
  have hm : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal := fun α =>
    matrixMembership_12 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hb : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ hToNNRealEqCoeToNNReal * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 hl2Impl.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 hl2Impl.le
      linarith⟩
  have hlm : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 - 1 ≤ (updateInProof_2 e s α.2 : ℝ) ∧ (updateInProof_2 e s α.2 : ℝ) ≤ hToNNRealEqCoeToNNReal := by
    intro α
    have hα := hm α
    unfold updateInProof_2
    simp only [Function.update_apply]
    split_ifs with h1 h2
    · rw [h1] at hα
      push_cast [Nat.cast_sub uniformPoints]
      constructor <;> linarith [hα.1, hα.2]
    · have h3 := matrixMembership_12 (s + 1) (by omega)
      push_cast
      exact ⟨by linarith only [h3.1, h3.2], by linarith only [h3.1, h3.2]⟩
    · exact ⟨by linarith only [hα.1, hα.2], by linarith only [hα.1, hα.2]⟩
  have hba : ∀ α : Λ × Fin (m + 1), (hToNNRealEqCoeToNNReal_2 - 1) * Real.log 2 ≤ updateInProof_2 e s α.2 * Real.log 2 ∧
      updateInProof_2 e s α.2 * Real.log 2 ≤ hToNNRealEqCoeToNNReal * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hlm α).1 hl2Impl.le, mul_le_mul_of_nonneg_right (hlm α).2 hl2Impl.le⟩
  obtain ⟨elimSym_2, hqa⟩ := matrixEqUpdate_4 (Λ := Λ) s hs uniformPoints
  haveI : ∀ α, NeZero ((toFunInl_4 m s hs Λ).matrixInProof_10 2 (artinLSeries_13 m e) α) := fun α => by
    rw [hqa]
    infer_instance
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    logIdentity_30 _
  have hLogIdentity_244 : ∀ α : Λ × Fin (m + 1), Real.log (((toFunInl_4 m s hs Λ).matrixInProof_10 2 (artinLSeries_13 m e) α : ℕ) : ℝ) =
      updateInProof_2 e s α.2 * Real.log 2 := fun α => by
    rw [hqa]
    exact logIdentity_30 _
  have hA : (A : ℝ) ≤ 1 := by exact_mod_cast hA2
  have hHyp : OrderReductionHypotheses sc h η m 0 (logInProof_3 η) (toFunInl_4 m s hs Λ) (artinLSeries_10 m f) A (artinLSeries_13 m e) 2 ν Hn J ϖ lam t :=
    { subfieldIdentity_2 := env.subfieldIdentity_2
      hValuePos_2 := hη
      rBound_4 := by
        rw [← NNReal.coe_le_coe]
        have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        rw [this]
        linarith [NNReal.coe_nonneg θ]
      powBoundInProof_5 := hA2
      valuationLeOne_2 := fun α j => by
        unfold artinLSeries_10
        have := logBound.valuationLeOne_2 α.1 j
        omega
      natAbsLeSubgroup := logBound.m_le_n
      finsuppEqAdd := fun π j => valMkMap s hs f π j
      ok := fun α => ltSuccIffIsLt_2 hη hA2 logBound.subInProof logBound.valuationLeOne_2 α
      hValueNonneg_14 := le_refl 0
      ratio := logBound.ratio
      completionIdentityGt := elimSym_2
      primrecGtPow_2 := fun α => ⟨e α.2, rfl⟩
      leSupMemUnivLe := le_refl 2
      powLeCur := logBound.powLeCur
      submoduleMatrixBound := logBound.submoduleMatrixBound
      inj := logBound.inj
      nodes := logBound.nodes
      hLogLePow_7 := logBound.hLogLePow_7
      valuePos_5 := logBound.valuePos_5
      univIdentity := logBound.univIdentity
      powBoundInProof_15 := logBound.powBoundInProof_15
      wLeV := logBound.wLeV
      completionIdentity := fun π => by
        obtain ⟨hu, hl⟩ := addIdentity_374 (Λ := Λ) s hs π
        rw [hu, hl]
        simpa [artinLSeries_13] using hMatrixBound
      powBoundInProof_9 := logBound.powBoundInProof_9
      mulBoundInProof_18 := logBound.mulBoundInProof_18
      hValueNonneg_7 := logBound.hValueNonneg_7
      hPowEqLog_2 := logBound.hPowEqLog_2 }
  have hAlgebraMapNeZero : 0 ≤ elimInrDep_3 η m f s := Finset.sum_nonneg fun ℓ _ => valueNonneg_26 _ hη _ _ _
  have hl1Impl : 0 ≤ elimInrDep_3 η m f (s + 1) := Finset.sum_nonneg fun ℓ _ => valueNonneg_26 _ hη _ _ _
  have hsum : (∑ π : Λ, ((MatrixInProof.matrixInProof_42 (artinLSeries_10 m f ((toFunInl_4 m s hs Λ).up π))).wt η m 0 (logInProof_3 η) -
      (MatrixInProof.matrixInProof_42 (artinLSeries_10 m f ((toFunInl_4 m s hs Λ).lo π))).wt η m 0 (logInProof_3 η))) =
      elimInrDep_3 η m f (s + 1) - elimInrDep_3 η m f s := by
    unfold elimInrDep_3
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    obtain ⟨hu, hl⟩ := addIdentity_374 (Λ := Λ) s hs ℓ
    rw [hu, hl]
    rfl
  have hX : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ c * (lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) ≤
      (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ (c + 1) * (lam * (ceilInProof_3 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t +
        Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ))) := by
    have hr : 0 ≤ (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) :=
      mul_nonneg (by linarith only [hlam, hh]) (Real.rpow_nonneg (by linarith only [coefficientNormInProof]) _)
    have hx0 : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + t + Real.sqrt (k * lam * h * ϖ) +
        (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
      have := mul_nonneg hlam (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ)) hPowStrictBound_3) (Real.sqrt_nonneg (o₁ sc)))
      have := Real.sqrt_nonneg (k * lam * h * ϖ)
      linarith
    have hLamIdentity_2 : lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) ≤ lam * (ceilInProof_3 + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam
    have hc0 : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpowImpl hc0) (by linarith) hx0
      (mul_nonneg hc0 (le_trans (pow_nonneg (by linarith) _) hpowImpl))
  have hDle : D + matrixLog_4 sc h η m 0 (logInProof_3 η) (toFunInl_4 m s hs Λ) (artinLSeries_10 m f) A 2 k c Θ lam ε ϖ t +
        200 * S₁ ^ 6 * Real.log S₀ ≤
      D + A * h * (elimInrDep_3 η m f (s + 1) - elimInrDep_3 η m f s) * Real.log 2 +
        lamSqrt (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam ceilInProof_3 ϖ t S₀ S₁ := by
    unfold matrixLog_4 lamSqrt
    rw [hsum]
    push_cast
    linarith [hX]
  have hAb : (A : ℝ) * h * (elimInrDep_3 η m f (s + 1) - elimInrDep_3 η m f s) * Real.log 2 ≤
      h * elimInrDep_3 η m f (s + 1) * Real.log 2 := by
    have extraInProof : (A : ℝ) * (elimInrDep_3 η m f (s + 1) - elimInrDep_3 η m f s) ≤ elimInrDep_3 η m f (s + 1) := by
      nlinarith [mul_nonneg (NNReal.coe_nonneg A) hAlgebraMapNeZero, mul_le_mul_of_nonneg_right hA hl1Impl]
    have := mul_le_mul_of_nonneg_left extraInProof (mul_nonneg hh.le hl2Impl.le)
    nlinarith [this]
  have hCardLeR : R ≤ ceilInProof_4 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2000) (Real.sqrt_nonneg
      ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * z))) hLogEqLogNonneg_42
    linarith
  have hRBound_2 : R / Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ :=
    le_trans (div_le_div_of_nonneg_right hCardLeR (Real.sqrt_nonneg _)) logBound.hSqrtBound
  have hto : 0 ≤ 30 / (t : ℝ) := div_nonneg (by norm_num) ht.le
  have h7 : ∀ α : Λ × Fin (m + 1), zc + c * Real.log sc.T + Real.log 2 ≤ Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) :=
    fun α => by rw [hlq α]; linarith [(hb α).1]
  have h8Impl : ∀ α : Λ × Fin (m + 1), Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hlq α]; linarith [(hb α).2, logBound.ceil]
  have h9Impl : ∀ α : Λ × Fin (m + 1), Real.log (((toFunInl_4 m s hs Λ).matrixInProof_10 2 (artinLSeries_13 m e) α : ℕ) : ℝ) ≤ z :=
    fun α => by rw [hLogIdentity_244 α]; linarith [(hba α).2, logBound.ceil]
  have h21 : D + matrixLog_4 sc h η m 0 (logInProof_3 η) (toFunInl_4 m s hs Λ) (artinLSeries_10 m f) A 2 k c Θ lam ε ϖ t +
      200 * S₁ ^ 6 * Real.log S₀ ≤ S₀ / 10 ^ 10 := by linarith [hDle, hDmax, hAb]
  have memComplSingletonIff_7 : ∀ α : Λ × Fin (m + 1), Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) + Real.log Hn + 70 * Real.log sc.T ≤ Uc :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have memComplSingletonIff_3 : lo + (c + 60) * Real.log sc.T + Real.log Hn ≤ Uc := by
    have h0 := matrixMembership_12 0 (Nat.zero_le m)
    have he0 : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    have := mul_nonneg (show (0 : ℝ) ≤ hToNNRealEqCoeToNNReal by linarith [h0.2]) hl2Impl.le
    linarith [logBound.lo_le]
  have h32 : (k : ℝ) * Θ ^ c * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpowImpl (Nat.cast_nonneg k))
      logBound.hValueNonneg_7) logBound.hPowLeOne
  have famCondition_2 : ∀ α : Λ × Fin (m + 1), ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤
        Real.log (((toFunInl_4 m s hs Λ).matrixInProof_10 2 (artinLSeries_13 m e) α : ℕ) : ℝ) :=
    fun α => ⟨by rw [hlq α]; linarith [(hb α).1], by rw [hLogIdentity_244 α]; linarith [(hba α).1]⟩
  have dualCondition_5 : ∀ α : Λ × Fin (m + 1), 20 * Θ + c * Real.log sc.T ≤ Uc - Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) - Real.log Hn :=
    fun α => by rw [hlq α]; linarith [(hb α).2]
  have hsup : NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) lo (Uc + 30 * Real.log sc.T) zc := NumberFieldFinrankCondition_9.mono (by linarith) logBound.logInProof_10
  have htc : sc.T ^ c ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ coefficientNormInProof (Nat.le_succ c)) logBound.hLe_6
  have hCardEqMono : padicAlgCl c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) := padicAlgCl.mono (Nat.le_succ c) env
  obtain ⟨wi, R', q'', _, -, s', -, hAlgebraMapIffValuation⟩ := hc hHyp hCardEqMono htc hsup logBound.hLamBound_2 logBound.normLeT logBound.hZcNonneg h7 h8Impl h9Impl
    logBound.hOneLeZ logBound.mulLeDim logBound.natAbsLeSubgroup logBound.hZBound_3 hRBound_2 logBound.hLogBound_34 logBound.rat logBound.hLe_45
    (by linarith [logBound.hLe_42]) logBound.hCardBound_11 hD h21 ho (by linarith [logBound.hPowBound_51]) hε
    (le_trans hε' logBound.hOneBound_16) memComplSingletonIff_7 memComplSingletonIff_3 logBound.addLeMul_4 (by linarith [logBound.monotoneLe]) (by linarith [logBound.hAddLePow_2]) logBound.hLogBound_33
    Fintype.card_pos h32 famCondition_2 logBound.lo_le dualCondition_5 st
  obtain ⟨s₂, hs₂⟩ := mvPolynomialInProof_2.mono
    (D' := D + A * h * (elimInrDep_3 η m f (s + 1) - elimInrDep_3 η m f s) * Real.log 2 +
      lamSqrt (c + 1) sc h η (Fintype.card (Λ × Fin (m + 1))) k Θ lam ceilInProof_3 ϖ t S₀ S₁)
    (R' := R + 2000 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) * z) * Real.log S₁)
    (o' := o + (100 * realInProof_39 + 30 / t))
    (ε' := ε + (Θ ^ (c + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc)) hDle le_rfl (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hpowImpl hY]) s'
  obtain ⟨s₃, hs₃⟩ := existsMvPolynomial_10 hqa s₂ (ofApply h η (matrixInProof_119 (A - 2 * θ) (matrixInProof_106 m f)))
  refine ⟨s₃, fun δ hδ => hs₃ _ _ _ ?_⟩
  rw [hs₂]
  exact artinLSeriesAct (by linarith) (by linarith [logBound.hPowBound_51]) (hAlgebraMapIffValuation δ hδ)

structure SubfieldIdentityLogCeilData (c : ℕ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ]
    (f : Λ → ℤ → ℕ) (lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 : ℝ) : Prop where
  hValuePos_2 : 0 < η
  hLoNonneg : 0 ≤ lo
  addLeMul_4 : zc ≤ lo
  subfieldIdentity_2 : ResidueFamilyEstimates.TendstoNhdsCondition sc
  addLeLog : sc.e ≤ (sc.T ^ c)⁻¹
  logInProof_10 : NumberFieldFinrankCondition_9 w sc h η m 0 (logInProof_3 η) lo (U + 30 * Real.log sc.T) zc
  subInProof : AddMonoidAlgebraCondition η f
  valuationLeOne_2 : ∀ ℓ k, f ℓ k ≤ m
  floor : zc ≤ hToNNRealEqCoeToNNReal_2 * Real.log 2
  ceil : hToNNRealEqCoeToNNReal * Real.log 2 ≤ z
  hOneLeZ : 1 ≤ z
  mulLeDim : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ)
  rat : FamilyOperations.ElimBoundHRData S₀ S₁ realInProof_39
  hLe_42 : ceilInProof_4 ≤ S₁ / 2
  hCardBound_11 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * z ≤ S₁
  monotoneLe : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)

theorem existsLog_2 : ∃ c : ℕ, ∀ {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ]
    [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 ceilInProof_2 : ℝ},
    SubfieldIdentityLogCeilData c w sc h η m f lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 →
    IntermediateFieldMvPolynomial w sc h η m f hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal lo U (S₀ / 10 ^ 10) ceilInProof_4 ceilInProof_2 (S₁ ^ 6 * Real.log S₀) realInProof_39 (2 * realInProof_39) (o₁ sc)
      (10 * Real.log sc.T) (o₁ sc) (lo + (c + 30) * Real.log sc.T) := by
  obtain ⟨c, hc⟩ := ArtinLSeries.BoxShearEstimates.rBound_23
  refine ⟨c, ?_⟩
  intro w sc h η m Λ _ _ _ f lo U zc z S₀ S₁ realInProof_39 hToNNRealEqCoeToNNReal_2 hToNNRealEqCoeToNNReal ceilInProof_4 ceilInProof_2 logBound
  intro e₀ e A D R o ε Uc matrixMembership_12 he₀ hA hD hDmax hR ho ho' hUc hAddLeFoldl st
  have hη : 0 < η := logBound.hValuePos_2
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) logBound.subfieldIdentity_2.1
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hCardIdentity_4 : 0 ≤ Real.log S₀ := Real.log_nonneg (le_trans (by norm_num) logBound.rat.hPowLeS)
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) logBound.rat.hPowBound_6
  have hδr : 0 ≤ realInProof_39 := le_trans (one_div_nonneg.mpr hS₁) logBound.rat.hLe_9
  have hIntermediateFieldNonneg : 0 ≤ S₁ ^ 6 * Real.log S₀ := mul_nonneg (pow_nonneg hS₁ 6) hCardIdentity_4
  have hcTImpl : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg c) hLogBound_37
  have hlo := logBound.hLoNonneg
  have hByIdentity_719 : 0 ≤ hToNNRealEqCoeToNNReal := by
    have h0 := matrixMembership_12 0 (Nat.zero_le m)
    have : (0 : ℝ) ≤ e 0 := Nat.cast_nonneg _
    linarith [h0.2]
  have hLogEqMulNonneg_23 : 0 ≤ hToNNRealEqCoeToNNReal * Real.log 2 := mul_nonneg hByIdentity_719 hl2Impl.le
  have hLogIdentity_306 : lo + (c + 30) * Real.log sc.T ≤ Uc := by linarith
  have hm : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 ≤ (e α.2 : ℝ) ∧ (e α.2 : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal := fun α =>
    matrixMembership_12 α.2 (Nat.lt_succ_iff.mp α.2.isLt)
  have hu : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) + 1 ≤ hToNNRealEqCoeToNNReal := by
    intro α
    rw [Function.update_apply]
    split_ifs
    · exact he₀
    · exact hm α
  have hb : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 * Real.log 2 ≤ e α.2 * Real.log 2 ∧
      e α.2 * Real.log 2 + Real.log 2 ≤ hToNNRealEqCoeToNNReal * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hm α).1 hl2Impl.le, by
      have := mul_le_mul_of_nonneg_right (hm α).2 hl2Impl.le
      linarith⟩
  have hb₂ : ∀ α : Λ × Fin (m + 1), hToNNRealEqCoeToNNReal_2 * Real.log 2 ≤ ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ∧
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 + Real.log 2 ≤ hToNNRealEqCoeToNNReal * Real.log 2 := fun α =>
    ⟨mul_le_mul_of_nonneg_right (hu α).1 hl2Impl.le, by
      have := mul_le_mul_of_nonneg_right (hu α).2 hl2Impl.le
      linarith⟩
  have hlq : ∀ α : Λ × Fin (m + 1), Real.log ((artinLSeries_13 m e α : ℕ) : ℝ) = e α.2 * Real.log 2 := fun α =>
    logIdentity_30 _
  have hLogEqLogLeLog_14 : ∀ α : Λ × Fin (m + 1), Real.log ((artinLSeries_13 m (Function.update e 0 e₀) α : ℕ) : ℝ) =
      ((Function.update e 0 e₀ (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 := fun α => logIdentity_30 _
  have hq : aevalCondition_3 (matrixInProof_119 A (matrixInProof_106 m f)) (artinLSeries_13 m e) (artinLSeries_13 m (Function.update e 0 e₀)) =
      artinLSeries_13 m (Function.update e 0 e₀) := by
    funext α
    unfold aevalCondition_3
    split_ifs with hz
    · rfl
    · have h0 : (α.2 : ℕ) ≠ 0 := fun h0 => hz (aevalCondition_4 logBound.valuationLeOne_2 A α h0)
      simp only [artinLSeries_13, Function.update_of_ne h0]
  haveI : ∀ α, NeZero (aevalCondition_3 (matrixInProof_119 A (matrixInProof_106 m f)) (artinLSeries_13 m e) (artinLSeries_13 m (Function.update e 0 e₀)) α) :=
    fun α => by
      unfold aevalCondition_3
      split_ifs <;> infer_instance
  obtain ⟨s', -, hAlgebraMapIffValuation⟩ := hc (k₀ := 0) (k₁ := logInProof_3 η) (U := Uc) (S := S₀) (σ := Λ × Fin (m + 1))
    (P := matrixInProof_119 A (matrixInProof_106 m f)) (q := artinLSeries_13 m e) (artinLSeries_13 m (Function.update e 0 e₀)) logBound.subfieldIdentity_2 logBound.addLeLog
    (NumberFieldFinrankCondition_9.mono (by linarith) logBound.logInProof_10) (fun α => ltSuccIffIsLt_2 hη hA logBound.subInProof logBound.valuationLeOne_2 α)
    (fun α => by rw [hlq α]; linarith [(hb α).1, logBound.floor])
    (fun α => by rw [hlq α]; linarith [(hb α).2, logBound.ceil]) logBound.hOneLeZ logBound.mulLeDim logBound.rat
    (by linarith [logBound.hLe_42]) logBound.hCardBound_11 (by linarith)
    (fun α => by rw [hlq α]; linarith [(hb α).2]) hLogIdentity_306 logBound.addLeMul_4 (by linarith [logBound.monotoneLe])
    (fun α => ⟨by rw [hLogEqLogLeLog_14 α]; linarith [(hb₂ α).1, logBound.floor], by rw [hLogEqLogLeLog_14 α]; linarith [(hb₂ α).2, logBound.ceil]⟩)
    (fun α => by rw [hLogEqLogLeLog_14 α]; linarith [(hb₂ α).2]) Fintype.card_pos st
  obtain ⟨st', hst'⟩ := existsMvPolynomial_10 hq s' (ofApply h η (matrixInProof_119 A (matrixInProof_106 m f)))
  exact ⟨st', fun δ hδ => hst' _ _ _ (hAlgebraMapIffValuation δ hδ)⟩

end ArtinLSeries.FilterExpCondition
