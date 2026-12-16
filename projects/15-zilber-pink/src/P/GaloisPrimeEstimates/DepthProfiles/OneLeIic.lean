module
public import P.GaloisPrimeEstimates.DepthProfiles.LogBound
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsPrimesCard
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound
public import P.GaloisPrimeEstimates.DepthProfiles.InfinitePlaceLeLog
public import P.GaloisPrimeEstimates.DepthProfiles.IicLeIcc
public import P.GaloisPrimeEstimates.DepthProfiles.SumLeInfinitePlace

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework SumSubtypeEqSumFilterOneLtDivTheory

set_option maxHeartbeats 800000 in
theorem oneLeIic (hW : Nonempty PairMemDomUpperData) (hH : NeZeroMeasurableConditionCondition) (hClosureMembership : AlgebraMapLogCondition) (hC : CardBelowCondition)
    (hR : PrimesCardCondition) :
    ∃ c c' subalgebraMatrixOfReal cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ m (P : PrimesNEqDepthLeData c c' subalgebraMatrixOfReal cH m),
      ∑ p ∈ Finset.Iic ⌊(Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, Real.log p *
          (regularizedLog ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            regularizedLog (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 * (P.L * P.g.η) + C * P.ℓ ^ (2 * c + 4) / m := by
  obtain ⟨w⟩ := hW
  obtain ⟨c, c', hc, hclImpl⟩ := hClosureMembership
  obtain ⟨subalgebraMatrixOfReal, hineq⟩ := existsPrimesCard hH hC hR
  obtain ⟨cH, sinInProof_4⟩ := cardBound_6 hH
  refine ⟨c, c', subalgebraMatrixOfReal, cH, hc, 5000 + 100 * c, fun m P => ?_⟩
  obtain ⟨k, r, finiteTypeEqSpec, iA, tA, F, infinitePlaceInProof, hk0Impl, hkle, hMulEqFieldSimp_2, hMulEqBy_5, hbdImpl, hAnalyticOnNhdEqIsOpenBall, h1, h0, hIABound, monicInProof_34, modelInProof_49, hFa, hMonotoneEqSubmodule,
    hFtImpl, hsum, hn, hMulLeMulOfNonnegLeftIdentity_2⟩ := hclImpl w m P.ℓ P.sc P.sc₁ P.g P.L P.hMBound_3 P.hLe_19 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.powBoundInProof_17 P.depthLe P.hLogLeSqrt P.hMBound_2 P.hPowLeM_2 P.hLe_3 P.hPowLeExp P.hExpBound_4 P.hPowBound_22
  clear hclImpl
  have hm2Impl : (2 : ℝ) ≤ m := P.hLe_19.trans P.hMBound_2
  have hm0 : (0 : ℝ) < m := by linarith only [hm2Impl]
  have hβ := P.g.hValuePos
  have hη := P.g.hValuePos_2
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hmcImpl : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have hq2Impl : 2 ≤ (P.q₀ : ℕ) := P.q₀.2.two_le
  have hq1Impl : (1 : ℝ) ≤ ((P.q₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P.q₀ : ℕ))
  have hPowEqPowLeOfLeOne_3 : ∀ n₁ n₂ : ℕ, n₁ ≤ n₂ → ((P.q₀ : ℕ) : ℝ) ^ n₁ ≤ ((P.q₀ : ℕ) : ℝ) ^ n₂ :=
    fun _ _ h => pow_le_pow_right₀ hq1Impl h
  have hEquivIdentity_2 : ((P.q₀ : ℕ) : ℝ) ^ P.k ≤ Real.exp P.sc.T := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((P.q₀ : ℕ) : ℝ) ^ P.k), Real.log_pow]
    exact Real.exp_le_exp.2 P.hLogBound_20
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with hAddIdentity_9
  set T := P.sc.T with hT
  set vr := Real.exp (P.L * P.g.η) with hVrEqExp
  have hExpIdentity_10 : 2 ≤ vr := P.hExpBound_2
  set j₀ := β * vr with hMulLeAdd
  set wd := j₀ * (m : ℝ) ^ c with hWLeD
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  have hWdPos : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  obtain ⟨algebraMapIffMul, hgq⟩ : ∃ algebraMapIffMul : ℕ → ℕ, ∀ n, algebraMapIffMul n + 1 = (P.q₀ : ℕ) ^ (n + P.naturalInProof_16 + P.b) :=
    ⟨fun n => (P.q₀ : ℕ) ^ (n + P.naturalInProof_16 + P.b) - 1, fun n => Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))⟩
  have coeffInProof_55 : NeZero ((P.q₀ : ℕ) ^ P.k) := ⟨pow_ne_zero _ P.q₀.2.ne_zero⟩
  have hByIdentity_64 : SubringOrderExponentTestData cH P.sc₁ P.g P.T' := by
    have h := P.depthLe_2; unfold SubringOrderExponentTestData at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have hJA : ∀ α, Nonempty (w.AtTopMeasureCondition P.sc₁ (algebraMapIffMul (finiteTypeEqSpec α).n + 1) (P.g.icoIndicator (iA α) (tA α))) := by
    intro α
    have hb := hbdImpl α
    rw [← P.g.leRflEqIcoIndicator hb.2.2.2.2.2]
    refine sinInProof_4 w P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.hLe_28) (by rw [P.e₁]; exact P.hLe_30) hByIdentity_64
      (by rw [P.G₁]; exact P.hPowBound_29) (by rw [P.τ₁]; exact P.hPowBound_23) (by rw [P.τ₁]; exact P.hLe_29) _ _
      (DepTauCardDepData.measurableConditionOfApply _ (fun i => ?_)) (DepTauCardDepData.ofApply_2 _) (DepTauCardDepData.ofApplyLeOne _) ?_ ?_
    · rw [P.n₁]; unfold TendstoFinsetSumCondition.leRfl; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; push_cast
      exact P.hPowLeNatural.trans (hPowEqPowLeOfLeOne_3 _ _ (by omega))
    · rw [hgq, P.T₁]; push_cast
      exact (hPowEqPowLeOfLeOne_3 _ _ (by have := P.powLeCur; omega)).trans hEquivIdentity_2
  have hJB : ∀ α, Nonempty (w.AtTopMeasureCondition P.sc ((P.q₀ : ℕ) ^ P.k) ((finiteTypeEqSpec α).rangeCardBound (iA α))) := by
    intro α
    have hb := hbdImpl α
    rw [← (finiteTypeEqSpec α).ofApplyIdentity (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine sinInProof_4 w P.sc P.g P.T' P.hLe_28 P.hLe_30 P.depthLe_2 P.hPowBound_29 P.hPowBound_23 P.hLe_29 _ _
      (DepTauCardDepData.measurableConditionOfApply _ (fun i => ?_)) (DepTauCardDepData.ofApply_2 _) (DepTauCardDepData.ofApplyLeOne _) ?_ ?_
    · rw [P.n_eq]; unfold TowerConstantsImpl.cardBoundLeRfl TowerConstantsImpl.cardBound_2; dsimp only
      have := (finiteTypeEqSpec α).anti (Nat.zero_le i); have := hb.2.2.1; unfold TowerConstantsImpl.n at *; split_ifs <;> omega
    · rw [P.n_eq]; push_cast; exact P.hPowBound_27
    · push_cast; exact hEquivIdentity_2
  have adjoinMembership_3 := fun α => (hJA α).some
  have JB := fun α => (hJB α).some
  have hMulBound_24 : ∀ α, (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1 : ℝ) = ((P.q₀ : ℕ) : ℝ) ^ ((finiteTypeEqSpec α).n + P.naturalInProof_16 + P.b) := fun α => by
    exact_mod_cast hgq _
  obtain ⟨absoluteValueInProof_13, logHeightInProof_8⟩ := hMulLeMulOfNonnegLeftIdentity_2 ((P.q₀ : ℕ) ^ P.k) algebraMapIffMul (by push_cast; exact P.hPowBound_25)
    (by push_cast; rw [Real.log_pow]; exact P.hLogLePow_4)
    (fun α => by
      have hb := hbdImpl α
      obtain ⟨hA1, hA2⟩ := P.hPowLeAdjoinMembership (finiteTypeEqSpec α).n hb.2.2.1
      refine ⟨by rw [hMulBound_24]; exact hA1, ?_, by rw [hMulBound_24]; exact hA2⟩
      rw [hgq]; exact Nat.pow_le_pow_right (by omega) (by have := P.powLeCur; omega)) adjoinMembership_3 JB
  have htop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.hExpBound_4
  have htA : ∀ α, tA α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (tA α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := hAnalyticOnNhdEqIsOpenBall α
    linarith only [h2, h3, h4, htop, ha0]
  have hExpEqBy_15 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [hVrEqExp, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.monotoneLe_2
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have hMulEqBy_30 : 4 * j₀ ≤ a := by
    have hAddEqMulLeMulRight : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm2Impl]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [hAddEqMulLeMulRight, hmcImpl]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, hWLeD]; ring
  have hD : ∀ α, TopRLeMonotoneOnDepthData (r α) ((finiteTypeEqSpec α).n) (F α) (finiteTypeEqSpec α).rangeIndicator m c M j₀ vr a (vr * j₀) := fun α =>
    { hRBound := (hbdImpl α).1
      r_le := (hbdImpl α).2.1
      hValueNonneg_15 := fun μ h => (modelInProof_49 α μ h).1
      fMembership_6 := fun μ h => (modelInProof_49 α μ h).2.trans (min_le_left _ _)
      hMulBound_19 := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (modelInProof_49 α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      hAddBound_11 := hFa α
      hMonotoneOnGtIci := fun μ hμ μ' hμ' h => hMonotoneEqSubmodule α μ μ' hμ h
      measurableInProof_10 := monicInProof_34 α
      antitoneInProof_10 := antitoneInProof_8 _
      hValueNonneg_17 := fun μ => (valueNonneg_69 _ μ).1
      wLeV := fun μ => (valueNonneg_69 _ μ).2
      hValueEqZero_9 := fun μ h => valueEqZero_169 _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left hExpEqBy_15 hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [hMulLeAdd]; ring
        linarith only [e1, e2, h])
      icc_6 := fun μ h => hFtImpl α μ h.1 h.2
      hValuePos_20 := by positivity
      hMulBound_16 := by
        have e1 := mul_le_mul_of_nonneg_right (hbdImpl α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, hMulEqBy_30]
      hPowLeExp := by linarith only [hExpIdentity_10]
      top_le := le_rfl }
  have hT0Impl : 100 ≤ T := P.sc.tEqLeSelfPowLe
  have hZ1 : 1 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [hExpIdentity_10, hm2Impl]
    exact one_le_pow₀ this
  have hZT : (vr * (m : ℝ) ^ 2) ^ 2 ≤ T := P.sBound_2
  have hQPos : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  have hIccSubtype : ∀ Q ∈ (Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime,
      8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
    intro Q hQ
    rw [Finset.mem_subtype, Finset.mem_Icc] at hQ
    exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, hsdef⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have hDepPos_3 : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (finiteTypeEqSpec α).rangeIndicator j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    depthNonneg (hD α) (div_pos (mul_pos (by linarith [(hbdImpl α).1]) ha0) (hQPos Q))
  have hMulEqDepthLe : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [hsdef]; split_ifs with h
    · exact Or.inr ⟨h, ((hDepPos_3 α Q).2.trans (min_le_right _ _)).trans hMulEqDepthLe⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [hsdef]; split_ifs
    exacts [(hDepPos_3 α Q).1, le_rfl]
  have hOneLeSM : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [hsdef]; split_ifs
    · have h := (hDepPos_3 α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (hbdImpl α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (hQPos Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (hQPos Q).le
  have hLqNonneg : 0 ≤ Real.log ((P.q₀ : ℕ) : ℝ) := Real.log_nonneg hq1Impl
  have hlg : ∀ α, Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) =
      (((finiteTypeEqSpec α).n + P.naturalInProof_16 + P.b : ℕ) : ℝ) * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [← Real.log_pow, hMulBound_24]
  have hLogEqBy_101 : ∀ α, Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) ≤ P.k * Real.log ((P.q₀ : ℕ) : ℝ) := by
    intro α; rw [hlg]; apply mul_le_mul_of_nonneg_right _ hLqNonneg
    exact_mod_cast (by have := (hbdImpl α).2.2.1; have := P.powLeCur; omega)
  have hValueNonneg_53 : ∀ α, 0 ≤ Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) := fun α => by
    rw [hlg]; positivity
  have hRangeEqInfinitePlace_2 : ∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) ≤
      k * (2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ))) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le) (hLogEqBy_101 α) (hValueNonneg_53 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hCoeffEqBy : 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.coeffHeightLePow
  have hValueNonneg_25 : 0 < ℓ := by linarith [P.hLe_19]
  have hM0Impl : 0 < M := by positivity
  have hX1 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := by positivity
  have hX2 : 0 ≤ 2 * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
  have varsX : 0 ≤ a * ℓ ^ c := by positivity
  have hDA : ∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle varsX
    linarith only [e1, e2, hRangeEqInfinitePlace_2, hCoeffEqBy, hX1]
  have hbal : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (by positivity : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * (P.k * Real.log ((P.q₀ : ℕ) : ℝ)) := by positivity
    have e3Impl : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := by positivity
    linarith only [e1, e2, e3Impl, hCoeffEqBy]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.depthLe_3 P.q₀ P.hSubalgebraBound (Fin k)
    (by rw [Fintype.card_fin]; exact hkle.trans P.hPowBound_22) P.L finiteTypeEqSpec iA tA P.monotoneLe_2 P.hExpLeMul
    (fun α => (hbdImpl α).2.2.2) h1 h0 (fun α => (hbdImpl α).2.2.1.trans_eq P.n_eq.symm)
    (fun α => (finiteTypeEqSpec α).n + P.naturalInProof_16) P.b P.k (P.k * Real.log ((P.q₀ : ℕ) : ℝ))
    (fun α => Nat.le_add_right _ _) (fun α => by have := (hbdImpl α).2.2.1; have := P.powLeCur; omega) P.hBBound
    (fun α => P.hPowLeNatural_2.trans (hPowEqPowLeOfLeOne_3 _ _ (Nat.le_add_left _ _))) le_rfl P.hLogBound_20
    (fun α => algebraMapIffMul (finiteTypeEqSpec α).n + 1) ((P.q₀ : ℕ) ^ P.k) (fun α => hgq _) rfl
    (by rw [P.n_eq]; push_cast; exact P.hPowBound_33)
    adjoinMembership_3 JB ((m : ℝ) ^ c') _ _ ((m : ℝ) ^ 2)⁻¹ absoluteValueInProof_13 logHeightInProof_8 (one_le_pow₀ (by linarith))
    (by rw [← pow_mul]; exact P.addBoundLeMul) hDA hbal (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hm2Impl])))
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ => (hIccSubtype Q hQ).2.trans hZT) s (fun Q => 2 * m * a / ((Q : ℕ) : ℝ)) hs1 hOneLeSM
    (fun Q => div_nonneg (by nlinarith [mul_pos hm0 ha0]) (hQPos Q).le)
  have hValueNonneg_22 : 0 ≤ infinitePlaceInProof := le_trans (by positivity) hMulEqFieldSimp_2
  have hPowerSeriesIdentity_7 : infinitePlaceInProof * j₀ / wd ≤ 1 := by
    rw [div_le_one hWdPos, hWLeD]
    have e1 : (m : ℝ) ≤ (m : ℝ) ^ c := le_self_pow₀ (by linarith only [hm2Impl]) (by omega)
    have e2 : 0 < j₀ := by positivity
    have e3Impl := mul_le_mul_of_nonneg_right (hMulEqBy_5.trans e1) e2.le
    linarith only [e3Impl]
  have hS := infinitePlaceLeLog finiteTypeEqSpec iA tA P.monotoneLe_2 (fun α => (hbdImpl α).2.2.2) h1 h0 (r := r) (F := F)
    (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (infinitePlaceInProof := infinitePlaceInProof) (B := ℓ ^ c)
    (top := vr * j₀) (ϑ := β / T) hD rfl rfl hAnalyticOnNhdEqIsOpenBall hWdPos hm0 rfl hValueNonneg_22 hPowerSeriesIdentity_7 (by positivity)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
    (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
    (by rw [Fintype.card_fin]; linarith only [hn])
    ((Finset.Icc ⌈8 * (c : ℝ) * m⌉₊ ⌊(vr * (m : ℝ) ^ 2) ^ 2⌋₊).subtype Nat.Prime)
    (fun Q hQ α => by
      have hPowEqPowBound_6 := (hIccSubtype Q hQ).1
      have hcmImpl : 0 < (c : ℝ) * m := by positivity
      calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
            div_le_div₀ (by linarith only [ha0]) (by have e1 := mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le; linarith only [e1]) (by positivity) hPowEqPowBound_6
        _ = M / c := by rw [← hmM]; field_simp
        _ ≤ _ := (hIABound α).1)
    (div_nonneg hβ.le (by linarith only [hT0Impl])) s
    (fun α Q _ => by
      rw [hsdef]; split_ifs with h
      exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
  have hMulEqExp : ∀ α, r α * a = P.g.β * Real.exp ((tA α : ℝ) * P.g.η) := hAnalyticOnNhdEqIsOpenBall
  simp only [← hMulEqExp] at hI
  have key := hS.trans hI
  simp only [Fintype.card_fin] at key
  have hvm : (m : ℝ) ≤ vr * (m : ℝ) ^ 2 := by nlinarith only [hExpIdentity_10, hm2Impl]
  have valueInProof_5 : vr * (m : ℝ) ^ 2 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by nlinarith only [hvm, hm2Impl]
  have hMulLeT : (m : ℝ) ≤ T := hvm.trans (valueInProof_5.trans hZT)
  have hByIdentity_294 : vr ≤ T := by
    have : vr ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith only [hExpIdentity_10]) (by nlinarith only [hm2Impl])
    linarith only [this, valueInProof_5, hZT]
  have hLogBound_37 : Real.log T ≤ ℓ := P.logBound_34
  have expInProof_155 : (P.L : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.L : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) hByIdentity_294).trans hLogBound_37
  have hCardEqBy_3 : Real.log ((vr * (m : ℝ) ^ 2) ^ 2) ≤ ℓ :=
    (Real.log_le_log (by positivity) hZT).trans hLogBound_37
  obtain ⟨hS0, hS1⟩ := iccBound_2 ⌈8 * (c : ℝ) * m⌉₊ hZ1
  have hlq : Real.log ((P.q₀ : ℕ) : ℝ) ≤ P.L * P.g.η + 3 / m := P.hLogLeAdd
  have hDivLeDivOfNonnegLeftIdentity : 3 / (m : ℝ) ≤ 3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm2Impl
  have hDA := sumLeInfinitePlace (r := r) (nn := fun α => ((finiteTypeEqSpec α).n : ℝ)) (a := a) (infinitePlaceInProof := infinitePlaceInProof) (ℓ := ℓ)
    (lq := Real.log ((P.q₀ : ℕ) : ℝ)) (logNatural := P.L * P.g.η) (m := m) (nb := ((P.naturalInProof_16 + P.b : ℕ) : ℝ)) ha0.le
    (fun α => ⟨by linarith only [(hbdImpl α).1], (hbdImpl α).2.1⟩) P.hLe_19 hLqNonneg hlq
    (by linarith only [hlq, expInProof_155, hDivLeDivOfNonnegLeftIdentity, P.hLe_19]) P.hLogLePow_6 hn hValueNonneg_22
  have hLogBound_74 : ∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) + k * a * ℓ ^ c ≤
      4 * ((∑ α, r α) * infinitePlaceInProof * a) * (P.L * P.g.η + 3 / m) + k * a * (4 * ℓ ^ (c + 2)) := by
    refine le_of_eq_of_le ?_ hDA
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hlg]; push_cast; ring
  have hMulLeOne_4 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.realInProof_17 hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have expInProof_150 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.L := by exact_mod_cast P.monotoneLe_2
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, expInProof_155]
  have hltInProof_2 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have h : (m : ℝ) ^ 4 ≤ (vr * (m : ℝ) ^ 2) ^ 2 := by
      have : (m : ℝ) ^ 2 ≤ vr * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) (by linarith only [hExpIdentity_10])
      nlinarith only [this, hm2Impl]
    have := (Real.log_le_log (by positivity) h).trans hCardEqBy_3
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hY : 16 * (c : ℝ) * (4 + 2 * Real.log m) / m ≤ 48 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [hltInProof_2, P.hLe_19]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 16 * c)
    linarith only [this]
  have hMulDivCancelIdentity : β ≤ j₀ := by rw [hMulLeAdd]; nlinarith only [hExpIdentity_10, hβ]
  exact xLePow_22 hc hk0Impl P.hLe_19 P.hMBound_2 hMulEqFieldSimp_2 ha0 hβ (by linarith only [hMulDivCancelIdentity, hMulEqBy_30, hβ]) hMulLeT
    (fun α => ⟨(hbdImpl α).1, (hbdImpl α).2.1⟩)
    (fun α => ⟨by positivity, by exact_mod_cast (hbdImpl α).2.2.1⟩)
    (fun α => ⟨by positivity, ((hIABound α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, hOneLeSM α Q⟩) hη.le hMulLeOne_4 (by positivity) expInProof_150 P.hLogLePow_4
    (hS0.trans (by linarith only [hZT])) (hS1.trans (by linarith only [hCardEqBy_3])) hLogBound_74
    (le_of_eq (by rw [← hmM]; ring)) key
    (iicLeIcc (by positivity) (by linarith only [hm2Impl]) (by positivity)) hY

end ZeroFreeHalfPlane
