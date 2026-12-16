module
public import P.GaloisPrimeEstimates.TelescopingSums.ExistsPrimesCard
public import P.GaloisPrimeEstimates.ArithmeticDegree.PrimesAdjoinMembershipNEqDepthLeData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CardBound
public import P.GaloisPrimeEstimates.ArithmeticDegree.XLePow
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.InfinitePlaceLeOne
public import P.GaloisPrimeEstimates.ArithmeticDegree.MulEqAdjoinMembership
public import P.GaloisPrimeEstimates.DepthProfiles.OneLeIic

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.SumSubtypeEqSumFilterOneLtDivTheory ZeroFreeHalfPlane.Field.QuantitativeImpl.FinrankEqCardBasisSumSubtypeEqSumTheory

set_option maxHeartbeats 800000 in
theorem oneLePrimes (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : NeZeroMeasurableConditionCondition L)
    (hClosureMembership : AlgebraMapLogCondition L) (hC : CardBelowCondition L) (hR : PrimesCardCondition L) (cardCondition_63 : CardCondition_12 L) :
    ∃ c c' subalgebraMatrixOfReal cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : PairMemDomUpperData L) (m : ℕ) (q₀ : Nat.Primes)
      (P : PrimesAdjoinMembershipNEqDepthLeData w c c' subalgebraMatrixOfReal cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, frobeniusWeight L σ p * Real.log p *
          (regularizedLog ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            regularizedLog (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, hclImpl⟩ := hClosureMembership
  obtain ⟨subalgebraMatrixOfReal, hineq⟩ := existsPrimesCard L hH hC hR cardCondition_63
  obtain ⟨cH, sinInProof_4⟩ := cardBound_6 L hH
  refine ⟨c, c', subalgebraMatrixOfReal, cH, hc, 10 ^ 7 * ((c : ℝ) + subalgebraMatrixOfReal + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, finiteTypeEqSpec, iA, tA, F, infinitePlaceInProof, hk0Impl, hkle, hMulEqFieldSimp_2, hMulEqBy_5, hbdImpl, hAnalyticOnNhdEqIsOpenBall, h1, h0, hIABound, monicInProof_34, modelInProof_49, hFa, hMonotoneEqSubmodule,
    hFtImpl, hsum, hn, hMulLeMulOfNonnegLeftIdentity_2⟩ := hclImpl w m P.ℓ P.sc P.sc₁ P.g P.Lp P.hMBound_3 P.hLe_19 P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.powBoundInProof_17 P.depthLe P.algebraMapLeS P.hLogLeSqrt P.hMBound_2 P.hPowLeM_2 P.hLe_3 P.hPowLeExp P.hExpBound_4
    P.hPowBound_22
  clear hclImpl
  have hm2Impl : (2 : ℝ) ≤ m := P.hLe_19.trans P.hMBound_2
  have hm0 : (0 : ℝ) < m := by linarith only [hm2Impl]
  have hβ := P.g.hValuePos
  have hη := P.g.hValuePos_2
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hmcImpl : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have hq1Impl : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hDPos : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have hd1Impl : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast hDPos
  obtain ⟨hZ1, hMulEqLeSelfPow_3, hZT, hCardEqBy_3, hAlgebraMapIdentity_19, -, -, hExpEqBy_15, hOneLeMul_2, -, hMulLeT, hqAB, hOneLeIffNeZeroIdentity_3, hCardIdentity_39, hPowEqPowPos_11, -, hGLeLamIdentity, hMulLeOne_4,
    expInProof_150, hzmImpl, hlq, hAlgebraMapNonneg, hY⟩ := oneLeLog_16 P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with hAddIdentity_9
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with hVrEqExp
  have hExpIdentity_10 : 2 ≤ vr := P.hExpBound_2
  set j₀ := β * vr with hMulLeAdd
  set wd := j₀ * (m : ℝ) ^ c with hWLeD
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with hZImpl
  have hWdPos : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have hT0Impl : 100 ≤ T := P.sc.tEqLeSelfPowLe
  have hCardIdentity_40 : (4 * Z) ^ Fintype.card w.D ≤ T := P.hCardBound_9
  have hStepEqTop : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.hExpBound_4
  have hPowEqBy_85 : 32 * (c : ℝ) * m ≤ Z := P.hMulLePow
  have : NeZero P.powIdentityMembership := ⟨by omega⟩
  have hLogEqLogNonneg_90 : 0 ≤ Real.log (P.powIdentityMembership : ℝ) := Real.log_nonneg (by exact_mod_cast hOneLeIffNeZeroIdentity_3)
  obtain ⟨algebraMapIffMul, hgq⟩ : ∃ algebraMapIffMul : ℕ → ℕ, ∀ n, algebraMapIffMul n + 1 = P.adjoinMembership n :=
    ⟨fun n => P.adjoinMembership n - 1, fun n => Nat.sub_add_cancel (P.hAdjoinMembershipPos n)⟩
  have hMulBound_24 : ∀ n, (↑(algebraMapIffMul n) + 1 : ℝ) = (P.adjoinMembership n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨hCBound_2, hCNotMemAdjoin, hAlgebraMapLeT⟩ := mulEqAdjoinMembership P hc
  have hLogLeAdd_3 : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((algebraMapIffMul n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) hCardIdentity_39
    rw [hgq]; exact_mod_cast hqAB n hn
  have hByIdentity_64 : w.AlgebraMapCondition_4 cH P.sc₁ P.g P.T' := by
    have h := P.depthLe_2; unfold PairMemDomUpperData.AlgebraMapCondition_4 SubringOrderExponentTestData at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have hJA : ∀ α, Nonempty (w.AtTopMeasureCondition P.sc₁ 1 (algebraMapIffMul (finiteTypeEqSpec α).n + 1) (P.g.icoIndicator (iA α) (tA α))) := by
    intro α
    have hb := hbdImpl α
    rw [← P.g.leRflEqIcoIndicator hb.2.2.2.2.2]
    refine sinInProof_4 w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.hLe_28) (by rw [P.e₁]; exact P.hLe_30) hByIdentity_64
      (by rw [P.G₁]; exact P.hPowBound_29) (by rw [P.τ₁]; exact P.hPowBound_23) (by rw [P.τ₁]; exact P.hLe_29) _ _
      (DepTauCardDepData.measurableConditionOfApply _ (fun i => ?_)) (DepTauCardDepData.ofApply_2 _) (DepTauCardDepData.ofApplyLeOne _) ?_ ?_
    · rw [P.n₁]; unfold TendstoFinsetSumCondition.leRfl; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.hPowLeNatural _ hb.2.2.1
    · rw [P.T₁]; exact hLogLeAdd_3 _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.AtTopMeasureCondition P.sc σ P.powIdentityMembership ((finiteTypeEqSpec α).rangeCardBound (iA α))) := by
    intro α
    have hb := hbdImpl α
    rw [← (finiteTypeEqSpec α).ofApplyIdentity (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine sinInProof_4 w σ P.sc P.g P.T' P.hLe_28 P.hLe_30 P.depthLe_2 P.hPowBound_29 P.hPowBound_23 P.hLe_29 _ _
      (DepTauCardDepData.measurableConditionOfApply _ (fun i => ?_)) (DepTauCardDepData.ofApply_2 _) (DepTauCardDepData.ofApplyLeOne _) ?_ hCardIdentity_39
    · rw [P.n_eq]; unfold TowerConstantsImpl.cardBoundLeRfl TowerConstantsImpl.cardBound_2; dsimp only
      have := (finiteTypeEqSpec α).anti (Nat.zero_le i); have := hb.2.2.1; unfold TowerConstantsImpl.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.hPowBound_27
  have adjoinMembership_3 := fun α => (hJA α).some
  have JB := fun α => (hJB α).some
  obtain ⟨absoluteValueInProof_13, logHeightInProof_8⟩ := hMulLeMulOfNonnegLeftIdentity_2 1 σ P.powIdentityMembership algebraMapIffMul P.hPowBound_25 P.hLogLePow_4
    (fun α => by
      have hb := hbdImpl α
      obtain ⟨hA1, hA2⟩ := P.hPowLeAdjoinMembership (finiteTypeEqSpec α).n hb.2.2.1
      refine ⟨by rw [hMulBound_24]; exact hA1, ?_, by rw [hMulBound_24]; exact hA2⟩
      rw [hgq]; exact hqAB _ hb.2.2.1) adjoinMembership_3 JB
  have htA : ∀ α, tA α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (tA α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := hAnalyticOnNhdEqIsOpenBall α
    linarith only [h2, h3, h4, hStepEqTop, ha0]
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
  have hQPos : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have hSmem : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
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
  have hbig : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (tA α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    topLeMul hc1 hm0 hmM ha0 (hbdImpl α).2.1 (hIABound α).1 (hAnalyticOnNhdEqIsOpenBall α) hQ
  obtain ⟨p₀, hp₀⟩ := qIdentity_5 (L := L) P.hPrimeDiscrEqOne
  have hQs : ∀ Q ∈ P.Qs, ValuationCondition L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (tA α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.hPowStrictBound Q hQ
    refine ⟨P.valuationCondition_7 Q hQ, fun h => ?_, by linarith only [hhi, hMulEqLeSelfPow_3], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, hAlgebraMapIdentity_19]
    · have expInProof_148 := hbig _ (hPowEqBy_85.trans hlo.le) α
      have : 0 ≤ β * Real.exp (tA α * P.g.η) := by positivity
      linarith only [expInProof_148, this]
  have hPs : ∀ p ∈ hbasisInrConst σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.algebraMapInProof < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (tA α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (powIff_3 σ S p).1 hp
    obtain ⟨h32, realInProof_45⟩ := hSmem _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [realInProof_45, hZ1]) _).trans hCardIdentity_40,
      hbig _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.algebraMapInProof ≤ ℓ := P.algebraMapLeS
      have e3Impl : ℓ ≤ m := P.hMBound_2
      linarith only [e2, e3Impl, e1, h32]
    · have := (P.hPowStrictBound _ hmem).1; linarith only [this, realInProof_45]
  have hAddEqProd_3 : ∀ α, algebraMapIffMul (finiteTypeEqSpec α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (finiteTypeEqSpec α).n * P.v₁ :=
    fun α => by rw [hgq, P.hAdjoinMembershipEqProd, P.hProdIdentity]
  have hPowIdentity_234 : ∀ α, P.powIdentityMembership = (algebraMapIffMul (finiteTypeEqSpec α).n + 1) * 2 ^ (P.e (2 * m) - P.e (finiteTypeEqSpec α).n) := fun α => by
    rw [hgq]; exact hCBound_2 _ (hbdImpl α).2.2.1
  have hu : ∀ α, T ^ subalgebraMatrixOfReal * ((q₀ : ℕ) : ℝ) ^ ((((finiteTypeEqSpec α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (finiteTypeEqSpec α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.hCardBound_2 _ (hbdImpl α).2.2.1
  have hv₁ : T ^ subalgebraMatrixOfReal ≤ (P.v₁ : ℝ) := by rw [P.hPowIdentity_3]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (subalgebraMatrixOfReal * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.hProdIdentity]; exact P.hPowLeProd
  have hz1Impl : (Fintype.card w.D : ℝ) * Real.log (P.powIdentityMembership : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.hLogLePow_4 (by positivity)
  have houseCoeff : ((m : ℝ) ^ c') ^ subalgebraMatrixOfReal ≤ β := by rw [← pow_mul]; exact P.addBoundLeMul
  have hCoeffEqBy : 2 * (m : ℝ) ^ c' * a * Real.log (P.powIdentityMembership : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.coeffHeightLePow
  have hLogIdentity_182 : ∀ α, Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) ≤ Real.log (P.powIdentityMembership : ℝ) := fun α => by
    rw [hMulBound_24]; exact (hAlgebraMapLeT _ (hbdImpl α).2.2.1).2
  have hLogIdentity_201 : ∀ α, 0 ≤ Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1 : ℝ) := fun α => by
    rw [hMulBound_24]; exact (hAlgebraMapLeT _ (hbdImpl α).2.2.1).1
  have hValueNonneg_25 : (0 : ℝ) ≤ ℓ := by linarith [P.hLe_19]
  have hContinuousEqContinuousConst : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg hValueNonneg_25 c
  have hX2 : 0 ≤ 2 * a * Real.log (P.powIdentityMembership : ℝ) := mul_nonneg (by positivity) hLogEqLogNonneg_90
  have hRangeEqInfinitePlace_2 : ∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) ≤ k * (2 * a * Real.log (P.powIdentityMembership : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.powIdentityMembership : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le) (hLogIdentity_182 α) (hLogIdentity_201 α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le hContinuousEqContinuousConst : (0 : ℝ) ≤ a * ℓ ^ c)
    have e3Impl : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) hContinuousEqContinuousConst
    linarith only [e1, e2, e3Impl, hRangeEqInfinitePlace_2, hCoeffEqBy]
  have hbal : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) hContinuousEqContinuousConst : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.powIdentityMembership : ℝ) := mul_nonneg (by positivity) hLogEqLogNonneg_90
    have e3Impl : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) hContinuousEqContinuousConst
    linarith only [e1, e2, e3Impl, hCoeffEqBy]
  have hMulDivCancelIdentity : β ≤ j₀ := by rw [hMulLeAdd]; nlinarith only [hExpIdentity_10, hβ]
  have hABound_5 : β ≤ a := by linarith only [hMulDivCancelIdentity, hMulEqBy_30, hβ]
  have hMulEqBy_69 : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [hT0Impl])
    linarith only [this, hABound_5, ha0]
  have hMulEqBy_113 : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left hOneLeMul_2 hβ.le
    linarith only [this, hStepEqTop, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.depthLe_3 P.hPowBound_8 σ q₀ p₀ hp₀
    P.hPrimeDiscrEqOne P.hSubalgebraBound (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.hPowBound_22) P.Lp finiteTypeEqSpec iA tA
    P.monotoneLe_2 P.hExpLeMul (fun α => (hbdImpl α).2.2.2) h1 h0 (fun α => (hbdImpl α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (finiteTypeEqSpec α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (finiteTypeEqSpec α).n)) P.v₁ (fun α => algebraMapIffMul (finiteTypeEqSpec α).n + 1)
    P.powIdentityMembership ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) hAddEqProd_3 hPowIdentity_234 hu hv₁ hN₀ hz1Impl P.hCardBound_8 adjoinMembership_3 JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ absoluteValueInProof_13 logHeightInProof_8 (one_le_pow₀ (by linarith)) houseCoeff hDA hbal (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hm2Impl]))) (hbasisInrConst σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => hOneLeSM α p.1.P) (fun p => div_nonneg (by positivity) (hQPos _).le) (2 * a) hMulEqBy_69 hMulEqBy_113
    (fun α => le_of_eq_of_le (hAnalyticOnNhdEqIsOpenBall α).symm (mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le))
  have hMulEqExp : ∀ α, r α * a = P.g.β * Real.exp ((tA α : ℝ) * P.g.η) := hAnalyticOnNhdEqIsOpenBall
  simp only [← hMulEqExp, Fintype.card_fin] at hI
  let subgroupEquiv : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.leRfl (iA α) (tA α)).mvPolynomialInProof_4 (r α * a) (s α Q) (Q : ℕ) +
    ((finiteTypeEqSpec α).cardBoundLeRfl (iA α)).mvPolynomialInProof_4 (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.algebraMapInProof ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    subalgebraMatrixOfReal * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * subgroupEquiv Q ≤
      (∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.algebraMapInProof ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := sumEqLog w σ S subgroupEquiv
    have e2 := sumEqLog w σ S HH
    calc _ = ∑ p ∈ hbasisInrConst σ S, w.logCard p * subgroupEquiv p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ hbasisInrConst σ S, w.logCard p * HH p.1.P +
          k * (10 ^ 4 * w.algebraMapInProof ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.hProdIdentity] at hI'
  let submoduleZMod_8 : Nat.Primes → ℝ := fun Q => regularizedLog ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    regularizedLog (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let symSigma : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((finiteTypeEqSpec α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have hValueNonneg_22 : 0 ≤ infinitePlaceInProof := le_trans (div_nonneg hm0.le hContinuousEqContinuousConst) hMulEqFieldSimp_2
  have hPowerSeriesIdentity_7 : infinitePlaceInProof * j₀ / wd ≤ 1 := infinitePlaceLeOne hc hm2Impl (by positivity) hMulEqBy_5
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * infinitePlaceInProof * a * (Real.log (Q : ℕ) * submoduleZMod_8 Q) - Real.log (Q : ℕ) * symSigma Q ≤
      Real.log (Q : ℕ) * subgroupEquiv Q := by
    intro Q hQ
    have hPowEqPowBound_6 : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (hSmem Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := infinitePlaceLeLog finiteTypeEqSpec iA tA P.monotoneLe_2 (fun α => (hbdImpl α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (infinitePlaceInProof := infinitePlaceInProof)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl hAnalyticOnNhdEqIsOpenBall hWdPos hm0 rfl hValueNonneg_22 hPowerSeriesIdentity_7 hContinuousEqContinuousConst
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (hbdImpl α).2.1 ha0.le; linarith only [e1])
                (by positivity) hPowEqPowBound_6
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (hIABound α).1)
      (div_nonneg hβ.le (by linarith only [hT0Impl])) s
      (fun α Q' _ => by
        rw [hsdef]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have hsh : ∀ Q : Nat.Primes, 0 ≤ frobeniusWeight L σ (Q : ℕ) ∧ frobeniusWeight L σ (Q : ℕ) ≤ 1 :=
    fun Q => valueNonneg_112 σ _
  have hSEqRange : (∑ α, r α) * infinitePlaceInProof * a * ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * submoduleZMod_8 Q -
      ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * symSigma Q ≤
      ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * subgroupEquiv Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (hsh Q).1
    calc _ = frobeniusWeight L σ (Q : ℕ) * ((∑ α, r α) * infinitePlaceInProof * a * (Real.log (Q : ℕ) * submoduleZMod_8 Q) -
          Real.log (Q : ℕ) * symSigma Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hRHSImpl : ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.algebraMapInProof ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        subalgebraMatrixOfReal * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (hsh Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.hLogBound_25
    gcongr
  have hX := iicLeIcc_2 (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := frobeniusWeight L σ) (by positivity) (by linarith only [hm2Impl]) (by positivity) (fun p => valueNonneg_112 σ p)
  obtain ⟨hRangeIdentity_6, hPadicAlgCl⟩ := iccBound_2 ⌈8 * (4 * (c : ℝ)) * m⌉₊ hZ1
  have hS0 : ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (hsh Q).2) ?_
    linarith only [hRangeIdentity_6, hZT]
  have hS1 : ∑ Q ∈ S, frobeniusWeight L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (hsh Q).2) (hQPos Q).le) ?_
    linarith only [hPadicAlgCl, hCardEqBy_3]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast hPowEqPowPos_11
  have hLamIdentityNonneg : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have hLogBound_80 : ∑ α, r α * a * Real.log (↑(algebraMapIffMul (finiteTypeEqSpec α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((finiteTypeEqSpec α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (subalgebraMatrixOfReal : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(hbdImpl α).1]) ha0.le)) le_rfl
    rw [hMulBound_24]; exact hCNotMemAdjoin _ (hbdImpl α).2.2.1
  have hLqNonneg : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg hq1Impl
  refine (PowMulHTTheory.xLePow_18 (Ps := S) (sh := fun Q => frobeniusWeight L σ (Q : ℕ)) (r := r)
    (n := fun α => ((finiteTypeEqSpec α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := submoduleZMod_8) (infinitePlaceInProof := infinitePlaceInProof) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := subalgebraMatrixOfReal) (algebraMapInProof := w.algebraMapInProof)
    (lamIdentity := Real.log (P.N₀ : ℝ)) hc hk0Impl P.hLe_19 P.hMBound_2 hMulEqFieldSimp_2 ha0 hβ hABound_5 hMulLeT
    (fun α => ⟨(hbdImpl α).1, (hbdImpl α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (hbdImpl α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((hIABound α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((hIABound α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, hOneLeSM α Q⟩) hsh hη.le hMulLeOne_4 (by positivity) expInProof_150 (by positivity) hzmImpl hd1Impl hLqNonneg hlq
    (by positivity) hAlgebraMapNonneg P.algebraMapLeS hLamIdentityNonneg hGLeLamIdentity hS0 hS1 hLogBound_80 (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact hSEqRange.trans (hI'.trans (add_le_add (add_le_add le_rfl hRHSImpl) le_rfl))

end ZeroFreeHalfPlane.Field.QuantitativeImpl
