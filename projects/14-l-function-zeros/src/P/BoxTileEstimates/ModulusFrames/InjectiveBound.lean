module
public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.ZModMemCard
public import P.BoxTileEstimates.ModulusFrames.SnocCastSuccLastCases

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem injectiveBound_5 (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (ch : Finset σ) (q' : σ → ℕ), (∀ α, 1 ≤ q' α) →
      (∀ α ∈ ch, (q' α : ℝ) * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∃ (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), (m : ℝ) ≤ z ∧ Function.Injective Q ∧
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) ∧ ∑ j, Real.log (Q j) ≤ 2 * z ∧
      (∀ j, A j = ch.filter fun α => ((∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ) : ℕ) : ℝ) * sc.T * q' α *
        (g.β * sc.T) ^ (2 * c') ≤ q α) ∧
      (∀ j, ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
        N * ∑ α ∈ A j, rangeIoi_8 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.rootInProof_3 (Q j) (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω (Q j) (A j) X)) ∧
      ∀ α ∈ ch, (univFilter_6 Q A α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α ∧
        Real.log (q α) - Real.log (q' α) - (2 * c' + 1) * Real.log (g.β * sc.T) ≤ Real.log (univFilter_6 Q A α) := by
  obtain ⟨c0, hc0⟩ := zModMemCard hH
  refine ⟨max c0 4, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' hOneLeIffNeZeroIdentity_2 hch
  have hCoeffEqPosOfNeZero : c0 ≤ c' := le_trans (le_max_left _ _) hc'
  have hc4Impl : 4 ≤ c' := le_trans (le_max_right _ _) hc'
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have hPowBoundIdentity_2 := hm.hOneLeZ
  have hSBound_3 : (100 : ℝ) ≤ S := hPowBoundIdentity_2.trans hm.mulLeDim
  have mvPolynomialInProof_11 : S ^ 4 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc4Impl).trans hm.hPowBound_19
  have h8Impl : (100 : ℝ) ^ 4 ≤ sc.T := (pow_le_pow_left₀ (by norm_num) hSBound_3 4).trans mvPolynomialInProof_11
  have subgroupInProof_18 : (4 * 10 ^ 6 : ℝ) ≤ sc.T := by norm_num at h8Impl ⊢; linarith
  have hr := hm.logBound
  simp only [ParWidthFactorialBoundTestData, SubringOrderExponentTestData] at hr
  have logInProof_149 : sc.T ^ c' ≤ g.β := hr.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ sc.T)).trans logInProof_149
  have hcoordEach_2 : 1 ≤ Real.log (sc.T / 4) := by
    have he := Real.exp_one_lt_d9
    have := Real.log_le_log (Real.exp_pos 1) (by linarith : Real.exp 1 ≤ sc.T / 4)
    rwa [Real.log_exp] at this
  have hLogEqBy_91 : S * Real.log sc.T ≤ sc.T / 8 := by
    have hS2 : (256 : ℝ) ≤ S ^ 2 := by nlinarith
    have hLogEqBy_28 : (16 * S) ^ 2 ≤ sc.T := by
      calc (16 * S) ^ 2 = 256 * S ^ 2 := by ring
        _ ≤ S ^ 2 * S ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg S)
        _ = S ^ 4 := by ring
        _ ≤ sc.T := mvPolynomialInProof_11
    have hsq : 16 * S ≤ Real.sqrt sc.T := (le_abs_self _).trans (Real.abs_le_sqrt hLogEqBy_28)
    have hSqrtNonnegIdentity_5 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 hT0Impl
    have hLogBound_37 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hSqrtNonnegIdentity_5
      rw [Real.log_sqrt hT0Impl.le] at h1
      linarith
    have hss := Real.mul_self_sqrt hT0Impl.le
    calc S * Real.log sc.T ≤ S * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left hLogBound_37 (by linarith)
      _ ≤ (Real.sqrt sc.T / 16) * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Real.sqrt sc.T * Real.sqrt sc.T / 8 := by ring
      _ = sc.T / 8 := by rw [hss]
  generalize starProjectionInProof : (g.β * sc.T) ^ (2 * c') = u at hch ⊢
  have hu : 1 ≤ u := by
    rw [← starProjectionInProof]
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hAddBound_15 (by linarith))
  have hG : ∀ (A : Finset σ) (Ps : Finset Nat.Primes), Ps ⊆ primesInProof_8 (sc.T / 4) sc.T →
      sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P → ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1),
        IsUniformLocal (fun ω k => X k ω) →
        N * ∑ α ∈ A, rangeIoi_8 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
          w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) :=
    fun A Ps hPs hENNRealGt => hc0 c' hCoeffEqPosOfNeZero w hw sc g S z hm σ N a q Ω hfr J A Ps hPs hENNRealGt
  obtain ⟨m, Q, hgood, hend⟩ := InjectiveOfSubsingletonProdLeProdTheory.matrixIdentity_54 ch sc.T u z S q q' _ hT0Impl hcoordEach_2 hu hOneLeIffNeZeroIdentity_2
    hfr.hCardBound hm.mulLeDim hLogEqBy_91 (fun E hE => primesBound_3 subgroupInProof_18 E hE) hG
  have hleInProof : ∀ j, sc.T / 4 ≤ ((Q j : ℕ) : ℝ) ∧ ((Q j : ℕ) : ℝ) ≤ sc.T :=
    fun j => InjectiveOfSubsingletonProdLeProdTheory.xBound_11 hT0Impl.le (hgood.mem j)
  have hLogLePow_12 : ∀ j, 1 ≤ Real.log ((Q j : ℕ) : ℝ) :=
    fun j => hcoordEach_2.trans (Real.log_le_log (by linarith) (hleInProof j).1)
  have hLiouvilleIdentity_2 := InjectiveOfSubsingletonProdLeProdTheory.logLeZ hT0Impl.le hu hOneLeIffNeZeroIdentity_2 hfr.hCardBound (by linarith)
    (fun j => (hleInProof j).2) hgood.ne
  have hpp : ∀ j : Fin m, (∏ i ∈ Finset.univ.filter (· < j), (Q i : ℕ)) = InjectiveOfSubsingletonProdLeProdTheory.pp Q j :=
    InjectiveOfSubsingletonProdLeProdTheory.univIdentity_53 Q
  refine ⟨m, Q, fun j => InjectiveOfSubsingletonProdLeProdTheory.filterInProof_24 ch sc.T u q q' Q j, ?_, hgood.inj, hleInProof, ?_,
    fun j => ?_, hgood.mvPolynomialInProof_4, ?_⟩
  · have := InjectiveOfSubsingletonProdLeProdTheory.logBound_257 Q hLogLePow_12 m le_rfl
    linarith
  · have hsum : ∑ j, Real.log ((Q j : ℕ) : ℝ) = Real.log (InjectiveOfSubsingletonProdLeProdTheory.pp Q m) := by
      rw [InjectiveOfSubsingletonProdLeProdTheory.prodIdentity_91 Q, Nat.cast_prod, Real.log_prod]
      intro i _
      exact_mod_cast (Q i).2.pos.ne'
    rw [hsum]
    linarith
  · ext α
    simp only [InjectiveOfSubsingletonProdLeProdTheory.filterInProof_24, Finset.mem_filter, hpp]
  · intro α hα
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have hCastPosIdentity_2 : (0 : ℝ) < q' α := by exact_mod_cast hOneLeIffNeZeroIdentity_2 α
    have hu0 : 0 < u := by linarith
    have monicInProof_34 : ∃ j, ¬ ((InjectiveOfSubsingletonProdLeProdTheory.pp Q j : ℝ) * sc.T * q' α * u ≤ q α) := ⟨m, hend α hα⟩
    have hk : ¬ ((InjectiveOfSubsingletonProdLeProdTheory.pp Q (Nat.find monicInProof_34) : ℝ) * sc.T * q' α * u ≤ q α) :=
      Nat.find_spec monicInProof_34
    have injRingHom : Nat.find monicInProof_34 ≤ m := Nat.find_min' monicInProof_34 (hend α hα)
    have hlt : ∀ j < Nat.find monicInProof_34, (InjectiveOfSubsingletonProdLeProdTheory.pp Q j : ℝ) * sc.T * q' α * u ≤ q α :=
      fun j hj => not_not.1 (Nat.find_min monicInProof_34 hj)
    have hanti : ∀ i j, i ≤ j → (InjectiveOfSubsingletonProdLeProdTheory.pp Q j : ℝ) * sc.T * q' α * u ≤ q α →
        (InjectiveOfSubsingletonProdLeProdTheory.pp Q i : ℝ) * sc.T * q' α * u ≤ q α := fun i j hij subfieldInProof_128 =>
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast InjectiveOfSubsingletonProdLeProdTheory.unfoldProdLeProdOfSubsetOfOneLeLe Q hij) hT0Impl.le) hCastPosIdentity_2.le) hu0.le) subfieldInProof_128
    generalize Nat.find monicInProof_34 = k at hk injRingHom hlt
    have hprodImpl : univFilter_6 Q (fun j => InjectiveOfSubsingletonProdLeProdTheory.filterInProof_24 ch sc.T u q q' Q j) α =
        InjectiveOfSubsingletonProdLeProdTheory.pp Q k := by
      unfold univFilter_6 InjectiveOfSubsingletonProdLeProdTheory.pp
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, InjectiveOfSubsingletonProdLeProdTheory.filterInProof_24, hα]
      constructor
      · intro hj
        by_contra h
        push_neg at h
        exact hk (hanti k j h hj)
      · intro hj
        exact hlt j hj
    rw [hprodImpl]
    have hp0 : (0 : ℝ) < InjectiveOfSubsingletonProdLeProdTheory.pp Q k := by exact_mod_cast InjectiveOfSubsingletonProdLeProdTheory.valuePos_151 Q k
    constructor
    · rcases Nat.eq_zero_or_pos k with hk0Impl | hk0Impl
      · subst hk0Impl
        simpa [InjectiveOfSubsingletonProdLeProdTheory.pp] using hch α hα
      · have hF := hlt (k - 1) (by omega)
        have hs := InjectiveOfSubsingletonProdLeProdTheory.addEqMul_34 Q (j := k - 1) (by omega)
        rw [Nat.sub_add_cancel hk0Impl] at hs
        rw [hs, Nat.cast_mul]
        have hp1 : (0 : ℝ) ≤ InjectiveOfSubsingletonProdLeProdTheory.pp Q (k - 1) := by positivity
        exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hleInProof _).2 hp1) hCastPosIdentity_2.le) hu0.le) hF
    · push_neg at hk
      have differentiableOnEqExp := Real.log_lt_log hq0Impl hk
      rw [Real.log_mul (mul_pos (mul_pos hp0 hT0Impl) hCastPosIdentity_2).ne' hu0.ne',
        Real.log_mul (mul_pos hp0 hT0Impl).ne' hCastPosIdentity_2.ne', Real.log_mul hp0.ne' hT0Impl.ne', ← starProjectionInProof,
        Real.log_pow] at differentiableOnEqExp
      have hPowBound_72 : Real.log sc.T ≤ Real.log (g.β * sc.T) :=
        Real.log_le_log hT0Impl (le_mul_of_one_le_left hT0Impl.le hAddBound_15)
      push_cast at differentiableOnEqExp
      linarith

end ArtinLSeries
