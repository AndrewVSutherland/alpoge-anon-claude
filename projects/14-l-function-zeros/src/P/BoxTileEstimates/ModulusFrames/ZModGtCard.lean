module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.ModulusFrames.ExistsSubmoduleNeZero
public import P.BoxTileEstimates.ModulusFrames.RangeFilter
public import P.BoxTileEstimates.ModulusFrames.ScIdentity
public import P.BoxTileEstimates.ModulusFrames.ZModGtSqrt
public import P.BoxTileEstimates.ModulusFrames.LogLeSpan
public import P.BoxTileEstimates.ModulusFrames.ValueEqZero
public import P.BoxTileEstimates.ModulusFrames.PowBound
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.MatrixEqZero

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction MeasurableSetIocIndicatorTheory DivInvEqMulDivDivTheory

set_option maxHeartbeats 800000 in
theorem zModGtCard_3 (hH : NeZeroMeasurableConditionCondition) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 3 ≤
        ∑ P ∈ Ps, Real.log P * (w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) -
          N * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2)) := by
  obtain ⟨hSqrt_36, c₀, hG⟩ := existsSubmoduleNeZero_2 hH
  obtain ⟨hSqrt_37, cN, hCNImpl⟩ := zModGtSqrt hH 10
  obtain ⟨subringInProof_20, hJImpl⟩ := scIdentity_6 hH c₀ cN
  refine ⟨hSqrt_36 + 2 * hSqrt_37 + 33, subringInProof_20 + c₀ + cN + 1, ?_⟩
  intro c' hc' w hiso sc g S z hM σ _ _ N a q Ω _ hF J A Ps hPs X hX
  have hSBound_3 : (100 : ℝ) ≤ S := hM.hOneLeZ.trans hM.mulLeDim
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hPowBound_72 : sc.T ^ c' ≤ g.β := hM.logBound.2.2.2.1
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hPowBound_72
  have hLogEqLogNonneg_15 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hLogEqSumNonneg : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => hLogEqLogNonneg_15 P
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    subst hA
    have hc : Fintype.card σ = 0 := Fintype.card_eq_zero
    have h0 : ∀ P : Nat.Primes, w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P ∅ X) = 0 := by
      intro P
      rw [valueEqZero_466 w N J X]
      exact boundedDegreeMvPolynomial_7 w P _
    simp [h0, hc]
  obtain ⟨α₀⟩ := hσ
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) hF.posCardLe
  have hSumMemSupport_2 : 1 ≤ N := by exact_mod_cast hN1
  have cardInProof_125 : (N : ℝ) ≤ sc.T := hF.expBound_3.trans (by
    calc sc.T ^ (1 / 10 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hcard1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  set M : ℝ := ((Fintype.card σ * N : ℕ) : ℝ) with hMdefImpl
  have hMc : M = (Fintype.card σ : ℝ) * N := by rw [hMdefImpl]; push_cast; ring
  have hM1 : (1 : ℝ) ≤ M := by rw [hMc]; nlinarith
  have hNM : (N : ℝ) ≤ M := by rw [hMc]; nlinarith
  have phiInProof_4 : (A.card : ℝ) * N ≤ M := by
    rw [hMc]
    have : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    nlinarith
  have hLogBound_37 : Real.log sc.T ≤ z := by
    have hOneBound_33 : (1 : ℝ) ≤ Ω α₀ := by
      have hNeInProof : Ω α₀ ≠ 0 := fun h => by
        have hd := hF.hDvd α₀
        rw [h, zero_dvd_iff] at hd
        exact NeZero.ne (q α₀) hd
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNeInProof
    have hPowEqLeTrans_14 : sc.T ≤ q α₀ := calc
      sc.T = sc.T ^ 1 := (pow_one _).symm
      _ ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) (by omega)
      _ = sc.T ^ c' * 1 := (mul_one _).symm
      _ ≤ sc.T ^ c' * Ω α₀ := by gcongr
      _ ≤ q α₀ := hF.hPowBound_42 α₀
    exact (Real.log_le_log (by linarith) hPowEqLeTrans_14).trans (hF.hCardBound α₀)
  have hCoeffMemS : z ≤ S := hM.mulLeDim
  have hPowBoundIdentity_2 : (100 : ℝ) ≤ z := hM.hOneLeZ
  have hnz : (sc.n : ℝ) ≤ z := hM.addBound_6
  have hWithZeroIdentity_2 : Real.exp (g.K * g.η) ≤ 2 := hM.expBound_4
  have hProtected : g.η ≤ (z ^ 3)⁻¹ := hM.hLe_3
  set L : ℕ := ⌈S ^ 7⌉₊ with hLdef
  have hL1Impl : S ^ 7 ≤ L := Nat.le_ceil _
  have hPowBound_77 : (1 : ℝ) ≤ S ^ 7 := one_le_pow₀ hS1
  have hL2 : (L : ℝ) ≤ 2 * S ^ 7 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ S ^ 7 by positivity)
    linarith
  have frameInProof_14 : S ^ 6 ≤ (L : ℝ) := (pow_le_pow_right₀ hS1 (by norm_num)).trans hL1Impl
  have hLogEqLogNonneg_39 : (1 : ℝ) ≤ L := hPowBound_77.trans hL1Impl
  have hAbsPosIdentity : (0 : ℝ) < L := by linarith
  have hSqrt_16 : 1 ≤ L := by exact_mod_cast hLogEqLogNonneg_39
  obtain ⟨sc', hn', hT', hY', hM0Impl, hMN, scInProof_8, valuationAlgebraMap_5⟩ := hJImpl c' (by omega) w sc g S z hM σ N a q Ω hF J L hL1Impl hL2
  set t := expInProof_25 sc g with htdef
  have ht0Impl : 0 ≤ t := by
    simp only [htdef, expInProof_25]
    have := g.hValuePos
    positivity
  have ht2Impl : t ≤ 2 * z * g.β := by
    simp only [htdef, expInProof_25]
    have := g.hValuePos
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 := by gcongr
      _ = 2 * z * g.β := by ring
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have hlev : ∀ (l : Fin L) α, MeasurableCondition sc.n (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof ∧
      g.LamCondition (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof ∧
      ∀ m μ, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ ≤ 1 :=
    fun l α => measurableConditionLeOne_4 (J α).of_applyInProof (hF.tiles α) (hθ l)
  have hqc : ∀ k : ℕ, k ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q α := by
    intro k hk α
    have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
    have hpowImpl : (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ logInProof_149 hk
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY0Impl | hY0Impl
    · exact le_trans (mul_le_mul_of_nonneg_left hpowImpl hY0Impl) (hF.oneBound_36 α)
    · have : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY0Impl.le (by positivity)
      exact this.trans (Nat.cast_nonneg _)
  have depInProof_134 : ∀ l : Fin L,
      Frame c' sc' g S z N (fun α => (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof) q Ω :=
    fun l => ⟨hF.card_le, hF.posCardLe, by rw [hT']; exact hF.expBound_3, fun α => (hlev l α).2.1,
      by rw [hY', hn', hT']; exact hF.oneBound_36, hF.hCardBound, hF.hDvd, by rw [hT']; exact hF.hPowBound_42,
      by rw [hT']; exact hF.hMulLeExp_2⟩
  have htd : expInProof_25 sc' g = t := by simp only [htdef, expInProof_25, hn']
  have hScEqLeTrans_4 : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc'.T := by rw [hT']; exact hPs
  let ν : ArithmeticGaussianGeometry.CharZeroInjectiveCondition w.A := ⟨Ps, fun P => (w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X),
    fun P => ((w.A.pl P).integralIdentityIdentity (w.fderivBound N t Ω P A X) (w.fderivBound N t Ω P A X)).2.1⟩
  have hbs : ∀ y : w.A.M.F, boundedDegreeMembership ν y = ∑ P ∈ Ps, Real.log P * w.rootInProof_3 P y (w.fderivBound N t Ω P A X) :=
    fun y => rfl
  set logInProof_192 := ∑ P ∈ Ps, Real.log P with logInProof_189
  have subgroupInProof_125 : ∀ l : Fin L, -(2 * M * g.β * S ^ hSqrt_36) - logInProof_192 * M * g.β / S ^ 4 ≤
      boundedDegreeMembership ν (w.spanUniv_7 N (fun α => scInProof_8 α l) X) -
        logInProof_192 * (N * ∑ α ∈ A, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2) := by
    intro l
    have h := hG c' (by omega) w hiso sc' g S z hM0Impl σ N
      (fun α => rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)) q Ω (depInProof_134 l) (fun α i => rfl)
      (fun α i => by rw [hn']; exact rangeFilterLeN _ _ _ _ _) (fun α => scInProof_8 α l) A Ps hScEqLeTrans_4 X hX
    rw [htd] at h
    have e : ∑ P ∈ Ps, Real.log P * (w.rootInProof_3 P (w.spanUniv_7 N (fun α => scInProof_8 α l) X) (w.fderivBound N t Ω P A X) -
        N * ∑ α ∈ A, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2) =
        boundedDegreeMembership ν (w.spanUniv_7 N (fun α => scInProof_8 α l) X) -
          logInProof_192 * (N * ∑ α ∈ A, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2) := by
      rw [hbs, logInProof_189, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun P _ => by ring
    linarith
  have absoluteValueInProof_14 : ∀ l : Fin L, w.IsHomogeneousSubalgebraCondition (w.spanUniv_7 N (fun α => scInProof_8 α l) X) (2 * N * S ^ hSqrt_37)
      (2 * N * g.β * S ^ hSqrt_37) (2 * Real.sqrt N * (S ^ 10)⁻¹) := by
    intro l
    exact hCNImpl w sc' g S z hMN σ hF.card_le _ (fun α => (hlev l α).2.1) q
      (by rw [hY', hn', hT']; exact hqc cN (by omega)) hF.hCardBound (fun α => scInProof_8 α l) N hSumMemSupport_2
      (by rw [hT']; exact cardInProof_125) X hX
  have hz0Impl : (0 : ℝ) < z := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have filterInProof_54 : (0 : ℝ) < g.β := g.hValuePos
  have hAevalNeZero_3 : ∀ P ∈ Ps, (w.fderivBound N t Ω P A X).firstMoment = 0 ∧
      radius (w.fderivBound N t Ω P A X) ≤ 4 * S ^ 2 * g.β * Real.sqrt M := by
    intro P hP
    obtain ⟨h0, h1⟩ := fderivBoundIdentity w N ht0Impl Ω P A X hX hF.hCardBound
    refine ⟨h0, h1.trans ?_⟩
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have hLogLeS : Real.log P ≤ z := (Real.log_le_log (by linarith) (hPs P hP).2).trans hLogBound_37
    have hinImpl : (N : ℝ) * A.card * (Real.log P + z) ≤ M * (2 * S) := by
      have h2 : Real.log P + z ≤ 2 * S := by linarith
      have h3 : 0 ≤ Real.log P + z := by linarith [hLogEqLogNonneg_15 P]
      calc (N : ℝ) * A.card * (Real.log P + z) = (A.card * N) * (Real.log P + z) := by ring
        _ ≤ M * (2 * S) := mul_le_mul phiInProof_4 h2 h3 (by linarith)
    have hs2Impl : Real.sqrt (2 * S) ≤ 2 * S := by
      calc Real.sqrt (2 * S) ≤ Real.sqrt ((2 * S) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * S := Real.sqrt_sq (by linarith)
    calc t * Real.sqrt (N * A.card * (Real.log P + z)) ≤ (2 * z * g.β) * Real.sqrt (M * (2 * S)) :=
          mul_le_mul ht2Impl (Real.sqrt_le_sqrt hinImpl) (Real.sqrt_nonneg _) (by positivity)
      _ = (2 * z * g.β) * (Real.sqrt M * Real.sqrt (2 * S)) := by rw [Real.sqrt_mul (by linarith)]
      _ ≤ (2 * S * g.β) * (Real.sqrt M * (2 * S)) :=
          mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left hs2Impl (Real.sqrt_nonneg _))
            (by positivity) (by positivity)
      _ = 4 * S ^ 2 * g.β * Real.sqrt M := by ring
  have htwImpl : suppLog_2 ν ≤ logInProof_192 * (4 * S ^ 2 * g.β * Real.sqrt M) := by
    have htsImpl : suppLog_2 ν = ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) L2Point.o := by
      simp only [suppLog_2, ν]
    rw [htsImpl, logInProof_189, Finset.sum_mul]
    refine Finset.sum_le_sum fun P hP => ?_
    have hd : dist ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) L2Point.o = radius (w.fderivBound N t Ω P A X) := by
      rw [(w.A.pl P).distIdentity_5, yIdentity_5 (hAevalNeZero_3 P hP).1]
    rw [hd]
    exact mul_le_mul_of_nonneg_left (hAevalNeZero_3 P hP).2 (hLogEqLogNonneg_15 P)
  have hValueNonneg_99 : 0 ≤ suppLog_2 ν := valueNonneg_25 ν
  have hValueNonneg : (0 : ℝ) < (S ^ 10)⁻¹ := by positivity
  have hδ1 : (S ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
  have hR1 : (1 : ℝ) ≤ 2 * N * S ^ hSqrt_37 := by
    have h1 : (1 : ℝ) ≤ N * S ^ hSqrt_37 := one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hS1)
    linarith
  have hsplit := logLeSpan w (Finset.univ : Finset (Fin L)) (N := L) (by simp)
    (fun l => w.spanUniv_7 N (fun α => scInProof_8 α l) X) (fun l _ => valueEqZero_697 w N _ X hX)
    (fun _ => 2 * N * g.β * S ^ hSqrt_37) (fun _ => 2 * Real.sqrt N * (S ^ 10)⁻¹) (fun l _ => absoluteValueInProof_14 l)
    hValueNonneg hδ1 hR1 ν
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
  obtain ⟨Y', updateLimUnder⟩ : ∃ Y', Y' = boxSum Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.spanUniv_7 N (fun α => scInProof_8 α l) X :=
    ⟨_, rfl⟩
  obtain ⟨bbImpl, hSpanUniv_3⟩ : ∃ bbImpl, bbImpl = boundedDegreeMembership ν (boxSum Finset.univ fun l : Fin L => w.spanUniv_7 N (fun α => scInProof_8 α l) X) :=
    ⟨_, rfl⟩
  have hMulIdentity_362 : boundedDegreeMembership ν Y' = (L : ℝ)⁻¹ * bbImpl := by
    have hMulDivLeftCommIdentity : Y' = (L : ℝ≥0)⁻¹ • boxSum Finset.univ (fun l : Fin L => w.spanUniv_7 N (fun α => scInProof_8 α l) X) := by
      rw [updateLimUnder]; exact (ZeroFreeHalfPlane.spanIdentity_3 _ _ _).symm
    rw [hMulDivLeftCommIdentity, hSpanUniv_3, hbs, hbs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    have h := (w.A.pl P).natAbsEqMul ((L : ℝ≥0)⁻¹) 0
      (boxSum Finset.univ (fun l : Fin L => w.spanUniv_7 N (fun α => scInProof_8 α l) X)) ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X))
    rw [L2Filtration.natAbsEqX] at h
    simp only [PairMemDomUpperData.rootInProof_3]
    rw [h]
    push_cast
    ring
  have hMStrictBound_2 : (w.spanUniv_7 N J X).firstMoment = 0 := valueEqZero_697 w N J X hX
  have hMBound_7 : Y'.firstMoment = 0 := by
    rw [updateLimUnder]; exact spanEqZero_16 w _ _ _ (fun l _ => valueEqZero_697 w N _ X hX)
  have hlip : boundedDegreeMembership ν Y' - boundedDegreeMembership ν (w.spanUniv_7 N J X) ≤ dist (w.spanUniv_7 N J X) Y' * suppLog_2 ν := by
    rw [hbs, hbs, ← Finset.sum_sub_distrib]
    show _ ≤ _ * ∑ P ∈ Ps, Real.log P * dist ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) L2Point.o
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    have h := subLeDist_6 (w.A.pl P) hMStrictBound_2 hMBound_7 (ν.integralIdentity P)
    have h' := (abs_le.mp h).1
    simp only [PairMemDomUpperData.rootInProof_3]
    have hl := hLogEqLogNonneg_15 P
    calc Real.log P * (w.A.pl P).b Y' ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) -
          Real.log P * (w.A.pl P).b (w.spanUniv_7 N J X) ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) =
          Real.log P * ((w.A.pl P).b Y' ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) -
            (w.A.pl P).b (w.spanUniv_7 N J X) ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X))) := by ring
      _ ≤ Real.log P * (dist (w.spanUniv_7 N J X) Y' * dist ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) L2Point.o) :=
          mul_le_mul_of_nonneg_left (by rw [← neg_sub]; exact neg_le.mpr h') hl
      _ = dist (w.spanUniv_7 N J X) Y' * (Real.log P * dist ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X)) L2Point.o) := by ring
  have hnr : dist (w.spanUniv_7 N J X) Y' ≤ Real.sqrt M / S ^ 6 := by
    have := valuationAlgebraMap_5 X hX
    rw [← updateLimUnder] at this
    rw [hMc]
    exact this
  have hValueNonneg_21 : 0 ≤ g.η := g.hValuePos_2.le
  have hOneBound_22 : 0 ≤ 1 - g.η := by linarith [g.hLe_3]
  have hE0 : 0 ≤ Real.exp (g.K * g.η) - 1 := by
    have h1 := Real.add_one_le_exp (g.K * g.η)
    have h2 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) hValueNonneg_21
    linarith
  have hSphereMembership : ∀ α, (L : ℝ) * (rangeIoi_8 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) ≤
      ∑ l : Fin L, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2 := by
    intro α
    have hd := rangeBound_28 (g := g) (J α).of_applyInProof (hF.tiles α) (J α).le_one hSqrt_16
    have hd1Impl := expBound_142 (g := g) (J α).of_applyInProof (hF.tiles α) (J α).le_one
    rw [← Fin.sum_univ_eq_sum_range
      (fun l : ℕ => rangeIoi_8 sc.n (rangeFilter_23 g sc.n (a α) (((l : ℝ) + 1) / L)).of_applyInProof) L] at hd
    have hfg : (1 - g.η) * ∑ l : Fin L, rangeIoi_8 sc.n (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof ≤
        ∑ l : Fin L, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => DepTauCardDepData.rangeIoiLeRangeExp _ _
    have effectiveForm_25 : 0 ≤ g.β * Real.exp (g.K * g.η) := mul_nonneg filterInProof_54.le (Real.exp_pos _).le
    have hε : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L ≤ 2 * z * g.β / S ^ 6 := by
      rw [div_le_div_iff₀ hAbsPosIdentity (pow_pos hS0 6)]
      have h1 : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) ≤ z * (g.β * 2) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left hWithZeroIdentity_2 filterInProof_54.le) effectiveForm_25 hz0Impl.le
      calc (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) * S ^ 6 ≤ z * (g.β * 2) * S ^ 6 :=
            mul_le_mul_of_nonneg_right h1 (pow_pos hS0 6).le
        _ ≤ z * (g.β * 2) * L := mul_le_mul_of_nonneg_left frameInProof_14 (mul_nonneg hz0Impl.le (by linarith))
        _ = 2 * z * g.β * L := by ring
    have hDle : rangeIoi_8 sc.n (a α) ≤ z * g.β := by
      have h1 : (sc.n : ℝ) * (g.β * (Real.exp (g.K * g.η) - 1)) ≤ z * (g.β * 1) :=
        mul_le_mul hnz (mul_le_mul_of_nonneg_left (by linarith) filterInProof_54.le) (mul_nonneg filterInProof_54.le hE0) hz0Impl.le
      linarith
    have derivationAlgebraicClosure : g.η * rangeIoi_8 sc.n (a α) ≤ g.β / z ^ 2 := by
      calc g.η * rangeIoi_8 sc.n (a α) ≤ g.η * (z * g.β) := mul_le_mul_of_nonneg_left hDle hValueNonneg_21
        _ ≤ (z ^ 3)⁻¹ * (z * g.β) := mul_le_mul_of_nonneg_right hProtected (mul_nonneg hz0Impl.le filterInProof_54.le)
        _ = g.β / z ^ 2 := by field_simp
    have hε0 : 0 ≤ (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) effectiveForm_25) hAbsPosIdentity.le
    set s := ∑ l : Fin L, rangeIoi_8 sc.n (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof with hs
    set D := rangeIoi_8 sc.n (a α) with hD
    set ε := (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) / L with univErase_21
    have hBaseChangeIdentity_2 : (L : ℝ) * (D - ε) ≤ s := by
      have h1 := mul_le_mul_of_nonneg_left hd hAbsPosIdentity.le
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hAbsPosIdentity.ne', one_mul] at h1
      linarith
    have h2 : (1 - g.η) * ((L : ℝ) * (D - ε)) ≤ (1 - g.η) * s := mul_le_mul_of_nonneg_left hBaseChangeIdentity_2 hOneBound_22
    have h4 : (L : ℝ) * (g.η * D) ≤ L * (g.β / z ^ 2) := mul_le_mul_of_nonneg_left derivationAlgebraicClosure hAbsPosIdentity.le
    have h5 : (L : ℝ) * ε ≤ L * (2 * z * g.β / S ^ 6) := mul_le_mul_of_nonneg_left hε hAbsPosIdentity.le
    have h6Impl : 0 ≤ (L : ℝ) * (g.η * ε) := mul_nonneg hAbsPosIdentity.le (mul_nonneg hValueNonneg_21 hε0)
    linarith
  have hExteriorPowerMembership : ∑ l : Fin L, logInProof_192 * (N * ∑ α ∈ A, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2) -
      L * (2 * M * g.β * S ^ hSqrt_36 + logInProof_192 * M * g.β / S ^ 4) ≤ ∑ l : Fin L, boundedDegreeMembership ν (w.spanUniv_7 N (fun α => scInProof_8 α l) X) := by
    have h := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) => subgroupInProof_125 l
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hswap : ∑ l : Fin L, logInProof_192 * (N * ∑ α ∈ A, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2) =
      logInProof_192 * (N * ∑ α ∈ A, ∑ l : Fin L, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  rw [hswap] at hExteriorPowerMembership
  have hA : (L : ℝ) * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) ≤
      ∑ α ∈ A, ∑ l : Fin L, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).rangeExp_2 := by
    have h := Finset.sum_le_sum fun α (_ : α ∈ A) => hSphereMembership α
    have e : ∑ α ∈ A, (L : ℝ) * (rangeIoi_8 sc.n (a α) - g.β / z ^ 2 - 2 * z * g.β / S ^ 6) =
        L * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2) - L * (A.card * (2 * z * g.β / S ^ 6)) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hMulEqMulNonneg_10 : 0 ≤ logInProof_192 * N := mul_nonneg hLogEqSumNonneg (Nat.cast_nonneg N)
  have hMulLeMulOfNonnegLeftIdentity_54 := mul_le_mul_of_nonneg_left hA hMulEqMulNonneg_10
  have hMulLeOne_6 : logInProof_192 * N * (A.card * (2 * z * g.β / S ^ 6)) ≤ 2 * (logInProof_192 * M * g.β / S ^ 5) := by
    calc logInProof_192 * N * (A.card * (2 * z * g.β / S ^ 6)) = logInProof_192 * (A.card * N) * (2 * z * g.β / S ^ 6) := by ring
      _ ≤ logInProof_192 * M * (2 * S * g.β / S ^ 6) := by gcongr
      _ = 2 * (logInProof_192 * M * g.β / S ^ 5) := by field_simp; try ring
  have hMulLeMulOfNonnegLeftIdentity_55 := mul_le_mul_of_nonneg_left hMulLeOne_6 hAbsPosIdentity.le
  have hMBound_13 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt (by linarith)
  have hSqrtEqSqrtLeSqrt_6 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM1
  have hSqrtEqSqrtLeSqrt_3 : Real.sqrt N ≤ Real.sqrt M := Real.sqrt_le_sqrt hNM
  have hdt : dist (w.spanUniv_7 N J X) Y' * suppLog_2 ν ≤ 4 * (logInProof_192 * M * g.β / S ^ 4) := by
    calc dist (w.spanUniv_7 N J X) Y' * suppLog_2 ν ≤ (Real.sqrt M / S ^ 6) * (logInProof_192 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul hnr htwImpl hValueNonneg_99 (by positivity)
      _ = 4 * (logInProof_192 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 4) := by field_simp; try ring
      _ = 4 * (logInProof_192 * M * g.β / S ^ 4) := by rw [hMBound_13]
  have hSqrtBound_11 : 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * suppLog_2 ν ≤
      L * (48 * (logInProof_192 * M * g.β / S ^ 8)) := by
    have hk : 2 * Real.sqrt N + 4 ≤ 6 * Real.sqrt M := by linarith
    have hpre : 0 ≤ 2 * (L : ℝ) * (S ^ 10)⁻¹ := by positivity
    calc 2 * (L * (2 * Real.sqrt N * (S ^ 10)⁻¹) + 4 * L * (S ^ 10)⁻¹) * suppLog_2 ν =
          (2 * L * (S ^ 10)⁻¹) * (2 * Real.sqrt N + 4) * suppLog_2 ν := by ring
      _ ≤ (2 * L * (S ^ 10)⁻¹) * (6 * Real.sqrt M) * (logInProof_192 * (4 * S ^ 2 * g.β * Real.sqrt M)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk hpre) htwImpl hValueNonneg_99 (by positivity)
      _ = L * (48 * (logInProof_192 * (Real.sqrt M * Real.sqrt M) * g.β / S ^ 8)) := by field_simp; try ring
      _ = L * (48 * (logInProof_192 * M * g.β / S ^ 8)) := by rw [hMBound_13]
  have hAlgebraMapBound_9 := mul_le_mul_of_nonneg_left (submoduleBound_44 hSqrt_37 hSBound_3 hN1 cardInProof_125 hLogBound_37 hCoeffMemS hLogEqLogNonneg_39 hL2) hAbsPosIdentity.le
  have hLbImpl : (L : ℝ) * boundedDegreeMembership ν Y' = bbImpl := by rw [hMulIdentity_362, ← mul_assoc, mul_inv_cancel₀ hAbsPosIdentity.ne', one_mul]
  rw [← hSpanUniv_3] at hsplit
  have hCastNonnegIdentity_30 := submoduleLePow_17 hSqrt_36 hSqrt_37 hSBound_3 (Nat.cast_nonneg N) hNM hAddBound_15
  have realInProof_64 := powBoundInProof_788 (Λ := logInProof_192) (M := M) (β := g.β) hSBound_3 (by positivity)
  have hSumMemLog_2 : ∑ P ∈ Ps, Real.log P * (w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N t Ω P A X) -
      N * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2)) =
      boundedDegreeMembership ν (w.spanUniv_7 N J X) - logInProof_192 * (N * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2)) := by
    rw [hbs, logInProof_189, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  rw [hSumMemLog_2]
  have hMulLeMulOfNonnegLeftIdentity_60 := mul_le_mul_of_nonneg_left (hlip.trans hdt) hAbsPosIdentity.le
  have hbrImpl := mul_le_mul_of_nonneg_left (add_le_add hCastNonnegIdentity_30 realInProof_64) hAbsPosIdentity.le
  have key : (L : ℝ) * (-(2 * M * g.β * S ^ (hSqrt_36 + 2 * hSqrt_37 + 33)) - logInProof_192 * M * g.β / S ^ 3) ≤
      L * (boundedDegreeMembership ν (w.spanUniv_7 N J X) - logInProof_192 * (N * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2))) := by
    linarith
  exact le_of_mul_le_mul_left key hAbsPosIdentity

end ArtinLSeries

end
