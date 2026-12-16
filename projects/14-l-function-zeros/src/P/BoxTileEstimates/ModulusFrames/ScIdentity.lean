module

public import P.BoxTileEstimates.ModulusFrames.RangeFilter
public import P.BoxTileEstimates.ModulusFrames.DistLeRangeIoi
public import P.BoxTileEstimates.ModulusFrames.DistIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
import P.GaloisPrimeEstimates.DepthProfiles.IoiLeMvPolynomial
import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeasurableSetIocIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private theorem expMembership_12 (g : TendstoFinsetSumCondition) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.tendstoGtElimDistinct i := by
  simp only [TendstoFinsetSumCondition.tendstoGtElimDistinct, Set.mem_Ioc, le_refl, and_true]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) g.hValuePos_2)) g.hValuePos

private theorem rangeIdentity_275 {g : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ht : g.LamCondition a) (m : ℕ) :
    a m = fun μ => ∑ i ∈ Finset.range g.K,
      (g.tendstoGtElimDistinct i).indicator (fun _ => a m (g.β * Real.exp ((i + 1) * g.η))) μ := by
  funext μ
  by_cases h : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem hμ]
      exact ht.1 m i hi μ hμ _ (expMembership_12 g i)
    · intro j _ hji
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (TendstoFinsetSumCondition.disjointInProof_2 g (Ne.symm hji)) hμ) _
    · intro hi'
      exact absurd (Finset.mem_range.2 hi) hi'
  · push_neg at h
    rw [ht.2 m μ h]
    exact (Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem (h i (Finset.mem_range.1 hi)) _).symm

private theorem measurableInProof_31 {g : TendstoFinsetSumCondition} {a : ℕ → ℝ → ℝ≥0} (ht : g.LamCondition a) (m : ℕ) :
    Measurable (a m) := by
  rw [rangeIdentity_275 ht m]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ioc

private theorem sumGt_52 {g : TendstoFinsetSumCondition} {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) {b : ι → ℕ → ℝ → ℝ≥0}
    (ht : ∀ i, g.LamCondition (b i)) : g.LamCondition (fun m μ => ∑ i ∈ s, c i * b i m μ) := by
  constructor
  · intro m j hj μ hμ μ' hμ'
    exact Finset.sum_congr rfl fun i _ => by rw [(ht i).1 m j hj μ hμ μ' hμ']
  · intro m μ hμ
    exact Finset.sum_eq_zero fun i _ => by rw [(ht i).2 m μ hμ, mul_zero]

set_option maxHeartbeats 800000 in
theorem scIdentity_6 (hH : NeZeroMeasurableConditionCondition) : ∀ c₀ tagInProof_10 : ℕ, ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' →
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (L : ℕ), S ^ 7 ≤ L → (L : ℝ) ≤ 2 * S ^ 7 →
    ∃ sc' : UltrafilterTendstoAtTopRepData, sc'.n = sc.n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ SubmoduleSubmoduleConditionCondition c₀ sc' g S z ∧ SubmoduleSubmoduleConditionCondition tagInProof_10 sc' g S z ∧
      ∃ scInProof_8 : ∀ α (l : Fin L), w.AtTopMeasureCondition sc' (q α) (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof,
      ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
        dist (w.spanUniv_7 N J X) (boxSum Finset.univ fun l : Fin L => (L : ℝ≥0)⁻¹ • w.spanUniv_7 N (fun α => scInProof_8 α l) X) ≤
          Real.sqrt (Fintype.card σ * N) / S ^ 6 := by
  obtain ⟨cF, hNeZeroMeasurableCondition⟩ := existsNeZeroMeasurableCondition_2 hH
  intro c₀ tagInProof_10
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = c₀ + tagInProof_10 + 4 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = r * cF := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = c₀ + tagInProof_10 + u + 1 := ⟨_, rfl⟩
  refine ⟨20 * (k + 2 * r + 3) + u + 30, ?_⟩
  intro c' hc' w sc g S z hM σ _ _ N a q Ω _ hLinearIndependentGt J L hL1Impl hL2
  obtain ⟨⟨⟨hEBound, hArithmeticActionMemSubmodule⟩, hW⟩, hPowBoundIdentity_2, hCoeffMemS, hST, hnz, naturalInProof_40, derivationInProof_134, hexpImpl, hη, hCoeffMemSubring⟩ := hM
  obtain ⟨hAlgebraMapNeNeEq, hScInProof_53, hScInProof_57, hToRealEqBy, hPowBound_107, hScInProof_41, hScInProof_45, hWY⟩ := id hW
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hPowEqPowLePowRight_161 : ∀ j, j ≤ c' → S ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hS1 hj).trans hST
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have subgroupInProof_18 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h := hPowEqPowLePowRight_161 3 (by omega)
    have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at h' ⊢
    linarith
  have hβ : (1 : ℝ) ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hScInProof_57
  have filterInProof_54 : (0 : ℝ) ≤ g.β := by linarith
  have hX1 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hClosedBallMembership : (0 : ℝ) < g.β * sc.T := by linarith
  have isometryInProof_8 : ∀ j : ℕ, sc.T ^ j ≤ (g.β * sc.T) ^ j := fun j =>
    pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hβ) j
  have hPowEqBy_332 : g.β * sc.T ^ r ≤ (g.β * sc.T) ^ r := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ (by omega)) (pow_nonneg hT0Impl.le r)
  have hXLeExp : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ u := by
    rw [hu, pow_mul]
    exact pow_le_pow_left₀ (mul_nonneg filterInProof_54 (pow_nonneg hT0Impl.le r)) hPowEqBy_332 cF
  have hTuImpl : (sc.T ^ r) ^ cF ≤ sc.T ^ c' := by
    rw [← pow_mul, ← hu]
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.expLeAdd]; norm_num)
  have naturalInProof_35 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
  have hLtOfMulLtMulLeft : sc.lo ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).1.trans (sc.existsComputableEffectiveCase P hP).2
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := le_trans (by norm_num) (naturalInProof_35.trans (sc.existsComputableEffectiveCase P hP).2)
  have hLogBound_41 : Real.log sc.Y ≤ sc.T := by
    have h0 := Real.log_nonneg hHahnSeriesIdentity
    have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    nlinarith [sc.hLogLeT]
  have hLeTransIdentity_110 : (1 : ℝ) ≤ L := le_trans (one_le_pow₀ hS1) hL1Impl
  have hL0Impl : (0 : ℝ) < L := by linarith
  have hScInProof_28 : 1 ≤ L := by exact_mod_cast hLeTransIdentity_110
  have hLogBound_47 : (L : ℝ) ≤ sc.T := by
    refine hL2.trans (le_trans ?_ (hPowEqPowLePowRight_161 8 (by omega)))
    calc 2 * S ^ 7 ≤ S * S ^ 7 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hS0.le 7)
      _ = S ^ 8 := by ring
  have hIndexNeSubgroup : (L : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hScInProof_28)
  have hee : sc.e ≤ (sc.T ^ r)⁻¹ := hEBound.trans (inv_anti₀ (pow_pos hT0Impl r) (pow_le_pow_right₀ coefficientNormInProof (by omega)))
  have hMulEqLeMulOfOneLeRight_3 : sc.T ≤ (g.β * sc.T) ^ k :=
    (le_mul_of_one_le_left hT0Impl.le hβ).trans (le_self_pow₀ hX1 (by omega))
  have hSideEqBy : (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]
    exact inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by omega))
  have hτ' : sc.τ ≤ ((sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le) (div_le_div_of_nonneg_right hee hT0Impl.le) 4)
  have hValueNonneg_27 : ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T) ^ k * sc.T ^ r) ^ 20 ≤ ((g.β * sc.T) ^ k * (g.β * sc.T) ^ r) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg hClosedBallMembership.le k) (pow_nonneg hT0Impl.le r))
            (mul_le_mul_of_nonneg_left (isometryInProof_8 r) (pow_nonneg hClosedBallMembership.le k)) 20
      _ = (g.β * sc.T) ^ (20 * (k + r)) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.ω.Λ := hPowBound_107
  let sc' : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ r)⁻¹, τ := sc.τ, G := (g.β * sc.T) ^ k, lo := sc.lo,
      Y := sc.Y, existsComputableEffectiveCase := sc.existsComputableEffectiveCase, nBound := sc.nBound, hLogLeT := sc.hLogLeT, tEqLeSelfPowLe := sc.tEqLeSelfPowLe,
      maxBound := hMulEqLeMulOfOneLeRight_3, valuePos := inv_pos.2 (pow_pos hT0Impl r), addLeLog := hSideEqBy, valuePos_2 := sc.valuePos_2, hPowBound_2 := hτ',
      hPowBound := hValueNonneg_27 }
  have separableInProof_20 : ∀ j, j ≤ c₀ + tagInProof_10 → SubmoduleSubmoduleConditionCondition j sc' g S z := fun j hj =>
    { logBound := ⟨⟨inv_anti₀ (pow_pos hT0Impl j) (pow_le_pow_right₀ coefficientNormInProof (by omega)), hArithmeticActionMemSubmodule⟩,
        (SubringOrderExponentTestData.oneLePowOneLeMulOfOneLeOfOneLe hW coefficientNormInProof (by omega) : SubringOrderExponentTestData j sc g sc.T)⟩
      hOneLeZ := hPowBoundIdentity_2, mulLeDim := hCoeffMemS, hPowBound_19 := (pow_le_pow_right₀ hS1 (by omega)).trans hST, addBound_6 := hnz,
      hLogLeT := naturalInProof_40, monotoneLe_2 := derivationInProof_134, expBound_4 := hexpImpl, hLe_3 := hη,
      hPowBound_5 := pow_le_pow_right₀ hX1 (by omega) }
  have hθ : ∀ l : Fin L, (0 : ℝ) ≤ (((l : ℕ) : ℝ) + 1) / L := fun l => by positivity
  have hlev : ∀ α (l : Fin L),
      MeasurableCondition sc.n (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof ∧
      g.LamCondition (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof ∧
      ∀ m μ, (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ ≤ 1 := fun α l =>
    measurableConditionLeOne_4 (J α).of_applyInProof (hLinearIndependentGt.tiles α) (hθ l)
  have hWr : SubringOrderExponentTestData cF sc' g (sc.T ^ r) := by
    have hXm : (g.β * sc.T ^ r) ^ cF ≤ (g.β * sc.T) ^ c' := hXLeExp.trans (pow_le_pow_right₀ hX1 (by omega))
    refine ⟨hAlgebraMapNeNeEq.trans (le_self_pow₀ coefficientNormInProof (by omega)), hScInProof_53.trans (le_self_pow₀ coefficientNormInProof (by omega)), hTuImpl.trans hScInProof_57,
      hXm.trans hToRealEqBy, hXm.trans hPowBound_107, hScInProof_41, fun P hP => ?_, hWY⟩
    obtain ⟨hl, hr'⟩ := hScInProof_45 P hP
    refine ⟨hl, hr'.trans ?_⟩
    have : (sc.T ^ c')⁻¹ ≤ ((sc.T ^ r) ^ cF)⁻¹ := inv_anti₀ (pow_pos (pow_pos hT0Impl r) cF) hTuImpl
    gcongr
  have hMulEqLeMulOfOneLeRight_2 : ∀ α (l : Fin L),
      Nonempty (w.AtTopMeasureCondition sc' (q α) (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof) := by
    intro α l
    have hLe_54 : sc.τ ≤ ((sc.T ^ r) ^ cF)⁻¹ := by
      have he1 : sc.e ≤ 1 := sc.addLeLog.trans (by rw [div_le_one hT0Impl]; exact coefficientNormInProof)
      have hx : sc.e / sc.T ≤ sc.e := div_le_self sc.valuePos.le coefficientNormInProof
      refine sc.hPowBound_2.trans ((pow_le_of_le_one (div_nonneg sc.valuePos.le hT0Impl.le) (hx.trans he1) (by norm_num)).trans
        (hx.trans (hEBound.trans (inv_anti₀ (pow_pos (pow_pos hT0Impl r) cF) hTuImpl))))
    have hq0Impl : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos _)
    exact hNeZeroMeasurableCondition w sc' g (sc.T ^ r) (le_self_pow₀ coefficientNormInProof (by omega)) le_rfl hWr
      (hXLeExp.trans (pow_le_pow_right₀ hX1 (by omega))) hLe_54 hArithmeticActionMemSubmodule _ (q α) (hlev α l).1 (hlev α l).2.1 (hlev α l).2.2
      ((mul_le_mul_of_nonneg_left (hXLeExp.trans (pow_le_pow_right₀ hX1 (by omega))) (pow_nonneg (by linarith) _)).trans
        (hLinearIndependentGt.oneBound_36 α))
      ((Real.log_le_iff_le_exp hq0Impl).1 (J α).hCardBound)
  let scInProof_8 : ∀ α (l : Fin L), w.AtTopMeasureCondition sc' (q α) (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof :=
    fun α l => (hMulEqLeMulOfOneLeRight_2 α l).some
  have hee' : (sc.T ^ r)⁻¹ ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.2 (pow_nonneg hT0Impl.le r)) (by linarith)
  have hPowEqMulPos_2 : 0 < 60 * (L : ℝ) * (sc.T ^ r)⁻¹ := mul_pos (by linarith) (inv_pos.2 (pow_pos hT0Impl r))
  have hPowEqBy_722 : 60 * (L : ℝ) * (sc.T ^ r)⁻¹ ≤ 1 / sc.T := by
    have h3 : 60 * (L : ℝ) * sc.T ≤ sc.T ^ r := by
      calc 60 * (L : ℝ) * sc.T ≤ 60 * sc.T * sc.T := mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le
        _ ≤ sc.T * sc.T * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hT0Impl.le) hT0Impl.le
        _ = sc.T ^ 3 := by ring
        _ ≤ sc.T ^ r := pow_le_pow_right₀ coefficientNormInProof (by omega)
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hT0Impl r) hT0Impl]
    linarith
  have hSMembership_3 : sc.τ ≤ (60 * (L : ℝ) * (sc.T ^ r)⁻¹ / sc.T) ^ 4 :=
    sc.hPowBound_2.trans (pow_le_pow_left₀ (div_nonneg sc.valuePos.le hT0Impl.le)
      (div_le_div_of_nonneg_right (hee.trans hee') hT0Impl.le) 4)
  have hLogIdentity_37 : (max sc.G ((g.β * sc.T) ^ (k + r + 3)) / (60 * (L : ℝ) * (sc.T ^ r)⁻¹)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ (k + r + 3)) with h | h
    · rw [max_eq_right h]
      calc _ ≤ ((g.β * sc.T) ^ (k + r + 3) / (sc.T ^ r)⁻¹) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg (pow_nonneg hClosedBallMembership.le _) hPowEqMulPos_2.le)
              (div_le_div_of_nonneg_left (pow_nonneg hClosedBallMembership.le _) (inv_pos.2 (pow_pos hT0Impl r)) hee') 20
        _ ≤ ((g.β * sc.T) ^ (k + r + 3) * (g.β * sc.T) ^ r) ^ 20 := by
            rw [div_inv_eq_mul]
            exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hClosedBallMembership.le _) (pow_nonneg hT0Impl.le _))
              (mul_le_mul_of_nonneg_left (isometryInProof_8 r) (pow_nonneg hClosedBallMembership.le _)) 20
        _ = (g.β * sc.T) ^ (20 * (k + 2 * r + 3)) := by ring
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
        _ ≤ sc.ω.Λ := hPowBound_107
    · rw [max_eq_left h]
      have hG0Impl : 0 ≤ sc.G := by linarith [sc.maxBound]
      exact (pow_le_pow_left₀ (div_nonneg hG0Impl hPowEqMulPos_2.le)
        (div_le_div_of_nonneg_left hG0Impl sc.valuePos (hee.trans hee')) 20).trans sc.hPowBound
  let hEqInProof_75 : UltrafilterTendstoAtTopRepData :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := 60 * (L : ℝ) * (sc.T ^ r)⁻¹, τ := sc.τ,
      G := max sc.G ((g.β * sc.T) ^ (k + r + 3)), lo := sc.lo, Y := sc.Y, existsComputableEffectiveCase := sc.existsComputableEffectiveCase,
      nBound := sc.nBound, hLogLeT := sc.hLogLeT, tEqLeSelfPowLe := sc.tEqLeSelfPowLe, maxBound := sc.maxBound.trans (le_max_left _ _),
      valuePos := hPowEqMulPos_2, addLeLog := hPowEqBy_722, valuePos_2 := sc.valuePos_2, hPowBound_2 := hSMembership_3, hPowBound := hLogIdentity_37 }
  have hScInProof_18 : ∀ α, ∃ J' : w.AtTopMeasureCondition hEqInProof_75 (q α) (a α), J'.Y = (J α).Y := fun α =>
    PairMemDomUpperData.AtTopMeasureCondition.tendstoDistinct w (J α) (sc' := hEqInProof_75) rfl rfl rfl rfl le_rfl (hee.trans hee') (le_max_left _ _) le_rfl
      (J α).hat
  choose IsSymmMatrixCondition_2 hJSubsetIci using hScInProof_18
  have hZModIdentity_12 : ∀ α m μ, ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ ≤ 1 := by
    intro α m μ
    calc _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin L)), (L : ℝ≥0)⁻¹ * 1 :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((hlev α l).2.2 m μ) (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hIndexNeSubgroup]
  have hLogLeS_2 : Real.log ((g.β * sc.T) ^ k / (sc.T ^ r)⁻¹) ≤ sc.T := by
    rw [div_inv_eq_mul]
    have h1 : (g.β * sc.T) ^ k * sc.T ^ r ≤ sc.Y := calc
      _ ≤ (g.β * sc.T) ^ k * (g.β * sc.T) ^ r := mul_le_mul_of_nonneg_left (isometryInProof_8 r) (pow_nonneg hClosedBallMembership.le k)
      _ = (g.β * sc.T) ^ (k + r) := by ring
      _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hX1 (by omega)
      _ ≤ sc.lo := hToRealEqBy
      _ ≤ sc.Y := hLtOfMulLtMulLeft
    exact (Real.log_le_log (mul_pos (pow_pos hClosedBallMembership k) (pow_pos hT0Impl r)) h1).trans hLogBound_41
  have hBallMembership_3 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ max sc.G ((g.β * sc.T) ^ (k + r + 3)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h4 : 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ sc.T ^ 4 := by
      have hLogHeightIdentity_3 : (L : ℝ) ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ hL0Impl.le hLogBound_47 2
      calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T ≤ 10 ^ 5 * sc.T ^ 2 * sc.T :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLogHeightIdentity_3 (by norm_num)) hT0Impl.le
        _ = 10 ^ 5 * sc.T ^ 3 := by ring
        _ ≤ sc.T * sc.T ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hT0Impl.le 3)
        _ = sc.T ^ 4 := by ring
    calc 10 ^ 5 * (L : ℝ) ^ 2 * sc.T * (g.β * sc.T) ^ k ≤ sc.T ^ 4 * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hClosedBallMembership.le k)
      _ ≤ (g.β * sc.T) ^ (r + 3) * (g.β * sc.T) ^ k :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ coefficientNormInProof (by omega)).trans (isometryInProof_8 _)) (pow_nonneg hClosedBallMembership.le k)
      _ = (g.β * sc.T) ^ (k + r + 3) := by ring
  have flatAlgebraMap : ∀ α, ∃ F : w.AtTopMeasureCondition hEqInProof_75 (q α) (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ),
      ∀ V, F.Y V = boxSum Finset.univ fun l => (L : ℝ≥0)⁻¹ • (scInProof_8 α l).Y V := by
    intro α
    exact PairMemDomUpperData.mulEqSpan w (sc := hEqInProof_75) (Finset.univ : Finset (Fin L)) (N := L) (by simp) hScInProof_28
      (fun l => (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof) (fun _ => (L : ℝ≥0)⁻¹)
      (fun l => (scInProof_8 α l).toNeZeroSubmoduleZModDigitsData) (inv_pos.2 (pow_pos hT0Impl r)).le (fun l _ => (hlev α l).1)
      (fun l _ => (scInProof_8 α l).supp) (fun _ _ => inv_le_one_of_one_le₀ (by exact_mod_cast hScInProof_28))
      (hZModIdentity_12 α) (inv_pos.2 (pow_pos hT0Impl r))
      (by
        show (L : ℝ) * (sc.T ^ r)⁻¹ + 60 * (L : ℝ) * (sc.T ^ r)⁻¹ / 2 ≤ 60 * (L : ℝ) * (sc.T ^ r)⁻¹
        have : 0 ≤ (L : ℝ) * (sc.T ^ r)⁻¹ := mul_nonneg hL0Impl.le (inv_nonneg.2 (pow_nonneg hT0Impl.le r))
        linarith)
      le_rfl (one_le_pow₀ hX1) hLogLeS_2 (hLogBound_47.trans (by show sc.T ≤ Real.exp sc.T; linarith [Real.add_one_le_exp sc.T])) hBallMembership_3
      (J α).hat (J α).hCardBound
  choose F hF using flatAlgebraMap
  have hUnivGt : ∀ α, g.LamCondition (fun m μ => ∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ) := fun α =>
    sumGt_52 Finset.univ (fun _ => (L : ℝ≥0)⁻¹) fun l => (hlev α l).2.1
  have hδ : ∀ α m μ, |((a α m μ : ℝ≥0) : ℝ) - ((∑ l ∈ (Finset.univ : Finset (Fin L)),
      (L : ℝ≥0)⁻¹ * (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ : ℝ≥0) : ℝ)| ≤ (L : ℝ)⁻¹ := by
    intro α m μ
    have hx0 : (0 : ℝ) ≤ (a α m μ : ℝ) := NNReal.coe_nonneg _
    have hx1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast (J α).le_one m μ
    obtain ⟨h1, h2⟩ := rangeBound_52 hScInProof_28 hx0 hx1
    rw [Finset.sum_range] at h1 h2
    have hEqInProof_34 : ((∑ l ∈ (Finset.univ : Finset (Fin L)),
        (L : ℝ≥0)⁻¹ * (rangeFilter_23 g sc.n (a α) ((((l : ℕ) : ℝ) + 1) / L)).of_applyInProof m μ : ℝ≥0) : ℝ) =
        (L : ℝ)⁻¹ * ∑ l : Fin L, (if (((l : ℕ) : ℝ) + 1) / L < (a α m μ : ℝ) then (1 : ℝ) else 0) := by
      push_cast
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [rangeFilterIdentity_5 (J α).of_applyInProof (hLinearIndependentGt.tiles α) (hθ l)]
      split_ifs <;> simp
    rw [hEqInProof_34, abs_sub_le_iff]
    constructor <;> linarith
  have hMulEqBy_7 : (sc.n : ℝ) * g.K * g.η ≤ S := by
    have hz1Impl : (1 : ℝ) ≤ z := by linarith
    have hz0Impl : (0 : ℝ) < z := by linarith
    have hzzImpl : z * (z ^ 3)⁻¹ ≤ 1 :=
      (mul_inv_le_iff₀ (pow_pos hz0Impl 3)).2 (by rw [one_mul]; exact le_self_pow₀ hz1Impl (by norm_num))
    calc (sc.n : ℝ) * g.K * g.η ≤ z * S * (z ^ 3)⁻¹ :=
          mul_le_mul (mul_le_mul hnz derivationInProof_134 (Nat.cast_nonneg _) hz0Impl.le) hη g.hValuePos_2.le (mul_nonneg hz0Impl.le hS0.le)
      _ = S * (z * (z ^ 3)⁻¹) := by ring
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left hzzImpl hS0.le
      _ = S := mul_one S
  have hA : (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 13)⁻¹ := by
    have hPowEqBy_147 : ((L : ℝ)⁻¹) ^ 2 ≤ (S ^ 14)⁻¹ := by
      calc ((L : ℝ)⁻¹) ^ 2 ≤ ((S ^ 7)⁻¹) ^ 2 :=
            pow_le_pow_left₀ (inv_nonneg.2 hL0Impl.le) (inv_anti₀ (pow_pos hS0 7) hL1Impl) 2
        _ = (S ^ 14)⁻¹ := by rw [inv_pow, ← pow_mul]
    calc (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 ≤ S * (S ^ 14)⁻¹ :=
          mul_le_mul hMulEqBy_7 hPowEqBy_147 (sq_nonneg _) hS0.le
      _ = (S ^ 13)⁻¹ := by
          rw [show (S ^ 14 : ℝ) = S * S ^ 13 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hB : 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T ≤ (S ^ 13)⁻¹ := by
    have hValueNonneg_28 : 48000 * S ^ 20 ≤ sc.T := by
      have h3 : (48000 : ℝ) ≤ S ^ 3 := by
        have h' : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
        norm_num at h'
        linarith
      calc 48000 * S ^ 20 ≤ S ^ 3 * S ^ 20 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hS0.le _)
        _ = S ^ 23 := by ring
        _ ≤ sc.T := hPowEqPowLePowRight_161 23 (by omega)
    have hTr : sc.T ^ 2 ≤ sc.T ^ r := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have isIntegralInProof_185 : (S ^ 13)⁻¹ * S ^ 13 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hS0.ne')
    have hSn : 0 ≤ (S ^ 13)⁻¹ := inv_nonneg.2 (pow_nonneg hS0.le _)
    rw [show 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T = 24000 * L * sc.T / sc.T ^ r by ring,
      div_le_iff₀ (pow_pos hT0Impl r)]
    calc 24000 * (L : ℝ) * sc.T ≤ 24000 * (2 * S ^ 7) * sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL2 (by norm_num)) hT0Impl.le
      _ = (S ^ 13)⁻¹ * (48000 * S ^ 20 * sc.T) := by linear_combination (-(48000 * S ^ 7 * sc.T)) * isIntegralInProof_185
      _ ≤ (S ^ 13)⁻¹ * (sc.T * sc.T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hValueNonneg_28 hT0Impl.le) hSn
      _ = (S ^ 13)⁻¹ * sc.T ^ 2 := by ring
      _ ≤ (S ^ 13)⁻¹ * sc.T ^ r := mul_le_mul_of_nonneg_left hTr hSn
  refine ⟨sc', rfl, rfl, rfl, separableInProof_20 c₀ (by omega), separableInProof_20 tagInProof_10 (by omega), scInProof_8, fun X hX => ?_⟩
  have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J X = w.spanUniv_7 N IsSymmMatrixCondition_2 X := by
    simp only [PairMemDomUpperData.spanUniv_7, PairMemDomUpperData.spanUniv_2, hJSubsetIci]
  have hreg := spanIdentity_102 w N L F scInProof_8 (L : ℝ≥0)⁻¹ (fun α V => hF α V) X hX
  rw [hArtinLSeriesIdentity_3, ← hreg]
  have htermImpl : ∀ kkImpl : σ × Fin N, dist ((IsSymmMatrixCondition_2 kkImpl.1).Y (X kkImpl)) ((F kkImpl.1).Y (X kkImpl)) ^ 2 ≤ 2 * (S ^ 13)⁻¹ := by
    intro kkImpl
    have hBoundedDegreeIdentity : IsUniformLocal (X kkImpl) := (iffCardSubmoduleIndep.mp hX).1 kkImpl
    have h1 := distLeRangeIoi_2 w (IsSymmMatrixCondition_2 kkImpl.1) (F kkImpl.1) hBoundedDegreeIdentity
    have h2 := rangeIoiLePow_2 (n := sc.n) (measurableInProof_31 (hLinearIndependentGt.tiles kkImpl.1))
      (measurableInProof_31 (hUnivGt kkImpl.1)) (hLinearIndependentGt.tiles kkImpl.1) (hUnivGt kkImpl.1) (J kkImpl.1).le_one
      (hZModIdentity_12 kkImpl.1) (hδ kkImpl.1)
    calc _ ≤ _ := h1
      _ ≤ (sc.n : ℝ) * g.K * g.η * ((L : ℝ)⁻¹) ^ 2 + 400 * (60 * (L : ℝ) * (sc.T ^ r)⁻¹) * sc.T :=
          add_le_add h2 le_rfl
      _ ≤ (S ^ 13)⁻¹ + (S ^ 13)⁻¹ := add_le_add hA hB
      _ = 2 * (S ^ 13)⁻¹ := by ring
  have hsq : dist (w.spanUniv_7 N IsSymmMatrixCondition_2 X) (w.spanUniv_7 N F X) ^ 2 ≤ Fintype.card σ * N * (2 * (S ^ 13)⁻¹) := by
    rw [distIdentity_148 w N IsSymmMatrixCondition_2 F X hX]
    calc _ ≤ ∑ logHeightSumLeSum : σ × Fin N, 2 * (S ^ 13)⁻¹ := Finset.sum_le_sum fun kkImpl _ => htermImpl kkImpl
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hPowEqLeRfl : 2 * (S ^ 13)⁻¹ ≤ (S ^ 12)⁻¹ := by
    have h2 : 2 * S⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hS0]
      linarith
    calc 2 * (S ^ 13)⁻¹ = (S ^ 12)⁻¹ * (2 * S⁻¹) := by
          rw [show (S ^ 13 : ℝ) = S ^ 12 * S by ring, mul_inv]
          ring
      _ ≤ (S ^ 12)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hS0.le _))
      _ = (S ^ 12)⁻¹ := mul_one _
  have hR0Impl : 0 ≤ Real.sqrt (Fintype.card σ * N) / S ^ 6 := div_nonneg (Real.sqrt_nonneg _) (pow_nonneg hS0.le _)
  refine (pow_le_pow_iff_left₀ dist_nonneg hR0Impl (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
  rw [div_pow, Real.sq_sqrt (by positivity)]
  calc _ ≤ _ := hsq
    _ ≤ Fintype.card σ * N * (S ^ 12)⁻¹ := mul_le_mul_of_nonneg_left hPowEqLeRfl (by positivity)
    _ = _ := by rw [div_eq_mul_inv, ← pow_mul]

end ArtinLSeries.MeasurableSetIocIndicatorTheory

end
