module

public import P.BoxTileEstimates.SaturatedSystems.SysCore
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.RestrictLeSelfMeasurableConstTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FullImpl

theorem disjointInProof_2 (g : TendstoFinsetSumCondition) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.tendstoGtElimDistinct i) (g.tendstoGtElimDistinct j) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (g.tendstoGtElimDistinct a) (g.tendstoGtElimDistinct b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro μ ha hb
    have h1 : μ ≤ g.β * Real.exp ((a + 1) * g.η) := ha.2
    have h2 : g.β * Real.exp (b * g.η) < μ := hb.1
    have h3 : ((a : ℝ) + 1) * g.η ≤ b * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
    have h4 : g.β * Real.exp ((a + 1) * g.η) ≤ g.β * Real.exp (b * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) g.hValuePos.le
    linarith
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact (key h).symm

theorem nBound_9 (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) (μ : ℝ) : rangeInProof_7 g f μ ≤ n := by
  classical
  unfold rangeInProof_7
  by_cases h : ∃ i ∈ Finset.range g.K, μ ∈ g.tendstoGtElimDistinct i
  · obtain ⟨i, hi, hμ⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hji => if_neg fun hFinsuppIdentity =>
      Set.disjoint_left.1 (disjointInProof_2 g hji) hFinsuppIdentity hμ]
    rw [if_pos hμ]
    exact hf i
  · push_neg at h
    rw [Finset.sum_eq_zero fun i hi => if_neg (h i hi)]
    exact Nat.zero_le n

theorem measurableRange_2 (g : TendstoFinsetSumCondition) (f : ℕ → ℕ) : Measurable (rangeInProof_7 g f) := by
  unfold rangeInProof_7
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (by exact measurableSet_Ioc) measurable_const measurable_const

theorem rangeEqZero_32 (g : TendstoFinsetSumCondition) {f : ℕ → ℕ} {U : Set ℝ} (ht : ∀ i, f i ≠ 0 → g.tendstoGtElimDistinct i ⊆ U) {μ : ℝ}
    (hμ : μ ∉ U) : rangeInProof_7 g f μ = 0 := by
  classical
  unfold rangeInProof_7
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hValuePos_29 : μ ∈ g.tendstoGtElimDistinct i
  · rw [if_pos hValuePos_29]
    by_contra hfi
    exact hμ (ht i hfi hValuePos_29)
  · exact if_neg hValuePos_29

theorem expMembership_11 (g : TendstoFinsetSumCondition) (i : ℕ) : g.β * Real.exp ((i + 1) * g.η) ∈ g.tendstoGtElimDistinct i := by
  refine ⟨?_, le_rfl⟩
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) g.hValuePos
  nlinarith [g.hValuePos_2]

theorem logBound_379 (hWC : ZeroFreeHalfPlane.IooCondition) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} (hc : 2 ≤ c) (hW : SubringOrderExponentTestData c sc g sc.T)
    {Θ : ℝ} {r : ℕ}
    (realInProof_61 : (r : ℝ) ≤ Θ) (hPowBound_3 : Θ ≤ sc.T) (logInProof_151 : sc.n * Real.log sc.Y ≤ Θ) {ϖ : ℝ≥0} {i₀ : ℕ}
    (hK : i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K) (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)))
    {f : ℕ → ℕ} (hf : ∀ i, f i ≤ sc.n)
    (ht : ∀ i, f i ≠ 0 → i < g.K ∧ g.tendstoGtElimDistinct i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) :
    (sc.n : ℝ) ≤ Θ ∧ 0 < ϖ ∧ ∀ P ∈ sc.ω.S, r < (P : ℕ) ∧ IsSaturatedImpl.OfSupportFiniteCoeCondition P sc.n ϖ (rangeInProof_7 g f) ∧
      ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
  obtain ⟨_, hExpEqExpLeExp, logInProof_149, hlo, _, hScInProof_29, consValFinOne, _⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have filterInProof_54 := g.hValuePos
  have hValueNonneg_21 := g.hValuePos_2
  have hT2Impl : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
  have hβ : sc.T ^ 2 ≤ g.β := hT2Impl.trans logInProof_149
  have hcoordEach_2 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := by linarith
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hLogEqBy_2 : (g.β * sc.T) ^ 2 ≤ sc.lo := (pow_le_pow_right₀ hBaseIdentity_4 hc).trans hlo
  have hx : (10000 : ℝ) ≤ g.β * sc.T := by
    have : g.β ≤ g.β * sc.T := le_mul_of_one_le_right filterInProof_54.le coefficientNormInProof
    linarith
  have hxx : g.β * sc.T ≤ (g.β * sc.T) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_right (by linarith) hBaseIdentity_4
  have hEvalGtInl : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
  have hScInProof : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := by
    intro P hP
    have h1 : ⌊sc.lo⌋₊ < (P : ℕ) := (consValFinOne P hP).1
    have h2 : ((⌊sc.lo⌋₊ : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [← hScInProof_29] at h2
  have hS : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.expLeAdd
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hS
  have hY : sc.lo < sc.Y := (hScInProof P₀ hP₀).trans_le (sc.existsComputableEffectiveCase P₀ hP₀).2
  have hLogBound_41 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hn : (sc.n : ℝ) ≤ Θ := by
    have h0 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hLogBound_41 h0
    linarith
  have hExpEqExpPos : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have hValueNeZero_16 : (0 : ℝ) < ϖ := by rw [hϖ]; positivity
  have hLeTransIdentity_34 : i₀ ≤ g.K := le_trans (Nat.le_add_right _ _) hK
  have hExpEqAddOneLeExp_2 : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.2 ?_) hExpEqExpLeExp
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLeTransIdentity_34) hValueNonneg_21.le
  have hAddBound_17 : ∀ i, f i ≠ 0 → i₀ ≤ i ∧ i < i₀ + ⌈Real.log 2 / g.η⌉₊ := by
    intro i hfi
    have hmem := (ht i hfi).2 (expMembership_11 g i)
    rw [hϖ] at hmem
    obtain ⟨hlowImpl, hupImpl⟩ := hmem
    have hsplit : Real.exp ((i + 1) * g.η) = Real.exp (((i : ℝ) + 1 - i₀) * g.η) * Real.exp (i₀ * g.η) := by
      rw [← Real.exp_add]
      ring_nf
    have hE0 : 0 < Real.exp (i₀ * g.η) := Real.exp_pos _
    have hBEImpl : 0 < g.β * Real.exp (i₀ * g.η) := mul_pos filterInProof_54 hE0
    constructor
    · by_contra hlt
      push_neg at hlt
      have h1 : ((i : ℝ) + 1 - i₀) * g.η ≤ 0 := by
        have : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hlt
        nlinarith
      have h2 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) ≤ 1 := Real.exp_le_one_iff.2 h1
      rw [hsplit] at hlowImpl
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hE0.le) filterInProof_54.le
      linarith
    · rw [hsplit] at hupImpl
      have h1 : Real.exp (((i : ℝ) + 1 - i₀) * g.η) < 2 := by
        by_contra hgeImpl
        push_neg at hgeImpl
        have := mul_le_mul_of_nonneg_right hgeImpl hBEImpl.le
        linarith
      have h2 : ((i : ℝ) + 1 - i₀) * g.η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 h1
      have h3 : (i : ℝ) + 1 - i₀ < Real.log 2 / g.η := (lt_div_iff₀ hValueNonneg_21).2 h2
      have h4 : (i : ℝ) + 1 < i₀ + (⌈Real.log 2 / g.η⌉₊ : ℕ) := by
        have := Nat.le_ceil (Real.log 2 / g.η)
        linarith
      have h5 : i + 1 < i₀ + ⌈Real.log 2 / g.η⌉₊ := by exact_mod_cast h4
      omega
  have hIoo : ∀ P ∈ sc.ω.S, Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) ⊆ Set.Ioo 1 ((P : ℕ) : ℝ) := by
    intro P hP μ hμ
    rw [hϖ] at hμ
    have hP := hScInProof P hP
    constructor
    · have : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right filterInProof_54.le hExpEqExpPos
      linarith [hμ.1]
    · have h1 := mul_le_mul_of_nonneg_left hExpEqAddOneLeExp_2 filterInProof_54.le
      have h2 : 8 / 5 * (g.β * sc.T) < (g.β * sc.T) ^ 2 := by nlinarith
      linarith [hμ.2]
  refine ⟨hn, hValueNeZero_16, fun P hP => ⟨?_, ?_, hAddBound_17⟩⟩
  · have h1 : ((r : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by linarith [hScInProof P hP]
    exact_mod_cast h1
  · exact
      { measurable := measurableRange_2 g f
        le := nBound_9 g hf
        hValueEqZero_3 := fun μ hμ => rangeEqZero_32 g (fun i hfi => (ht i hfi).2) hμ
        hIccInclusion := by
          rw [hWC.1 P]
          exact hIoo P hP }

end ArtinLSeries.FullImpl.RestrictLeSelfMeasurableConstTheory
