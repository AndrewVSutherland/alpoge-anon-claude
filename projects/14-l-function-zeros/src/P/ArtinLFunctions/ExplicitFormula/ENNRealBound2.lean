module

public import P.ArtinLFunctions.ExplicitFormula.ENNRealBound3
public import P.ArtinLFunctions.ExplicitFormula.Hform
public import P.ArtinLFunctions.ExplicitFormula.ExistsExpBoundAnalyticOrderNatAt
public import P.ArtinLFunctions.ExplicitFormula.FilterGtNhdsWithin
public import P.ArtinLFunctions.ExplicitFormula.IntegralLeENNReal
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArtinLSeries.AnalyticOrderNatAtDivTheory

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem mulLtSub {γ r : ℝ} (hr : 0 < r) (hγ : γ ≠ 0 → 3 * r ≤ |γ|) :
    ∀ c ∈ ({0, γ, -γ} : Finset ℝ), ∀ c' ∈ ({0, γ, -γ} : Finset ℝ), c ≠ c' → 2 * r < |c - c'| := by
  intro c hc c' hc' hNeInProof
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases eq_or_ne γ 0 with h0 | h0
  · subst h0
    simp only [neg_zero, or_self] at hc hc'
    exact absurd (hc.trans hc'.symm) hNeInProof
  · have h3 := hγ h0
    have f1 : |0 - γ| = |γ| := by rw [zero_sub, abs_neg]
    have f2 : |0 - -γ| = |γ| := by rw [zero_sub, neg_neg]
    have f3Impl : |γ - 0| = |γ| := by rw [sub_zero]
    have f4 : |γ - -γ| = 2 * |γ| := by rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_two]
    have f5 : |-γ - 0| = |γ| := by rw [sub_zero, abs_neg]
    have pairIdentity_2 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    rcases hc with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hNeInProof
        | (simp only [f1, f2, f3Impl, f4, f5, pairIdentity_2]; linarith)

theorem logBound_388 {u0 T : ℝ} (hu0 : 1 ≤ u0) (hT : u0 ≤ T) :
    Real.log 2 ≤ logInProof_27 u0 T := by
  unfold logInProof_27
  have hpos : (0 : ℝ) < u0 := by linarith
  have h1 : (2 : ℝ) ≤ 1 + T / u0 := by
    have : 1 ≤ T / u0 := by rw [le_div_iff₀ hpos]; linarith
    linarith
  have h2 : Real.log 2 ≤ Real.log (1 + T / u0) := Real.log_le_log (by norm_num) h1
  have h3 : 0 ≤ Real.log (1 + T / u0) := (Real.log_nonneg (by norm_num)).trans h2
  nlinarith

set_option maxHeartbeats 800000 in
theorem eNNRealBound_14 (D : MatrixInProof_3 sh) (γ : ℝ) {ψ : G → ℂ} (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T u0 : ℝ, 1 ≤ u0 → u0 ≤ T →
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.expBoundConjIdentity T δ (target γ ψ u0 T) ≤
          Real.pi * ∑ c ∈ ({0, γ, -γ} : Finset ℝ),
            (hform (D.aevalIdentity_4 c) (fun τ => cexpInProof_4 T (target γ ψ u0 T τ) c)).re +
          C * (logInProof_27 u0 T + 1)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.eNNReal_4 T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logInProof_27 u0 T ^ 2) := by
  classical
  set S : Finset ℝ := {0, γ, -γ} with hS
  choose ratFuncEqTop hrf Mf hMf using fun (k : D.idx) (c : ℝ) => existsExpBoundAnalyticOrderNatAt D k c
  set X : ℝ := ∑ k, ∑ c ∈ S, 1 / ratFuncEqTop k c with hX
  have hinv : ∀ k c, 0 ≤ 1 / ratFuncEqTop k c := fun k c => (one_div_pos.2 (hrf k c)).le
  have hClosedBallMembership : 0 ≤ X := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => hinv k c
  set ρ : ℝ := if γ = 0 then 1 else |γ| / 3 with faInProof_2
  have hρ : 0 < ρ := by
    rw [faInProof_2]
    split_ifs with h
    · norm_num
    · exact div_pos (abs_pos.2 h) (by norm_num)
  set r : ℝ := min (min 1 ρ) (1 / (1 + X)) with aevalCoeff_6
  have hr0 : 0 < r := lt_min (lt_min one_pos hρ) (by positivity)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hRStrictBound_2 : r ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hByIdentity_824 : ∀ k, ∀ c ∈ S, r ≤ ratFuncEqTop k c := by
    intro k c hc
    have h1 : 1 / ratFuncEqTop k c ≤ X :=
      (Finset.single_le_sum (f := fun c => 1 / ratFuncEqTop k c) (fun c _ => hinv k c) hc).trans
        (Finset.single_le_sum (f := fun k => ∑ c ∈ S, 1 / ratFuncEqTop k c)
          (fun k _ => Finset.sum_nonneg fun c _ => hinv k c) (Finset.mem_univ k))
    have hpos := hrf k c
    have h2 : 1 / (1 + X) ≤ ratFuncEqTop k c := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hpos] at h1
      nlinarith
    exact (min_le_right _ _).trans h2
  set M : ℝ := ∑ k, ∑ c ∈ S, |Mf k c| with infinitePlaceMult_12
  have hM0Impl : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _
  have hByIdentity_856 : ∀ k, ∀ c ∈ S, Mf k c ≤ M := by
    intro k c hc
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun c => |Mf k c|)
      (fun c _ => abs_nonneg _) hc).trans (Finset.single_le_sum
        (f := fun k => ∑ c ∈ S, |Mf k c|) (fun k _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
        (Finset.mem_univ k)))
  have hsep : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → 2 * r < |c - c'| := by
    refine mulLtSub hr0 fun h => ?_
    have : ρ = |γ| / 3 := by rw [faInProof_2, if_neg h]
    linarith
  obtain ⟨MvPolynomialTotalDegreeCondition, hOfReal_14, hCt⟩ := eNNRealBound_33 D γ
  set n : ℝ := (Fintype.card G : ℝ) with hn
  have hn0Impl : 0 ≤ n := Nat.cast_nonneg _
  set A : ℝ := D.coefInProof with hA
  have hA0Impl : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun σ _ => norm_nonneg _
  set K : ℝ := (Fintype.card D.idx : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hcomapImpl : 0 ≤ A * (72 * n * M + 24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) := by positivity
  have submoduleMatrix_8 : 0 ≤ K * (60 * n * MvPolynomialTotalDegreeCondition) := by positivity
  refine ⟨A * (72 * n * M + 24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) + 1 + K * (60 * n * MvPolynomialTotalDegreeCondition), by linarith,
    fun T u0 hu0 hT => ?_⟩
  have hValueEqZero_27 : 0 < u0 := by linarith
  have hT0Impl : 0 ≤ T := by linarith
  set B : ℝ := logInProof_27 u0 T with maxInProof_117
  have hbasisInl : Real.log 2 ≤ B := logBound_388 hu0 hT
  have hLeTransIdentity_57 : 2 / 3 ≤ B := by linarith [Real.log_two_gt_d9]
  have hB0 : 0 ≤ B := by linarith
  set F : G → ℝ → ℝ := target γ ψ u0 T with spaceCircleMap
  have hFc : ∀ τ, Continuous (cexpInProof_4 T (F τ)) := continuousCexp_2 γ ψ hValueEqZero_27 hT0Impl
  set N : ℝ → ℝ := fun t => ∑ τ : G, ‖cexpInProof_4 T (F τ) t‖ ^ 2 with denInProof_14
  have hNBound_5 : Continuous N := continuous_finset_sum _ fun τ _ => ((hFc τ).norm).pow 2
  have inlInr : ∀ t, 0 ≤ N t := fun t => Finset.sum_nonneg fun τ _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => 1 / (1 + t ^ 2) + 1 / (1 + (t + γ) ^ 2) + 1 / (1 + (t - γ) ^ 2)
    with finitePlaceLog_9
  have hUnivGtGood_2 : ∀ t, N t ≤ 3 * n * (2 * (B ^ 2 + 4)) * g t := by
    intro t
    refine (cexpLeCard hψ hValueEqZero_27 hT0Impl t).trans ?_
    have h1 := cexpLeLog_2 hValueEqZero_27 hT0Impl t
    have h2 := cexpLeLog_2 hValueEqZero_27 hT0Impl (t + γ)
    have h3 := cexpLeLog_2 hValueEqZero_27 hT0Impl (t - γ)
    have valuationIdentity_252 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖cexpInProof_9 u0 T t‖ ^ 2 + ‖cexpInProof_9 u0 T (t + γ)‖ ^ 2 +
          ‖cexpInProof_9 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (2 * (B ^ 2 + 4) / (1 + t ^ 2) +
          2 * (B ^ 2 + 4) / (1 + (t + γ) ^ 2) + 2 * (B ^ 2 + 4) / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [finitePlaceLog_9]; ring
  have hPowEqBy_547 : ∀ t, (∀ c ∈ S, r < |t - c|) → N t ≤ 3 * n * (8 / r ^ 2) * g t := by
    intro t ht
    have h0 := ht 0 (by rw [hS]; simp)
    have h1 := ht (-γ) (by rw [hS]; simp)
    have h2 := ht γ (by rw [hS]; simp)
    rw [sub_zero] at h0
    rw [sub_neg_eq_add] at h1
    refine (cexpLeCard hψ hValueEqZero_27 hT0Impl t).trans ?_
    have e1 := cexpLePow hValueEqZero_27 hT0Impl hr0 hr1 h0.le
    have e2 := cexpLePow hValueEqZero_27 hT0Impl hr0 hr1 h1.le
    have e3Impl := cexpLePow hValueEqZero_27 hT0Impl hr0 hr1 h2.le
    have valuationIdentity_252 : 0 ≤ 3 * n := by positivity
    calc 3 * n * (‖cexpInProof_9 u0 T t‖ ^ 2 + ‖cexpInProof_9 u0 T (t + γ)‖ ^ 2 +
          ‖cexpInProof_9 u0 T (t - γ)‖ ^ 2) ≤ 3 * n * (8 / r ^ 2 / (1 + t ^ 2) +
          8 / r ^ 2 / (1 + (t + γ) ^ 2) + 8 / r ^ 2 / (1 + (t - γ) ^ 2)) := by
          gcongr
      _ = _ := by simp only [finitePlaceLog_9]; ring
  have hbmImpl : Measurable fun t : ℝ => ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2) :=
    ((continuousCexp hValueEqZero_27 hT0Impl).norm.pow 2).measurable.ennreal_ofReal
  have hENNRealEqBy_2 : ∫⁻ t, ENNReal.ofReal (N t) ≤ ENNReal.ofReal (72 * n * B) := by
    have hENNRealIdentity_15 : ∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T (t + γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2) :=
      lintegral_add_right_eq_self (fun t => ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2)) γ
    have hENNRealIdentity_13 : ∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T (t - γ)‖ ^ 2) =
        ∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2) :=
      lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2)) γ
    have hPowIdentity_15 := eNNRealBound_32 hValueEqZero_27 hT0Impl
    calc ∫⁻ t, ENNReal.ofReal (N t) ≤ ∫⁻ t, ENNReal.ofReal (3 * n) *
          (ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2) + ENNReal.ofReal (‖cexpInProof_9 u0 T (t + γ)‖ ^ 2) +
            ENNReal.ofReal (‖cexpInProof_9 u0 T (t - γ)‖ ^ 2)) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (cexpLeCard hψ hValueEqZero_27 hT0Impl t)
      _ = ENNReal.ofReal (3 * n) * ((∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2)) +
          (∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T (t + γ)‖ ^ 2)) +
          ∫⁻ t, ENNReal.ofReal (‖cexpInProof_9 u0 T (t - γ)‖ ^ 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left (f := fun t => ENNReal.ofReal (‖cexpInProof_9 u0 T t‖ ^ 2) +
              ENNReal.ofReal (‖cexpInProof_9 u0 T (t + γ)‖ ^ 2))
              (hbmImpl.add (hbmImpl.comp (measurable_id.add_const γ))),
            lintegral_add_left hbmImpl]
      _ ≤ ENNReal.ofReal (3 * n) * (ENNReal.ofReal (8 * B) + ENNReal.ofReal (8 * B) +
          ENNReal.ofReal (8 * B)) := by
          rw [hENNRealIdentity_15, hENNRealIdentity_13]
          gcongr
      _ = ENNReal.ofReal (72 * n * B) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have eNNRealOfReal_11 : ∫⁻ t, ENNReal.ofReal (N t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hENNRealEqBy_2
  have hWDvdN : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * N t) ≤
      ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * N t) ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
            ENNReal.ofReal (|D.expBound k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left (hUnivGtGood_2 t) (abs_nonneg (D.expBound k δ t))
          linarith
      _ = ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) *
          ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4))) * ENNReal.ofReal MvPolynomialTotalDegreeCondition := by
          gcongr
          exact hCt k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  have hIntegralLtIndicator : ∀ k δ, 0 < δ → δ ≤ 1 → ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
      (fun t => ENNReal.ofReal (|D.expBound k δ t| * N t)) t ≤
        ENNReal.ofReal (3 * n * (8 / r ^ 2) * MvPolynomialTotalDegreeCondition) := by
    intro k δ hδ hδ1
    calc ∫⁻ t, {t | ∀ c ∈ S, r < |t - c|}.indicator
          (fun t => ENNReal.ofReal (|D.expBound k δ t| * N t)) t ≤ ∫⁻ t,
          ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal (|D.expBound k δ t| * g t) := by
          refine lintegral_mono fun t => ?_
          rw [Set.indicator_apply]
          split_ifs with ht
          · rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_left (hPowEqBy_547 t ht) (abs_nonneg (D.expBound k δ t))
            linarith
          · exact zero_le
      _ = ENNReal.ofReal (3 * n * (8 / r ^ 2)) *
          ∫⁻ t, ENNReal.ofReal (|D.expBound k δ t| * g t) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (3 * n * (8 / r ^ 2)) * ENNReal.ofReal MvPolynomialTotalDegreeCondition := by
          gcongr
          exact hCt k δ hδ hδ1
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  refine ⟨?_, fun δ hδ hδ1 => ?_⟩
  ·
    set q : D.idx → ℝ → ℝ := fun k t => (D.conjIdentity T k F F t).re with circleMapInProof_6
    have hqc : ∀ k, Continuous (q k) := fun k =>
      Complex.continuous_re.comp (continuousConjIdentity D T k hFc)
    set m : D.idx → ℝ → ℝ := fun k c => (analyticOrderNatAt (D.fn k) (1 / 2 + c * I) : ℝ)
      with hMulEqUnits
    set L : ℝ := ∑ k, ∑ c ∈ S, m k c * (Real.pi * q k (c + 0)) with logInProof_181
    have hlim : Filter.Tendsto (fun δ : ℝ => ∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
      tendsto_finset_sum _ fun k _ => tendsto_finset_sum _ fun c _ =>
        (filterGtNhdsWithin (h := fun s => q k (c + s))
          ((hqc k).comp (continuous_const.add continuous_id)) hr0).const_mul _
    have logHeightLeFinrank := hlim.eventually (gt_mem_nhds (show L < L + 1 by linarith))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at logHeightLeFinrank
    obtain ⟨ε, hε, hSubMemIdentity⟩ := logHeightLeFinrank
    refine ⟨min r (ε / 2), lt_min hr0 (half_pos hε), fun δ hδ hValueNonneg => ?_⟩
    have hδr : δ ≤ r := hValueNonneg.trans (min_le_left _ _)
    have hδ1 : δ ≤ 1 := hδr.trans hr1
    have hMvPolynomialEqMul : dist δ 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      linarith [min_le_right r (ε / 2)]
    have hP := hSubMemIdentity hMvPolynomialEqMul hδ
    set E : ℝ := M * (72 * n * B) + 3 * n * (8 / r ^ 2) * MvPolynomialTotalDegreeCondition with polynomialAeval_29
    have hk : ∀ k, ∫ t, D.expBound k δ t * q k t ≤
        (∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
          (∑ σ : G, ‖D.coef σ k‖) * E := by
      intro k
      have hCoefEqSumNonneg : 0 ≤ ∑ σ : G, ‖D.coef σ k‖ := Finset.sum_nonneg fun σ _ => norm_nonneg _
      refine (integralLeENNReal (S := S) (m := m k) hr0 hδ hδr hM0Impl hCoefEqSumNonneg hsep
        (continuousExpBound D k hδ) (hqc k) hNBound_5 inlInr (fun t => ?_) (fun c hc s hs => ?_)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hWDvdN k δ hδ hδ1)) eNNRealOfReal_11).trans ?_
      · exact (Complex.abs_re_le_norm _).trans (conjIdentityLeCoef D T k F t)
      · exact (hMf k c δ s hδ (hδr.trans (hByIdentity_824 k c hc)) (hs.trans (hByIdentity_824 k c hc))).trans
          (hByIdentity_856 k c hc)
      · have t1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hENNRealEqBy_2
        have t2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hIntegralLtIndicator k δ hδ hδ1)
        gcongr
        rw [polynomialAeval_29]
        gcongr
    have hL : L = Real.pi * ∑ c ∈ S,
        (hform (D.aevalIdentity_4 c) (fun τ => cexpInProof_4 T (F τ) c)).re := by
      rw [logInProof_181, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← analyticOrderNatAtEqHform D T c F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hMulEqUnits, circleMapInProof_6, add_zero]
      ring
    have hsum : D.expBoundConjIdentity T δ F ≤ (∑ k, ∑ c ∈ S,
        m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) + A * E := by
      calc D.expBoundConjIdentity T δ F = ∑ k, ∫ t, D.expBound k δ t * q k t := rfl
        _ ≤ ∑ k, ((∑ c ∈ S, m k c * ∫ s in (-r)..r, δ / (δ ^ 2 + s ^ 2) * q k (c + s)) +
            (∑ σ : G, ‖D.coef σ k‖) * E) := Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hA]; rfl
    have hE : A * E = A * (72 * n * M) * B + A * (24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) := by
      rw [polynomialAeval_29]
      ring
    have f1 : 0 ≤ A * (24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) * B := by positivity
    have f2 : 0 ≤ A * (72 * n * M) := by positivity
    have f3Impl : 0 ≤ K * (60 * n * MvPolynomialTotalDegreeCondition) * (B + 1) := by positivity
    rw [← hL]
    nlinarith
  ·
    have frameInProof_8 : B ^ 2 + 4 ≤ 10 * B ^ 2 := by nlinarith only [hLeTransIdentity_57]
    have hcompleteInProof : D.eNNReal_4 T δ F ≤ ∑ _k : D.idx,
        ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition) := by
      unfold MatrixInProof_3.eNNReal_4
      exact Finset.sum_le_sum fun k _ => hWDvdN k δ hδ hδ1
    have hcountImpl : ∑ _k : D.idx, ENNReal.ofReal (3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition) =
        ENNReal.ofReal (K * (3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hK0, hK,
        ENNReal.ofReal_natCast]
    have g1 : 0 ≤ (A * (72 * n * M + 24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) + 1) * B ^ 2 :=
      mul_nonneg (by linarith only [hcomapImpl]) (sq_nonneg B)
    have g2 : 0 ≤ n * MvPolynomialTotalDegreeCondition := mul_nonneg hn0Impl hOfReal_14
    have continuousLinearMapInProof : 3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition ≤ 60 * n * MvPolynomialTotalDegreeCondition * B ^ 2 := by
      have e1 : 3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition = (n * MvPolynomialTotalDegreeCondition) * (6 * (B ^ 2 + 4)) := by ring
      have e2 : 60 * n * MvPolynomialTotalDegreeCondition * B ^ 2 = (n * MvPolynomialTotalDegreeCondition) * (60 * B ^ 2) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (by linarith only [frameInProof_8]) g2
    have subgroupInProof_2 := mul_le_mul_of_nonneg_left continuousLinearMapInProof hK0
    have e : (A * (72 * n * M + 24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) + 1 + K * (60 * n * MvPolynomialTotalDegreeCondition)) * B ^ 2 =
        (A * (72 * n * M + 24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) + 1) * B ^ 2 + K * (60 * n * MvPolynomialTotalDegreeCondition * B ^ 2) := by
      ring
    have decayLog : K * (3 * n * (2 * (B ^ 2 + 4)) * MvPolynomialTotalDegreeCondition) ≤
        (A * (72 * n * M + 24 * n * MvPolynomialTotalDegreeCondition / r ^ 2) + 1 + K * (60 * n * MvPolynomialTotalDegreeCondition)) * B ^ 2 := by
      rw [e]
      linarith only [g1, subgroupInProof_2]
    exact (hcompleteInProof.trans_eq hcountImpl).trans (ENNReal.ofReal_le_ofReal decayLog)

end ArtinLSeries.AnalyticOrderNatAtDivTheory
