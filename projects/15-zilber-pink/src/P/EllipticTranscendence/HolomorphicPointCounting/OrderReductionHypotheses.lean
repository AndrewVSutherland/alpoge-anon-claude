import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.ValuationIdentity
import P.EllipticTranscendence.HolomorphicPointCounting.PolynomialEval
import P.EllipticTranscendence.HolomorphicPointCounting.MvPolynomial

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory

open Metric Finset

noncomputable section

variable {n : ℕ}

def IndepCondition (P : cardCharZero n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) : Prop :=
  (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ HsInProof, P.β u k₀ = w) ∧ Indep P (matrixInProof_121 S i k i' k') ∧
    v1 ∈ S ∧ (v1 = i ∨ v1 = k) ∧ v1 ≠ i' ∧ v1 ≠ k' ∧ v2 ∈ S ∧ (v2 = i' ∨ v2 = k')

def OrderReductionHypotheses (P : cardCharZero n) (S : Finset (Fin n)) (i k i' k' : Fin n) (subringMvPolynomial : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (T : ℝ) : Prop :=
  (subringMvPolynomial : Set ℂ) ⊆ R ∧ (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 0 (x u)) (P.β u i) (P.β u k)) ∧
    (∀ u ∈ subringMvPolynomial, DetCondition (matrixInProof_335 1 (x u)) (P.β u i') (P.β u k')) ∧
    (i = k → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 0 (x u))) ∧ (i' = k' → ∀ u ∈ subringMvPolynomial, MatrixScalarCondition (matrixInProof_335 1 (x u))) ∧
    (∀ u ∈ subringMvPolynomial, ∀ j, |(x u j : ℝ)| ≤ T) ∧
    ((∀ s ∈ matrixInProof_121 S i k i' k', P.e s = 0) ∨ ∀ u ∈ subringMvPolynomial, u.im ≤ T)

theorem orderReductionHypotheses_8 {P : cardCharZero n} {S : Finset (Fin n)} {i k i' k' : Fin n} {subringMvPolynomial : Finset ℂ}
    {x : ℂ → Fin 8 → ℤ} {T : ℝ} (h : OrderReductionHypotheses P S i k i' k' subringMvPolynomial x T) {finiteSet_14 : Finset ℂ} (hs : finiteSet_14 ⊆ subringMvPolynomial) :
    OrderReductionHypotheses P S i k i' k' finiteSet_14 x T := by
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ := h
  refine ⟨(Finset.coe_subset.2 hs).trans h1, fun u hu => h2 u (hs hu), fun u hu => h3 u (hs hu),
    fun e u hu => h4 e u (hs hu), fun e u hu => h5 e u (hs hu), fun u hu => h6Impl u (hs hu), ?_⟩
  rcases h7 with h | h
  · exact Or.inl h
  · exact Or.inr fun u hu => h u (hs hu)

theorem valueEqZero_46 {P : cardCharZero n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : IndepCondition P S i k i' k' v1 v2) {subringMvPolynomial : Finset ℂ} {x : ℂ → Fin 8 → ℤ} {T : ℝ}
    (h : OrderReductionHypotheses P S i k i' k' subringMvPolynomial x T) (z δ : ℕ) (hz2 : 2 ≤ z) (hZBound_5 : z ≤ 8) (hδ : 1 ≤ δ)
    (hst : MvPolynomialSmallAevalIsLeftData z δ (subringMvPolynomial : Set ℂ) x) :
    ∃ Q : CardCarrier_4 (z - 1) → (Fin 8 → ℕ) → MvPolynomial (matrixInProof_121 S i k i' k') ℂ,
      (∀ J' : CardCarrier_4 (z - 1), ∃ α ∈ antidiagonalTupleFilter J'.1 (8 * (2 ^ 39 * δ ^ 8)), Q J' α ≠ 0) ∧
      (∀ J' α s, (Q J' α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
      ∀ J' : CardCarrier_4 (z - 1), ∀ u ∈ subringMvPolynomial, ∑ α ∈ antidiagonalTupleFilter J'.1 (8 * (2 ^ 39 * δ ^ 8)),
        MvPolynomial.eval (fun s : matrixInProof_121 S i k i' k' => P.β u s) (Q J' α) * mvPowerSeries_8 (x u) α = 0 := by
  obtain ⟨hc, -, hV1Membership, hv1, hV1Distinct_2, hV1Distinct, hV2Membership, hv2Impl⟩ := hs
  obtain ⟨hR, hM0Impl, hM1, inlInr, hN1, -, -⟩ := h
  have H := fun J' : CardCarrier_4 (z - 1) => JInvariantUnlikelyIntersections.H.polynomialEval_6 n P S i k i' k' v1 v2 subringMvPolynomial x z δ hc hV1Membership hv1 hV1Distinct_2
    hV1Distinct hV2Membership hv2Impl (hR.trans rInclusion) hM0Impl hM1 inlInr hN1 hz2 hZBound_5 hδ hst J'.1 J'.2
  choose Q hQ1Impl hQ2Impl hPowBound_80 using H
  exact ⟨Q, hQ1Impl, hQ2Impl, hPowBound_80⟩

theorem valueEqZero_1195 (P : cardCharZero n) {S₀ : Finset (Fin n)} (d : ℕ)
    (Q : CardCarrier_4 1 → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) (x : ℂ → Fin 8 → ℤ) (u : ℂ)
    (hrel : ∀ J' : CardCarrier_4 1, ∑ α ∈ antidiagonalTupleFilter J'.1 d,
      MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α) * mvPowerSeries_8 (x u) α = 0)
    (U : Set ℂ) (hclImpl : FrameTopSideSideData (countableAlgebraicNumbers P d Q) (1 / 8) (1 / 8) U) (hu : u ∈ U) : x u = 0 := by
  obtain ⟨t, ch, ht, hd, hb, h0, happ⟩ := hclImpl
  funext j0Impl
  let a : CardCarrier_4 1 := ⟨{j0Impl}, by simp⟩
  have htu : t u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; linarith [ht u hu]
  have hmaps : Set.MapsTo (ch a) (ball 0 1) (closedBall (ch a 0) 3) := by
    intro q hq
    rw [mem_closedBall, dist_eq_norm]
    calc ‖ch a q - ch a 0‖ ≤ ‖ch a q‖ + ‖ch a 0‖ := norm_sub_le _ _
      _ ≤ 3 := by rw [h0 a]; linarith [hb a q hq]
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd a) hmaps htu
  rw [dist_eq_norm, dist_zero_right] at hs
  have hs' : ‖ch a (t u) - ch a 0‖ ≤ 1 / 2 := by
    have := ht u hu
    linarith
  have hlowImpl : 1 / 2 ≤ ‖ch a (t u)‖ := by
    have := norm_sub_norm_le (ch a 0) (ch a (t u))
    rw [h0 a, norm_sub_rev] at this
    linarith
  obtain ⟨l, hl⟩ := happ u hu a
  have hNeInProof : countableAlgebraicNumbers P d Q a u ≠ 0 := by
    intro h
    rw [h, smul_zero, zero_sub, norm_neg] at hl
    linarith
  obtain ⟨α, hα⟩ : ∃ α, countableAlgebraicNumbers P d Q a u α ≠ 0 := by
    by_contra h
    push Not at h
    exact hNeInProof (funext h)
  have hr := hrel a
  rw [Finset.sum_eq_single_of_mem α.1 α.2
    (fun b hb hNeInProof => absurd (keySingleMem j0Impl d b hb α.1 α.2) hNeInProof)] at hr
  have hx : mvPowerSeries_8 (x u) α.1 = 0 := (mul_eq_zero.1 hr).resolve_left hα
  unfold mvPowerSeries_8 at hx
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.1 hx
  obtain ⟨hxj, hAEStronglyMeasurableIdentity⟩ := pow_eq_zero_iff'.1 hj
  have hjj : j = j0Impl := by
    by_contra hne'
    have hAestronglyMeasurableIdentity := α.2
    simp only [antidiagonalTupleFilter, Finset.mem_filter] at hAestronglyMeasurableIdentity
    exact hAEStronglyMeasurableIdentity (hAestronglyMeasurableIdentity.2 j (by simp [a, hne']))
  subst hjj
  simpa using hxj

theorem binaryPolynomialLam {P : cardCharZero n} {S : Finset (Fin n)} {i k i' k' v1 v2 : Fin n}
    (hs : IndepCondition P S i k i' k' v1 v2) (ε : ℝ) (hε : 0 < ε) :
    ∀ w : ℕ, w ≤ 6 → ∀ δ : ℕ, 1 ≤ δ → ∃ C : ℝ, ∃ T1 : ℕ, ∀ (T : ℕ) (subringMvPolynomial : Finset ℂ)
      (x : ℂ → Fin 8 → ℤ), T1 ≤ T → OrderReductionHypotheses P S i k i' k' subringMvPolynomial x T → MvPolynomialSmallAevalIsLeftData (w + 2) δ (subringMvPolynomial : Set ℂ) x →
        (subringMvPolynomial.card : ℝ) ≤ C * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
  classical
  intro w
  induction w with
  | zero =>
    intro _ δ hδ
    obtain ⟨Cc, hSumNonnegIdentity_4, hcov⟩ := valuationIdentity_6 P (matrixInProof_121 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    refine ⟨Cc * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2) * 3, 2, ?_⟩
    intro T subringMvPolynomial x hT h hst
    obtain ⟨Q, hQne, hDegreeEqWithBot, hQrel⟩ := valueEqZero_46 hs h 2 δ le_rfl (by norm_num) hδ hst
    have hT2Impl : (2 : ℝ) ≤ T := by exact_mod_cast hT
    obtain ⟨m, W, hm, hcvImpl, hW⟩ := hcov (2 - 1) Q hDegreeEqWithBot hQne subringMvPolynomial T (1 / 8) (1 / 8) h.1 hT2Impl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.2.2.2.2.2.2
    have hB : ∀ j, ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) ≤ 3 := by
      intro j
      rcases hW j with hc | hc
      · have hempty : subringMvPolynomial.filter (fun u => u ∈ W j) = ∅ := by
          apply Finset.filter_eq_empty_iff.2
          intro u hu hElimInrIdentity
          have h0 := valueEqZero_1195 P _ Q x u (fun J' => hQrel J' u hu) _ hc ⟨hElimInrIdentity, hu⟩
          have hdetImpl := (h.2.1 u hu).1
          rw [h0] at hdetImpl
          simp [matrixInProof_335, Matrix.det_fin_two] at hdetImpl
        rw [hempty]
        norm_num
      · exact hc
    have hcard := cardLeMul_8 subringMvPolynomial m W hcvImpl 3 hB
    have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
    have differentiableOnEqExp : Real.log (T / (1 / 8)) ^ 2 ≤ 16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε) := by
      have e8 : (T : ℝ) / (1 / 8) = 8 * T := by ring
      have h4 : Real.log ((T : ℝ) ^ 4) = 4 * Real.log T := by
        rw [Real.log_pow]; norm_num
      have h8Impl : Real.log (T / (1 / 8)) ≤ 4 * Real.log T := by
        rw [← h4, e8]
        apply Real.log_le_log (by positivity)
        have hLogIdentity_84 : (8 : ℝ) ≤ (T : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT2Impl 3
          norm_num at this
          linarith
        have idealInProof_69 : (T : ℝ) ^ 4 = T * T ^ 3 := by ring
        nlinarith
      have h0 : 0 ≤ Real.log (T / (1 / 8)) := Real.log_nonneg (by rw [e8]; linarith)
      have := logLePow_31 T (3 * ε) coefficientNormInProof (by positivity)
      nlinarith
    calc (subringMvPolynomial.card : ℝ) ≤ m * 3 := hcard
      _ ≤ (Cc * (1 / 8 : ℝ)⁻¹ ^ 2 * Real.log (T / (1 / 8)) ^ 2) * 3 :=
          mul_le_mul_of_nonneg_right hm (by norm_num)
      _ ≤ (Cc * (1 / 8 : ℝ)⁻¹ ^ 2 * (16 * (2 / (3 * ε)) ^ 2 * (T : ℝ) ^ (3 * ε))) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left differentiableOnEqExp (mul_nonneg hSumNonnegIdentity_4 (by positivity))
      _ = _ := by rw [Nat.cast_zero, zero_add, mul_one]; ring
  | succ w ih =>
    intro hw δ hδ
    have hd1Impl : 1 ≤ 8 * (2 ^ 39 * δ ^ 8) := by
      have : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
      have : 1 ≤ 2 ^ 39 := Nat.one_le_two_pow
      nlinarith
    obtain ⟨realInProof_37, algebraMapInProof_148, powerSeries, hPowerSeriesAntidiagonalTuple⟩ := JInvariantUnlikelyIntersections.H.antidiagonalTupleInProof_4 (8 * (2 ^ 39 * δ ^ 8))
      (Finset.Nat.antidiagonalTuple 8 (8 * (2 ^ 39 * δ ^ 8))).card ε hd1Impl hε
    have hD1 : 1 ≤ antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε := by
      have hh : 1 ≤ antidiagonalTupleInProof_2 ε := by
        unfold antidiagonalTupleInProof_2
        exact Nat.one_le_iff_ne_zero.2 (by
          have : 0 < 16 / ε := by positivity
          exact (Nat.ceil_pos.2 this).ne')
      have hp : 1 ≤ (8 * (2 ^ 39 * δ ^ 8)) ^ 8 := Nat.one_le_pow _ _ hd1Impl
      have h2 : 2 ≤ 2 ^ 26 * (8 * (2 ^ 39 * δ ^ 8)) ^ 8 * antidiagonalTupleInProof_2 ε := by
        have : 2 ≤ 2 ^ 26 := by norm_num
        calc 2 ≤ 2 ^ 26 * 1 * 1 := by norm_num
          _ ≤ _ := by gcongr
      unfold antidiagonalTupleInProof antidiagonalTupleInProof_3
      omega
    obtain ⟨C', hAntidiagonalTuple_2, hIH⟩ := ih (by omega) (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε) hD1
    obtain ⟨Cc, hSumNonnegIdentity_4, hcov⟩ := valuationIdentity_6 P (matrixInProof_121 S i k i' k') hs.2.1 (2 ^ 39 * δ ^ 8)
      (8 * (2 ^ 39 * δ ^ 8))
    have hValuePos_38 : 0 < min realInProof_37 (1 / 2) := lt_min algebraMapInProof_148 (by norm_num)
    refine ⟨Cc * (4 / (min realInProof_37 (1 / 2)) ^ 2) *
      ((2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|),
      max (max powerSeries hAntidiagonalTuple_2) 2, ?_⟩
    intro T subringMvPolynomial x hT h hst
    have hT0Impl : powerSeries ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
    have hMulBound_26 : hAntidiagonalTuple_2 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
    have hT2Impl : 2 ≤ T := le_trans (le_max_right _ _) hT
    have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT2Impl
    have hLtOfLtOfLeIdentity : (0 : ℝ) < T := by linarith
    obtain ⟨Q, hQne, hDegreeEqWithBot, hQrel⟩ := valueEqZero_46 hs h (w + 1 + 2) δ (by omega) (by omega) hδ hst
    have hLtOfLeOfLtIdentity := Real.rpow_pos_of_pos hLtOfLtOfLeIdentity (-ε)
    have hPowIdentity_732 : (T : ℝ) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hr0 : 0 < min realInProof_37 (1 / 2) * (T : ℝ) ^ (-ε) / 2 := by positivity
    have hr4 : min realInProof_37 (1 / 2) * (T : ℝ) ^ (-ε) / 2 ≤ 1 / 4 := by
      have := min_le_right realInProof_37 (1 / 2 : ℝ)
      nlinarith
    have hValueNonneg_21 : 0 < (T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) :=
      Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
    have hLe_72 : (T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ 1 / 4 := by
      have h1 : (T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)) ≤ (T : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by
          have : (0 : ℝ) ≤ (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) := Nat.cast_nonneg _
          linarith)
      have h2 : (T : ℝ) ^ (-(2 : ℝ)) = 1 / (T : ℝ) ^ 2 := by
        rw [Real.rpow_neg hLtOfLtOfLeIdentity.le, Real.rpow_two, one_div]
      have h3 : 1 / (T : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      calc _ ≤ _ := h1
        _ = _ := h2
        _ ≤ 1 / 4 := h3
    obtain ⟨m, W, hm, hcvImpl, hW⟩ := hcov (w + 1 + 2 - 1) Q hDegreeEqWithBot hQne subringMvPolynomial T
      (min realInProof_37 (1 / 2) * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
      h.1 hTr hr0 hr4 hValueNonneg_21 hLe_72 h.2.2.2.2.2.2
    have hA1 : (1 : ℝ) ≤ (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have hB : ∀ j, ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) ≤
        (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      intro j
      rcases hW j with hc | hc
      · have hUs : ((subringMvPolynomial.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) ⊆ W j ∩ subringMvPolynomial := by
          intro u hu
          have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
          exact ⟨hu'.2, hu'.1⟩
        have hc' := JInvariantUnlikelyIntersections.A.hlInProof _ _ (countableAlgebraicNumbers P (8 * (2 ^ 39 * δ ^ 8)) Q)
          (min realInProof_37 (1 / 2) * (T : ℝ) ^ (-ε) / 2) (realInProof_37 * (T : ℝ) ^ (-ε) / 2)
          ((T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2)))
          ((T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) _ _
          (by
            apply div_le_div_of_nonneg_right _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) hLtOfLeOfLtIdentity.le)
          le_rfl hUs hc
        obtain ⟨t, ch, algebraMapInProof_149⟩ := (iffIff_13 _ _ _ _).1 hc'
        have hrel : MvPolynomialTotalDegreeCondition_21 (w + 1 + 2) (8 * (2 ^ 39 * δ ^ 8)) (countableAlgebraicNumbers P (8 * (2 ^ 39 * δ ^ 8)) Q) x
            ((subringMvPolynomial.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ) := by
          intro J' u hu
          have hu' : u ∈ subringMvPolynomial := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1
          exact (Finset.sum_coe_sort (antidiagonalTupleFilter J'.1 (8 * (2 ^ 39 * δ ^ 8)))
            (fun α => MvPolynomial.eval (fun s : matrixInProof_121 S i k i' k' => P.β u s) (Q J' α) *
              mvPowerSeries_8 (x u) α)).trans (hQrel J' u hu')
        have hxb : ∀ u ∈ ((subringMvPolynomial.filter (fun u => u ∈ W j) : Finset ℂ) : Set ℂ), ∀ j',
            |(x u j' : ℝ)| ≤ (T : ℝ) :=
          fun u hu j' => h.2.2.2.2.2.1 u (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1 j'
        have hMonoIdentity_11 := hPowerSeriesAntidiagonalTuple (w + 1 + 2) x T _ (countableAlgebraicNumbers P (8 * (2 ^ 39 * δ ^ 8)) Q) t ch (by omega)
          (by omega) (fun J' => cardLeAntidiagonalTuple J'.1 _) hT0Impl hxb hrel algebraMapInProof_149
        have hFilterIdentity_27 := hIH T (subringMvPolynomial.filter (fun u => u ∈ W j)) x hMulBound_26
          (orderReductionHypotheses_8 h (Finset.filter_subset _ _)) hMonoIdentity_11
        calc _ ≤ C' * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := hFilterIdentity_27
          _ ≤ |C'| * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith
      · calc _ ≤ 3 := hc
          _ ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by nlinarith [abs_nonneg C']
    have hcard := cardLeMul_8 subringMvPolynomial m W hcvImpl _ hB
    have hte := Real.rpow_pos_of_pos hLtOfLtOfLeIdentity ε
    have hr2Impl : (min realInProof_37 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 =
        4 / (min realInProof_37 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε) := by
      have ht : (T : ℝ) ^ (-ε) = ((T : ℝ) ^ ε)⁻¹ := Real.rpow_neg hLtOfLtOfLeIdentity.le ε
      have ht2Impl : (T : ℝ) ^ (2 * ε) = ((T : ℝ) ^ ε) ^ 2 := by
        rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul hLtOfLtOfLeIdentity.le, Real.rpow_two]
      rw [ht, ht2Impl]
      have h1 : min realInProof_37 (1 / 2) ≠ 0 := hValuePos_38.ne'
      have h2 : (T : ℝ) ^ ε ≠ 0 := hte.ne'
      field_simp
      ring
    have differentiableOnEqExp : Real.log (T / (T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) =
        (2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) * Real.log T := by
      rw [Real.log_div hLtOfLtOfLeIdentity.ne' hValueNonneg_21.ne', Real.log_rpow hLtOfLtOfLeIdentity]
      ring
    have hls := logLePow_31 T ε (by linarith) hε
    have hexpImpl : (T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) =
        (T : ℝ) ^ (3 * ε * (((w + 1 : ℕ) : ℝ) + 1)) := by
      rw [← Real.rpow_add hLtOfLtOfLeIdentity, ← Real.rpow_add hLtOfLtOfLeIdentity]
      congr 1
      push_cast
      ring
    have hA0Impl : 0 ≤ (3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1)) := by
      have := abs_nonneg C'
      positivity
    calc (subringMvPolynomial.card : ℝ) ≤ m * ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := hcard
      _ ≤ (Cc * (min realInProof_37 (1 / 2) * (T : ℝ) ^ (-ε) / 2)⁻¹ ^ 2 *
            Real.log (T / (T : ℝ) ^ (-(2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 2))) ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hm hA0Impl
      _ = Cc * (4 / (min realInProof_37 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * Real.log T ^ 2) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          rw [hr2Impl, differentiableOnEqExp]; ring
      _ ≤ Cc * (4 / (min realInProof_37 (1 / 2)) ^ 2 * (T : ℝ) ^ (2 * ε)) *
            ((2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * ((2 / ε) ^ 2 * (T : ℝ) ^ ε)) *
            ((3 + |C'|) * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by
          apply mul_le_mul_of_nonneg_right _ hA0Impl
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hSumNonnegIdentity_4 (by positivity))
          exact mul_le_mul_of_nonneg_left hls (by positivity)
      _ = (Cc * (4 / (min realInProof_37 (1 / 2)) ^ 2) *
            ((2 * (antidiagonalTupleInProof (8 * (2 ^ 39 * δ ^ 8)) ε : ℝ) + 3) ^ 2 * (2 / ε) ^ 2) * (3 + |C'|)) *
            ((T : ℝ) ^ (2 * ε) * (T : ℝ) ^ ε * (T : ℝ) ^ (3 * ε * ((w : ℝ) + 1))) := by ring
      _ = _ := by rw [hexpImpl]

end

end JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory
