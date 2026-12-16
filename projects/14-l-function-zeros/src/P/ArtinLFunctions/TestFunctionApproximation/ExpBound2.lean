module

public import P.ArtinLFunctions.TestFunctionApproximation.ExpBound3
public import P.ArtinLFunctions.TestFunctionApproximation.MulLePoly
public import P.ArtinLFunctions.TestFunctionApproximation.TargetIdentity

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

set_option maxHeartbeats 800000 in
theorem expBound_141 {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 C1 δ γ : ℝ} {ψ : G → ℂ}
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) (hη : 0 < η) (hLe_63 : η ≤ β) (hLe_128 : β ≤ 1 / 16) (hMulBound_41 : 4 * β ≤ Δ)
    (hLe_59 : Δ ≤ 1 / 4) (hε : 0 < ε) (hLtInProof_15 : ε < 1 / 8) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hu0 : 1 ≤ 2 * ε * T) (logInProof_164 : 4 * Real.log (1 / ε + 1) ≤ T)
    (startInProof : ∀ (τ : G) (b n k : ℕ), 0 ≤ φ τ b n k ∧ φ τ b n k ≤ n)
    (expInProof_152 : ∀ (τ : G) (b n k : ℕ), β < ((k : ℝ) + 1) * η → φ τ b n k = 0)
    (measurableInProof_43 : ∀ (τ : G) (b n : ℕ), Real.exp (ε * T) ≤ n → (n : ℝ) ≤ Real.exp (9 / 10 * T) →
      c1 * n ≤ η * ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k)
    {r : ℕ} (hr : (r : ℝ) * Δ + Δ ≤ T) (τ : G)
    (hRangeFilterMembership : ∀ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊) :
    (∀ s : ℕ, 0 ≤ targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) ∧
      ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) ≤ 1 ∧
      ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
          ((expInProof_42 ε T Δ r : ℝ) ^ 2 * Real.exp (-((s : ℝ) * η)) *
              (C1 * Real.log (expInProof_42 ε T Δ r) + δ * T) +
            rexpInProof T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) *
              eNNRealLeMetric T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) / Fintype.card G) ≤
        expInProof_60 ε T Δ c1 ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
          ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
            ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
          (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1)) := by
  classical
  have filterInProof_54 : 0 < β := lt_of_lt_of_le hη hLe_63
  have hΔ : 0 < Δ := by linarith
  have hT0Impl : 0 < T := by nlinarith
  have hr0 : (0 : ℝ) ≤ r * Δ := by positivity
  have realInProof_70 : (r : ℝ) * Δ ≤ T := by linarith
  obtain ⟨hn1, hn2, hNeInProof, hLam_8, differentiableOnEqExp, hRangeEqBy_13, hlev, hRangeEqBy_16⟩ :=
    expBound_55 (φ := φ) (c1 := c1) hη hLe_63 hLe_128 hε hLtInProof_15 hc1 hΔ hu0 logInProof_164 startInProof measurableInProof_43 realInProof_70 τ
  have finsuppSingle_54 : ∀ k, 0 ≤ expInProof_43 φ ε T Δ τ r k := fun k => (startInProof _ _ _ _).1
  have hDivNeZeroDistinct_2 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → expInProof_43 φ ε T Δ τ r k = 0 :=
    fun k hk => expInProof_152 _ _ _ _ hk
  obtain ⟨measurableInProof_44, coneInProof_47, hhs, hExp_13, hhv, hSubMembershipLeIntegral, naturalInProof_81, logInProof_171⟩ :=
    uLeEVariationOn (a := (r : ℝ) * Δ) hη hLe_63 hMulBound_41 (by linarith) hr0 finsuppSingle_54 hDivNeZeroDistinct_2
  obtain ⟨htm, htbImpl, -, -⟩ := targetIdentity hψ (γ := γ) (u0 := 2 * ε * T) (by linarith) hT0Impl.le τ
  have hExpEqBy_99 : Real.exp (Δ / 2) ≤ 73 / 64 := by
    have h1 : |Δ / 2| ≤ 1 := by rw [abs_of_pos (by positivity)]; linarith
    have h2 := Real.abs_exp_sub_one_sub_id_le h1
    have h3 := le_abs_self (Real.exp (Δ / 2) - 1 - Δ / 2)
    nlinarith
  set n : ℝ := (expInProof_42 ε T Δ r : ℝ) with hn
  set subMembership := rangeInProof_16 η β (expInProof_43 φ ε T Δ τ r) with subMembershipRange
  set N := expInProof_60 ε T Δ c1 with hXIdentity_2
  set b := 2 * ε * T / (2 * ε * T + r * Δ) with hBEqMatrix
  set I := ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, expRangeFilter η β ((r : ℝ) * Δ) Δ
    (expInProof_43 φ ε T Δ τ r) u with hIdef
  set W := ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, target γ ψ (2 * ε * T) T τ u with hWdef
  have hb0Impl : 0 < b := by positivity
  have hb1 : b ≤ 1 := by rw [hBEqMatrix, div_le_one (by positivity)]; linarith
  have hn0Impl : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hNeInProof
  have hLeTransIdentity_3 : 1 ≤ n := le_trans (Real.one_le_exp (by positivity)) hNeInProof
  have inlInr : 0 < N := by rw [hXIdentity_2]; unfold expInProof_60; positivity
  have hIdealEqPosOfNeZero_3 : 0 < I := lt_of_lt_of_le (by positivity) hSubMembershipLeIntegral
  have hPolynomialGtAlgebraMap : 0 ≤ W := intervalIntegral.integral_nonneg (by nlinarith) (fun u _ => (htbImpl u).1)
  have hW : W ≤ 2 * b * Δ := by
    have hI : IntervalIntegrable (target γ ψ (2 * ε * T) T τ) MeasureTheory.volume
        ((r : ℝ) * Δ) (((r : ℝ) + 1) * Δ) := by
      refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun htm.aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun u => ?_
      show ‖target γ ψ (2 * ε * T) T τ u‖ ≤ ‖(2 : ℝ)‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (htbImpl u).1]
      have h1 := (htbImpl u).2
      have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      norm_num; linarith
    calc W ≤ ∫ u in (r : ℝ) * Δ..((r : ℝ) + 1) * Δ, 2 * b := by
          refine intervalIntegral.integral_mono_on (by nlinarith) hI intervalIntegrable_const ?_
          intro u hu
          refine (htbImpl u).2.trans ?_
          have h1 : (r : ℝ) * Δ ≤ max u 0 := le_trans hu.1 (le_max_left _ _)
          have h2 : 2 * ε * T / (2 * ε * T + max u 0) ≤ b :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
          linarith
      _ = 2 * b * Δ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hcc : targetExp φ η β ε T Δ γ ψ τ r = W / I := rfl
  set cc := targetExp φ η β ε T Δ γ ψ τ r with antidiagonalTupleInProof_7
  have hcc0 : 0 ≤ cc := by rw [hcc]; exact div_nonneg hPolynomialGtAlgebraMap hIdealEqPosOfNeZero_3.le
  have hSubMembershipEqBy_3 : cc * subMembership ≤ 16 * b := by
    have h1 : subMembership * Δ ≤ 8 * I := by linarith [hSubMembershipLeIntegral]
    have h2 : cc * (subMembership * Δ) ≤ cc * (8 * I) := mul_le_mul_of_nonneg_left h1 hcc0
    have h3 : cc * (8 * I) = 8 * W := by rw [hcc]; field_simp
    have h4 : cc * subMembership * Δ ≤ 16 * b * Δ := by linarith [h2, h3, hW]
    exact le_of_mul_le_mul_right h4 hΔ
  have hMulEqBy_267 : cc * n * c1 ≤ 16 * b * η := by
    have h1 : cc * (c1 * n) ≤ cc * (η * subMembership) := mul_le_mul_of_nonneg_left hlev hcc0
    have h2 : cc * (η * subMembership) = η * (cc * subMembership) := by ring
    have h3 : η * (cc * subMembership) ≤ η * (16 * b) := mul_le_mul_of_nonneg_left hSubMembershipEqBy_3 hη.le
    linarith
  have hw0 : ∀ s : ℕ, 0 ≤ cc * N * Real.exp ((s : ℝ) * η / 2) := fun s =>
    mul_nonneg (mul_nonneg hcc0 inlInr.le) (Real.exp_pos _).le
  have hsS : ∀ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, (r : ℝ) * Δ ≤ (s : ℝ) * η := by
    intro s hs
    unfold rangeFilter_9 at hs
    exact (Finset.mem_filter.1 hs).2.1
  have hExpIdentity_102 : N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) =
      c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε) * Real.exp (Δ / 2) /
        (40 * b * η) := by
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add, hXIdentity_2]
    unfold expInProof_60
    field_simp
  have hExpEqBy_29 : ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) ≤ 1 := by
    rw [← Finset.mul_sum]
    calc cc * N * ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2)
        ≤ cc * N * (Δ / η * Real.exp (((r : ℝ) * Δ + Δ) / 2)) :=
          mul_le_mul_of_nonneg_left logInProof_171 (mul_nonneg hcc0 inlInr.le)
      _ = cc * (c1 * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε)) *
            Real.exp (Δ / 2) / (40 * b * η) := by rw [mul_assoc cc N, hExpIdentity_102]; ring
      _ ≤ cc * (c1 * n) * Real.exp (Δ / 2) / (40 * b * η) := by
          gcongr
      _ ≤ 16 * b * η * Real.exp (Δ / 2) / (40 * b * η) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [hMulEqBy_267]) (Real.exp_pos _).le
      _ = 2 / 5 * Real.exp (Δ / 2) := by field_simp; ring
      _ ≤ 1 := by linarith
  refine ⟨hw0, hExpEqBy_29, ?_⟩
  have hLogIdentity_3 : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hClosedBallMembership : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 := by
    have h1 : 0 ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      mul_nonneg (abs_nonneg _) (by positivity)
    have h2 : 0 ≤ δ * T := mul_nonneg hδ hT0Impl.le
    linarith
  set X := |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1 with hAlgebraMapEqEval
  have hLogEqLogNonneg_41 : 0 ≤ Real.log n := Real.log_nonneg hLeTransIdentity_3
  have htermImpl : ∀ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ,
      n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          rexpInProof T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) *
            eNNRealLeMetric T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) * X := by
    intro s hs
    obtain ⟨hcs, hSumEqFinsumNonneg, hci, hLcmPos⟩ := mulLePoly hη hr0 finsuppSingle_54 hDivNeZeroDistinct_2 hs (T := T) (by linarith)
    have hscImpl : ∀ τ' u, polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s τ' u =
        if τ = τ' then polyInProof η (expInProof_43 φ ε T Δ τ r) s u else 0 := by
      intro τ' u
      unfold polyInProof_14
      by_cases h : τ = τ'
      · subst h
        rw [if_pos rfl, if_pos rfl, hRangeFilterMembership s hs]
        rfl
      · rw [if_neg h, if_neg h]
    have coreInProof_94 : rexpInProof T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u * Real.exp (-u) := by
      unfold rexpInProof
      simp_rw [hscImpl]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    have submoduleFrame_2 : eNNRealLeMetric T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) =
        ∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u := by
      unfold eNNRealLeMetric
      simp_rw [hscImpl]
      rw [Finset.sum_eq_single τ]
      · simp
      · intro τ' _ h
        simp [Ne.symm h]
      · intro h
        exact absurd (Finset.mem_univ τ) h
    rw [coreInProof_94, submoduleFrame_2]
    have hValuationDistinct_17 : 0 ≤ ∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u :=
      intervalIntegral.integral_nonneg hT0Impl.le (fun u _ => hSumEqFinsumNonneg u)
    have hPolyIdentity_2 : 0 ≤ ∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u * Real.exp (-u) :=
      intervalIntegral.integral_nonneg hT0Impl.le (fun u _ => mul_nonneg (hSumEqFinsumNonneg u) (Real.exp_pos _).le)
    have hAlgebraMapNeZero : 0 ≤ η * subMembership := by positivity
    have uniformPoints : 0 < Real.exp (-((s : ℝ) * η)) := Real.exp_pos _
    have hdiag : (∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u) ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) := by
      calc _ ≤ (Real.exp (-((s : ℝ) * η)) * (η * subMembership)) * (η * subMembership) :=
            mul_le_mul hLcmPos hci hValuationDistinct_17 (by positivity)
        _ = Real.exp (-((s : ℝ) * η)) * (η * subMembership) ^ 2 := by ring
        _ ≤ Real.exp (-((s : ℝ) * η)) * n ^ 2 := by
            gcongr
        _ = _ := by ring
    have hcard1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have hHdiagIdentity : (∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u * Real.exp (-u)) *
        (∫ u in (0 : ℝ)..T, polyInProof η (expInProof_43 φ ε T Δ τ r) s u) / Fintype.card G ≤
        n ^ 2 * Real.exp (-((s : ℝ) * η)) :=
      (div_le_self (mul_nonneg hPolyIdentity_2 hValuationDistinct_17) hcard1).trans hdiag
    have hErrBound : C1 * Real.log n ≤ |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C1) hLogEqLogNonneg_41).trans
        (mul_le_mul_of_nonneg_left differentiableOnEqExp (abs_nonneg _))
    have hne2 : 0 ≤ n ^ 2 * Real.exp (-((s : ℝ) * η)) := by positivity
    have := mul_le_mul_of_nonneg_left (show C1 * Real.log n + δ * T ≤
      |C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T by linarith) hne2
    have hexpImpl : n ^ 2 * Real.exp (-((s : ℝ) * η)) * X = n ^ 2 * Real.exp (-((s : ℝ) * η)) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T) +
          n ^ 2 * Real.exp (-((s : ℝ) * η)) := by rw [hAlgebraMapEqEval]; ring
    linarith [this, hHdiagIdentity, hexpImpl]
  have hcSImpl : ((rangeFilter_9 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
      ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, Real.exp ((s : ℝ) * η / 2) := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun s hs =>
      Real.exp_le_exp.2 (by linarith [hsS s hs])
  have hcard : ((rangeFilter_9 η β ((r : ℝ) * Δ) Δ).card : ℝ) ≤ Δ / η * Real.exp (Δ / 2) := by
    have h1 := hcSImpl.trans logInProof_171
    rw [show ((r : ℝ) * Δ + Δ) / 2 = (r : ℝ) * Δ / 2 + Δ / 2 by ring, Real.exp_add] at h1
    have h2 : 0 < Real.exp ((r : ℝ) * Δ / 2) := Real.exp_pos _
    have h3 : ((rangeFilter_9 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp ((r : ℝ) * Δ / 2) ≤
        (Δ / η * Real.exp (Δ / 2)) * Real.exp ((r : ℝ) * Δ / 2) := by linarith
    exact le_of_mul_le_mul_right h3 h2
  have hExpBound_23 : ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) ≤
      Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    calc _ ≤ (rangeFilter_9 η β ((r : ℝ) * Δ) Δ).card • Real.exp (-((r : ℝ) * Δ / 2)) :=
          Finset.sum_le_card_nsmul _ _ _ fun s hs => Real.exp_le_exp.2 (by linarith [hsS s hs])
      _ = ((rangeFilter_9 η β ((r : ℝ) * Δ) Δ).card : ℝ) * Real.exp (-((r : ℝ) * Δ / 2)) :=
          nsmul_eq_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
  have hE2Impl : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
      Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)) := by
    have h1 : b * n * Real.exp (-((r : ℝ) * Δ / 2)) ≤
        b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
          Real.exp (-((r : ℝ) * Δ / 2)) := by gcongr
    have h2 : Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have h3 : b * (Real.exp (ε * T) * b * Real.exp ((r : ℝ) * Δ / 2) / ε + 1) *
        Real.exp (-((r : ℝ) * Δ / 2)) = Real.exp (ε * T) * b ^ 2 / ε *
          (Real.exp ((r : ℝ) * Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) +
            b * Real.exp (-((r : ℝ) * Δ / 2)) := by ring
    rw [h3, h2, mul_one] at h1
    have h4 : b * Real.exp (-((r : ℝ) * Δ / 2)) ≤ Real.exp (-((r : ℝ) * Δ / 2)) := by
      have := Real.exp_pos (-((r : ℝ) * Δ / 2))
      nlinarith
    linarith
  have hExpIdentity_112 : N * Δ / c1 * (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) =
      N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) := by
    rw [Real.exp_neg (ε * T), hXIdentity_2]
    unfold expInProof_60
    field_simp
  have hMulEqLeDivIff_3 : cc * n ≤ 16 * b * η / c1 := by rw [le_div_iff₀ hc1]; linarith [hMulEqBy_267]
  have hAevalGtElim : 0 ≤ N * n * X * (Δ / η) * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)) := by
    positivity
  have hAlgebraMapIdentity_27 : cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) ≤
      N ^ 2 * (730 * Δ ^ 2 / c1 ^ 2 *
        (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
    calc cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2)))
        = (cc * n) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := by ring
      _ ≤ (16 * b * η / c1) * (N * n * X * (Δ / η) * Real.exp (Δ / 2) *
            Real.exp (-((r : ℝ) * Δ / 2))) := mul_le_mul_of_nonneg_right hMulEqLeDivIff_3 hAevalGtElim
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) * (b * n * Real.exp (-((r : ℝ) * Δ / 2))) := by
          field_simp
      _ ≤ 16 * Real.exp (Δ / 2) * X * (N * Δ / c1) *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2))) := by
          gcongr
      _ = 16 * Real.exp (Δ / 2) * X * (N * Δ / c1 *
            (Real.exp (ε * T) * b ^ 2 / ε + Real.exp (-((r : ℝ) * Δ / 2)))) := by ring
      _ = 16 * Real.exp (Δ / 2) * X * (N ^ 2 * (40 * Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2)))) := by rw [hExpIdentity_112]
      _ = (640 * Real.exp (Δ / 2)) * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by ring
      _ ≤ 730 * (N ^ 2 * (Δ ^ 2 / c1 ^ 2) *
            (b ^ 2 + ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) * X) := by
          gcongr
          linarith
      _ = _ := by ring
  calc ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
        (n ^ 2 * Real.exp (-((s : ℝ) * η)) * (C1 * Real.log n + δ * T) +
          rexpInProof T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) *
            eNNRealLeMetric T (polyInProof_14 η φ τ (expInProof_42 ε T Δ r) s) / Fintype.card G)
      ≤ ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, cc * N * Real.exp ((s : ℝ) * η / 2) *
          (n ^ 2 * Real.exp (-((s : ℝ) * η)) * X) :=
        Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (htermImpl s hs) (hw0 s)
    _ = cc * N * (n ^ 2 * X) * ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, Real.exp (-((s : ℝ) * η / 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        have h : Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η)) =
            Real.exp (-((s : ℝ) * η / 2)) := by rw [← Real.exp_add]; ring_nf
        calc _ = cc * N * (n ^ 2 * X) * (Real.exp ((s : ℝ) * η / 2) * Real.exp (-((s : ℝ) * η))) := by
              ring
          _ = _ := by rw [h]
    _ ≤ cc * N * (n ^ 2 * X) * (Δ / η * Real.exp (Δ / 2) * Real.exp (-((r : ℝ) * Δ / 2))) :=
        mul_le_mul_of_nonneg_left hExpBound_23 (by positivity)
    _ ≤ _ := hAlgebraMapIdentity_27

end ArtinLSeries.IntervalIntegralEVariationOnTheory
