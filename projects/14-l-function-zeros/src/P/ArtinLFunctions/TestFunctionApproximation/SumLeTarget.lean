module

public import P.ArtinLFunctions.ExplicitFormula.Target
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight
public import P.ArtinLFunctions.TestFunctionApproximation.TargetMeasurable
public import P.ArtinLFunctions.TestFunctionApproximation.ResLeMatrix
public import P.ArtinLFunctions.TestFunctionApproximation.TargetIdentity
public import P.ArtinLFunctions.TestFunctionApproximation.MulLePoly
public import P.ArtinLFunctions.TestFunctionApproximation.ExpBound3
public import P.ArtinLFunctions.TestFunctionApproximation.CexpLeEVariationOn

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory IntervalIntegralEVariationOnTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem sumLeTarget (hq : PowerSeriesCondition sh) (hsh : ZeroFreeHalfPlane.PrimeCondition_3 sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ powerSeries : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ powerSeries, ∃ F colIdentityMemValuationSubring BinaryPolynomialImpl : G → ℝ → ℝ,
          ContDiffHasCompactSupportCondition T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + colIdentityMemValuationSubring τ u + BinaryPolynomialImpl τ u) ∧
          (∀ τ, IntervalIntegrable (colIdentityMemValuationSubring τ) volume 0 T ∧ IntervalIntegrable (BinaryPolynomialImpl τ) volume 0 T) ∧
          (∀ τ t, ‖cexpInProof_4 T (colIdentityMemValuationSubring τ) t‖ ≤ C0 * m * logInProof_27 (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖cexpInProof_4 T (colIdentityMemValuationSubring τ) t‖ ≤ C0 * m * logInProof_27 (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖cexpInProof_4 T (BinaryPolynomialImpl τ) t‖ ≤ C0 * (1 + |γ|) * logInProof_27 (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖cexpInProof_4 T (BinaryPolynomialImpl τ) t‖ ≤ C0 * (1 + |γ|) * logInProof_27 (2 * ε * T) T / |t|)) ∧
          iicRexp sh K0 T (expInProof_33 F) ≤
            rexpInProof T (expInProof_33 F) * eNNRealLeMetric T (expInProof_33 F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm filterInProof_54 hMulBound_34
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hltInProof_2 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hLe_128 : β ≤ 1 / 16 := by
    refine hMulBound_34.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, hQLeB⟩ := hq β filterInProof_54 (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ powerSeries hε hLtInProof_15 hδ
  obtain ⟨T, hTT, η, hη, hLe_63, φ, startInProof, expInProof_152, measurableInProof_43, hQ⟩ :=
    hQLeB ε hε (by linarith) δ hδ (max powerSeries (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have hPowerSeriesEqLeTrans : powerSeries ≤ T := le_trans (le_max_left _ _) hTT
  have hLogEqLeTrans_5 : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) hTT
  have hLogNonneg : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have hPowEqBy_77 : 0 < 1 / (2 * ε) := by positivity
  have hT2Impl : 2 ≤ T := by linarith
  have hT0Impl : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have logInProof_164 : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have hValueNonneg_26 : 0 < Δ := by rw [hΔ]; positivity
  have hLe_59 : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have hMulBound_41 : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := hMulBound_34
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have hOneDivOneDivIdentity : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have hfl1 : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ hValueNonneg_26]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub hfl1]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ hValueNonneg_26] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub hfl1]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ hValueNonneg_26] at h2
    nlinarith
  have hM1 : 1 ≤ logInProof_27 (2 * ε * T) T := by
    unfold logInProof_27
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have h6Impl : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact h6Impl.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have hshapeImpl := fun τ : G => IntervalIntegralEVariationOnTheory.targetMeasurable hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 hValueNonneg_26 hLe_59 filterInProof_54 hRT hTR hM1
    (IntervalIntegralEVariationOnTheory.expInProof_64 φ η β ε T Δ τ) (IntervalIntegralEVariationOnTheory.targetExp φ η β ε T Δ γ ψ τ)
    (fun r => IntervalIntegralEVariationOnTheory.rangeInProof_16 η β (IntervalIntegralEVariationOnTheory.expInProof_43 φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((IntervalIntegralEVariationOnTheory.targetIdentity hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) hT0Impl.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).2.1 u).1))
    (fun r => (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).1)
    (fun r => (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).2.1)
    (fun r => (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).2.2.1)
    (fun r => (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity)
          (fun k => (startInProof _ _ _ _).1) (fun k hk => expInProof_152 _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have realInProof_70 : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, hRangeEqBy_13, -, -⟩ := IntervalIntegralEVariationOnTheory.expBound_55 (φ := φ) (c1 := c1) hη hLe_63
        hLe_128 hε hLtInProof_15 hc1 hValueNonneg_26 hu0 logInProof_164 startInProof measurableInProof_43 realInProof_70 τ
      have hENNRealGt := (IntervalIntegralEVariationOnTheory.uLeEVariationOn hη hLe_63 hMulBound_41 (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (startInProof τ ⌊(r : ℝ) * Δ⌋₊ (IntervalIntegralEVariationOnTheory.expInProof_42 ε T Δ r) k).1)
          (fun k hk => expInProof_152 τ ⌊(r : ℝ) * Δ⌋₊ (IntervalIntegralEVariationOnTheory.expInProof_42 ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, IntervalIntegralEVariationOnTheory.expInProof_64 φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) hENNRealGt
      show (IntervalIntegralEVariationOnTheory.targetExp φ η β ε T Δ γ ψ τ r) * _ = _
      unfold IntervalIntegralEVariationOnTheory.targetExp
      exact div_mul_cancel₀ _ hI.ne')
  have hstepImpl := fun τ : G => IntervalIntegralEVariationOnTheory.measurableLeLog hψ (γ := γ) hu0 hValueNonneg_26 (by linarith) hRT hTR τ
  have htbImpl := fun τ : G => IntervalIntegralEVariationOnTheory.targetIdentity hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) hT0Impl.le τ
  refine ⟨T, hPowerSeriesEqLeTrans, rangeTargetExp φ η β ε T Δ γ ψ R,
    fun τ u => rangeTargetExp φ η β ε T Δ γ ψ R τ u - IntervalIntegralEVariationOnTheory.rangeTarget γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => IntervalIntegralEVariationOnTheory.rangeTarget γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := hshapeImpl τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((hshapeImpl τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, rangeTargetExp φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (hshapeImpl τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have hValueNonneg_121 : ∀ u, 0 ≤ rangeTargetExp φ η β ε T Δ γ ψ R τ u ∧ rangeTargetExp φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (hshapeImpl τ).2.2.2.1 u
    have monicInProof_34 := (hshapeImpl τ).1
    obtain ⟨hSubringGtMvPolynomial, hPb, -, -, -⟩ := hstepImpl τ
    have htm := (htbImpl τ).1
    have hMeasurableEqBy_6 : Measurable (fun u => rangeTargetExp φ η β ε T Δ γ ψ R τ u - IntervalIntegralEVariationOnTheory.rangeTarget γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => rangeTargetExp φ η β ε T Δ γ ψ R τ u - IntervalIntegralEVariationOnTheory.rangeTarget γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => rangeTargetExp φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (IntervalIntegralEVariationOnTheory.rangeTarget γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (monicInProof_34.sub htm).sub hSubringGtMvPolynomial
    constructor
    · refine IntervalIntegralEVariationOnTheory.intervalIntegrableVolume hMeasurableEqBy_6 (K := 22) (fun u => ?_) 0 T
      obtain ⟨h1a, h1b⟩ := hValueNonneg_121 u
      obtain ⟨h2aImpl, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, h3bImpl⟩ := (htbImpl τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact IntervalIntegralEVariationOnTheory.intervalIntegrableVolume hSubringGtMvPolynomial hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, hHshape, hRangeIdentity_25⟩ := hshapeImpl τ
    have hM0Impl : 0 ≤ logInProof_27 (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * logInProof_27 (2 * ε * T) T := by positivity
    constructor
    · refine (hHshape t).trans ?_
      rw [← hOneDivOneDivIdentity]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM filterInProof_54.le)
      nlinarith
    · intro ht
      refine (hRangeIdentity_25 t ht).trans ?_
      rw [← hOneDivOneDivIdentity]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨hSubringGtMvPolynomial, hPb, hPi, hHstep_4, hPv⟩ := hstepImpl τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (IntervalIntegralEVariationOnTheory.cexpLeIntegral hT0Impl.le
        (IntervalIntegralEVariationOnTheory.intervalIntegrableVolume hSubringGtMvPolynomial hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logInProof_27 (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logInProof_27 (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + logInProof_27 (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * logInProof_27 (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * logInProof_27 (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logInProof_27 (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * logInProof_27 (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (IntervalIntegralEVariationOnTheory.cexpLeEVariationOn hT0Impl.le hSubringGtMvPolynomial hHstep_4 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => IntervalIntegralEVariationOnTheory.rangeTarget γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * logInProof_27 (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * logInProof_27 (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logInProof_27 (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * logInProof_27 (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact IntervalIntegralEVariationOnTheory.resLeMatrix (m := m) hm hΔ hη hLe_63 hMulBound_34 hRT hψ hε hLtInProof_15 hc1 hδ hu0 logInProof_164 startInProof expInProof_152 measurableInProof_43 hQ
      (fun τ u => (hshapeImpl τ).2.2.2.1 u)

end ArtinLSeries
