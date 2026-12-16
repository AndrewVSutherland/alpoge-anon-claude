module

public import P.ArtinLFunctions.ExplicitFormula.Target

@[expose] public section

namespace ArtinLSeries

theorem subLeExp_3 {x r : ℝ} (hx : 0 ≤ x) (h : x * |r| ≤ 1) :
    r - 1 ≤ Real.exp (-x) * r := by
  rcases le_or_gt 0 r with hr | hr
  · have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    rw [abs_of_nonneg hr] at h
    have h2 := mul_le_mul_of_nonneg_right h1 hr
    linarith
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 := mul_le_mul_of_nonpos_right h1 hr.le
    linarith

theorem ackBoundPos {κ : ℝ} (hκ : 0 < κ) (A MvPolynomialTotalDegreeCondition : ℝ) (hA : 0 ≤ A) : ∃ ackBound_4 : ℝ, 0 < ackBound_4 ∧
    ∀ (B : ℝ) (Z Z' : ENNReal), Z ≤ ENNReal.ofReal (MvPolynomialTotalDegreeCondition * B ^ 2) →
      Z' ≤ 2 * ENNReal.ofReal (ackBound_4 / 4 * B ^ 2) + 2 * ENNReal.ofReal (ackBound_4 / 4 * B ^ 2) →
      A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤ κ / 4 * B ^ 2 := by
  set K := max MvPolynomialTotalDegreeCondition 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hsK : 0 ≤ √K := Real.sqrt_nonneg K
  set s := min 1 (κ / (4 * (A + 1) * (2 * √K + 1))) with hs
  have hSqrtPosIdentity : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2Impl : s * (4 * (A + 1) * (2 * √K + 1)) ≤ κ := by
    have := min_le_right 1 (κ / (4 * (A + 1) * (2 * √K + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨s ^ 2, by positivity, fun B Z Z' hZImpl hZ' => ?_⟩
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  have hInrEqElim : Z.toReal ≤ K * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact hZImpl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hB2))
  have hToRealEqBy_3 : Z'.toReal ≤ s ^ 2 * B ^ 2 := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    have e : (2 : ENNReal) * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) +
        2 * ENNReal.ofReal (s ^ 2 / 4 * B ^ 2) = ENNReal.ofReal (s ^ 2 * B ^ 2) := by
      have : s ^ 2 * B ^ 2 = 4 * (s ^ 2 / 4 * B ^ 2) := by ring
      rw [this, ENNReal.ofReal_mul (p := 4) (by norm_num), ENNReal.ofReal_ofNat]
      ring
    exact hZ'.trans e.le
  have hToRealEqENNReal_3 : 0 ≤ Z'.toReal := ENNReal.toReal_nonneg
  have hsq : √(Z.toReal * Z'.toReal) ≤ √K * s * B ^ 2 := by
    have h1 : Z.toReal * Z'.toReal ≤ (√K * s * B ^ 2) ^ 2 := by
      have : (√K * s * B ^ 2) ^ 2 = (K * B ^ 2) * (s ^ 2 * B ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hK0]
        ring
      rw [this]
      exact mul_le_mul hInrEqElim hToRealEqBy_3 hToRealEqENNReal_3 (by positivity)
    calc √(Z.toReal * Z'.toReal) ≤ √((√K * s * B ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
      _ = √K * s * B ^ 2 := Real.sqrt_sq (by positivity)
  have h3 : A * (2 * (√K * s) + s ^ 2) ≤ κ / 4 := by
    have h4 : 0 ≤ A * s * (1 - s) := mul_nonneg (mul_nonneg hA hSqrtPosIdentity.le) (by linarith)
    have h5 : 0 ≤ √K * s := mul_nonneg hsK hSqrtPosIdentity.le
    have h6Impl : A * (2 * (√K * s) + s ^ 2) ≤ (A + 1) * (s * (2 * √K + 1)) := by nlinarith
    linarith
  calc A * (2 * √(Z.toReal * Z'.toReal) + Z'.toReal) ≤
        A * (2 * (√K * s * B ^ 2) + s ^ 2 * B ^ 2) := by gcongr
    _ = A * (2 * (√K * s) + s ^ 2) * B ^ 2 := by ring
    _ ≤ κ / 4 * B ^ 2 := mul_le_mul_of_nonneg_right h3 hB2

theorem oneLeLog_29 {κ : ℝ} (hκ : 0 < κ) (MvPolynomialTotalDegreeCondition A C1 PosLinMonLinData : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ powerSeries : ℝ, 1 ≤ powerSeries ∧ ∀ T : ℝ, powerSeries ≤ T → 1 ≤ 2 * ε * T ∧
      1 + 1 / (2 * Real.pi) * MvPolynomialTotalDegreeCondition * (logInProof_27 (2 * ε * T) T + 2 * ε * T) +
          A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) + δ * (1 + 1 / (2 * ε))) +
            (1 + |C1|) * (2 * ε * T)) + PosLinMonLinData * (2 * ε * T) <
        1 / (2 * Real.pi) * (3 / 4 * κ) * logInProof_27 (2 * ε * T) T ^ 2 := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set k := c * (3 / 4 * κ) with hk
  have hk0Impl : 0 < k := by positivity
  set hLNonneg := (|A| * |C1| + 3) / k + 3 with hL0Impl
  have hByIdentity_677 : 3 ≤ hLNonneg := by
    have : 0 ≤ (|A| * |C1| + 3) / k := by positivity
    linarith
  have hKStrictBound : |A| * |C1| * hLNonneg + 3 ≤ k * hLNonneg ^ 2 := by
    have h1 : |A| * |C1| + 3 ≤ k * hLNonneg := by
      rw [hL0Impl, mul_add, mul_div_cancel₀ _ hk0Impl.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ hLNonneg)
    nlinarith
  have hExpEqAddOneLeExp_4 : 5 < Real.exp hLNonneg := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ hLNonneg by linarith)
    nlinarith
  have hNeInProof : Real.exp hLNonneg - 1 ≠ 0 := by linarith
  set ε := 1 / (2 * (Real.exp hLNonneg - 1)) with hε
  have hDivPosIdentity_2 : 0 < ε := by
    have : 0 < Real.exp hLNonneg - 1 := by linarith
    positivity
  have hLtInProof_15 : ε < 1 / 8 := by
    rw [hε, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have he1 : 1 + 1 / (2 * ε) = Real.exp hLNonneg := by
    rw [hε]
    field_simp
    ring
  have hL : Real.log (1 + 1 / (2 * ε)) = hLNonneg := by rw [he1, Real.log_exp]
  set δ := 1 / ((|A| + 1) * Real.exp hLNonneg) with hδ
  have hValuationEqZeroLtIff : 0 < δ := by positivity
  set M := |c * MvPolynomialTotalDegreeCondition| * (hLNonneg + 1) + |A| * (1 + |C1|) + |PosLinMonLinData| with hM
  have hM0Impl : 0 ≤ M := by positivity
  refine ⟨ε, hDivPosIdentity_2, hLtInProof_15, δ, hValuationEqZeroLtIff, max 1 ((M + 1) / (2 * ε)), le_max_left _ _, fun T hT => ?_⟩
  have hLtOfLtOfLeIdentity : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) hT)
  have hu0 : M + 1 ≤ 2 * ε * T := by
    have h := le_trans (le_max_right _ _) hT
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨by linarith, ?_⟩
  set u0 := 2 * ε * T with hSubfieldAlgebraMap
  have hTuImpl : T / u0 = 1 / (2 * ε) := by
    rw [hSubfieldAlgebraMap]
    field_simp
  have hB : logInProof_27 u0 T = u0 * hLNonneg := by
    unfold logInProof_27
    rw [hTuImpl, hL]
  rw [hB, hL, he1]
  have hUnitsGt : 1 ≤ u0 := by linarith
  have hde : δ * Real.exp hLNonneg = 1 / (|A| + 1) := by
    rw [hδ]
    field_simp
  have hEvalIdentity_3 : A * (u0 ^ 2 * (δ * Real.exp hLNonneg)) ≤ u0 ^ 2 := by
    rw [hde, show A * (u0 ^ 2 * (1 / (|A| + 1))) = u0 ^ 2 * (A / (|A| + 1)) by ring]
    apply mul_le_of_le_one_right (sq_nonneg _)
    rw [div_le_one (by positivity)]
    linarith [le_abs_self A]
  have hA1 : c * MvPolynomialTotalDegreeCondition * (u0 * hLNonneg + u0) ≤ |c * MvPolynomialTotalDegreeCondition| * ((hLNonneg + 1) * u0) := by
    rw [show c * MvPolynomialTotalDegreeCondition * (u0 * hLNonneg + u0) = c * MvPolynomialTotalDegreeCondition * ((hLNonneg + 1) * u0) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA2 : A * (u0 ^ 2 * (|C1| * hLNonneg)) ≤ |A| * (u0 ^ 2 * (|C1| * hLNonneg)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hA3 : A * ((1 + |C1|) * u0) ≤ |A| * ((1 + |C1|) * u0) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have frameInProof_4 : PosLinMonLinData * u0 ≤ |PosLinMonLinData| * u0 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hk2Impl : (|A| * |C1| * hLNonneg + 3) * u0 ^ 2 ≤ k * (u0 * hLNonneg) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hKStrictBound (sq_nonneg u0)
    nlinarith
  have hq : 1 + M * u0 < 2 * u0 ^ 2 := by
    have h5 : (M + 1) * u0 ≤ u0 * u0 := mul_le_mul_of_nonneg_right hu0 (by linarith)
    have h6Impl : 1 ≤ u0 * u0 := one_le_mul_of_one_le_of_one_le hUnitsGt hUnitsGt
    linarith
  linarith

end ArtinLSeries
