module

public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataIndex

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IsGaloisSqrtTheory.SqrtDivOneLeSqrtTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrtBound_21 {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (realInProof_63 : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at realInProof_63
      simp at realInProof_63
      linarith
    · exact_mod_cast h
  have hCardBound_15 : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [realInProof_63]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have hkeyImpl : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left hCardBound_15 (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hMulEqLeTrans_23 : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) hCardBound_15
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hkeyImpl)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem addLeLog_16 (E : LocalResolutionData L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.expInProof_12 (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.hLe_11; positivity) E.g.hValuePos_2
  rw [le_div_iff₀ hN]
  unfold LocalResolutionData.expInProof_12 at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem logBound_14 {x e q₀ : ℝ} (hx : 1 ≤ x) (hq1Impl : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem powBoundInProof_344 {iN cN Sf Pm d J sF L₀ Λ F X s SubalgebraEndFilterRelData PosLinMonLinData bMembership IsNoetherianRingIsAlgebraicCondition B : ℝ} (hiN : 0 ≤ iN) (cardInProof_126 : 0 < cN)
    (hSfLeMul : Sf ≤ d * J * sF) (hJImpl : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ IsNoetherianRingIsAlgebraicCondition) (hd : 0 ≤ d) (hValueNonneg_87 : 0 ≤ L₀)
    (hnGe : L₀ ≤ Λ) (hsF0 : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (hSubringGtMvPolynomial : Pm = F * s * SubalgebraEndFilterRelData) (hs0 : 0 ≤ s)
    (hs : s ≤ bMembership) (hValueNonneg_169 : 0 ≤ SubalgebraEndFilterRelData) (hAdjoinMembership_3 : SubalgebraEndFilterRelData ≤ PosLinMonLinData) (hfin : X ^ 2 * PosLinMonLinData * d * Λ * IsNoetherianRingIsAlgebraicCondition ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ bMembership * B := by
  have hF0 : 0 ≤ F := hsF0.trans hsF
  have hClosedBallMembership : 0 ≤ X := hF0.trans hF
  have hbEq : 0 ≤ bMembership := hs0.trans hs
  have hOfReal_2 : 0 ≤ PosLinMonLinData := hValueNonneg_169.trans hAdjoinMembership_3
  have hAevalGtElim : 0 ≤ IsNoetherianRingIsAlgebraicCondition := le_trans (mul_nonneg hiN (inv_nonneg.2 cardInProof_126.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [hSubringGtMvPolynomial]; exact mul_nonneg (mul_nonneg hF0 hs0) hValueNonneg_169
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSfLeMul (mul_nonneg cardInProof_126.le hP0)) hiN
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [hJImpl]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * bMembership * PosLinMonLinData := by
    rw [hSubringGtMvPolynomial]
    have h4 : F * s * SubalgebraEndFilterRelData ≤ F * bMembership * PosLinMonLinData :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) hAdjoinMembership_3 hValueNonneg_169 (mul_nonneg hF0 hbEq)
    have h5 : sF * (F * s * SubalgebraEndFilterRelData) ≤ F * (F * bMembership * PosLinMonLinData) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) hValueNonneg_169) hF0
    have h6Impl : F * (F * bMembership * PosLinMonLinData) ≤ X * (X * bMembership * PosLinMonLinData) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF hbEq) hOfReal_2)
        (mul_nonneg (mul_nonneg hF0 hbEq) hOfReal_2) hClosedBallMembership
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ IsNoetherianRingIsAlgebraicCondition * (d * Λ * (X ^ 2 * bMembership * PosLinMonLinData)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left hnGe hd) h3 (mul_nonneg hsF0 hP0)
      (mul_nonneg hd (hValueNonneg_87.trans hnGe))) (mul_nonneg (mul_nonneg hd hValueNonneg_87) (mul_nonneg hsF0 hP0)) hAevalGtElim
  have h8Impl : IsNoetherianRingIsAlgebraicCondition * (d * Λ * (X ^ 2 * bMembership * PosLinMonLinData)) = bMembership * (X ^ 2 * PosLinMonLinData * d * Λ * IsNoetherianRingIsAlgebraicCondition) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ bMembership * (X ^ 2 * PosLinMonLinData * d * Λ * IsNoetherianRingIsAlgebraicCondition) := h7.trans h8Impl.le
    _ ≤ bMembership * B := mul_le_mul_of_nonneg_left hfin hbEq

theorem mulLeBMembership {iN spanBoundSubmodule d intermediateFieldAlgebraicClosure T Z y Pm F X s SubalgebraEndFilterRelData PosLinMonLinData bMembership B : ℝ} (hINNonneg : 0 ≤ iN) (hiN : iN ≤ 1) (hValueNonneg_102 : 0 ≤ spanBoundSubmodule)
    (hCIdentity_3 : spanBoundSubmodule ≤ Z) (hd : 0 ≤ d) (hValueNonneg_128 : 0 ≤ intermediateFieldAlgebraicClosure) (hKpImpl : intermediateFieldAlgebraicClosure ≤ Z) (hZ1 : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (hSubringGtMvPolynomial : Pm = F * s * SubalgebraEndFilterRelData) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ bMembership) (hValueNonneg_169 : 0 ≤ SubalgebraEndFilterRelData)
    (hAdjoinMembership_3 : SubalgebraEndFilterRelData ≤ PosLinMonLinData) (hfin : X * PosLinMonLinData * d * y ≤ B) :
    iN * (spanBoundSubmodule * (d * (intermediateFieldAlgebraicClosure * (T⁻¹ * Pm)))) ≤ bMembership * B := by
  have hZ0 : 0 < Z := by linarith
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hbEq : 0 ≤ bMembership := hs0.trans hs
  have hOfReal_2 : 0 ≤ PosLinMonLinData := hValueNonneg_169.trans hAdjoinMembership_3
  have hP0 : 0 ≤ Pm := by rw [hSubringGtMvPolynomial]; exact mul_nonneg (mul_nonneg hF0 hs0) hValueNonneg_169
  have hSubringGtMvPolynomial : Pm ≤ X * bMembership * PosLinMonLinData := by
    rw [hSubringGtMvPolynomial]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) hAdjoinMembership_3 hValueNonneg_169 (mul_nonneg (hF0.trans hF) hbEq)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hT0Impl, inv_mul_eq_div, le_div_iff₀ hZ0]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 hZ0.le) hy
  have hAlgebraMapNeMapNeZero_2 : 0 ≤ T⁻¹ := inv_nonneg.2 hT0Impl.le
  have h1 : iN * (spanBoundSubmodule * (d * (intermediateFieldAlgebraicClosure * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul hiN (mul_le_mul hCIdentity_3 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKpImpl
      (mul_nonneg hAlgebraMapNeMapNeZero_2 hP0)) hd) (mul_nonneg hd (mul_nonneg hValueNonneg_128 (mul_nonneg hAlgebraMapNeMapNeZero_2 hP0))) hZ0.le)
      (mul_nonneg hValueNonneg_102 (mul_nonneg hd (mul_nonneg hValueNonneg_128 (mul_nonneg hAlgebraMapNeMapNeZero_2 hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * bMembership * PosLinMonLinData)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left hSubringGtMvPolynomial hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * bMembership * PosLinMonLinData)) = bMembership * (X * PosLinMonLinData * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ bMembership * B := mul_le_mul_of_nonneg_left hfin hbEq

end ArtinLSeries.IsGaloisSqrtTheory.SqrtDivOneLeSqrtTheory

end
