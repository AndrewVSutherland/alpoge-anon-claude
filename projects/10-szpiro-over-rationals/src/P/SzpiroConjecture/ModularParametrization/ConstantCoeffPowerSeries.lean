module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

public section

namespace Corollaries

open PowerSeries

section Map

variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)

private lemma constantCoeffIdentity_5 (φ : A⟦X⟧) :
    constantCoeff (map f φ) = f (constantCoeff φ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma derivativeIdentity_52 (φ : A⟦X⟧) :
    derivative (map f φ) = map f (derivative φ) := by
  ext n
  simp [coeff_derivative, coeff_map]

private lemma coeffZeroEqConstantCoeffApplyCoeff (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧}
    (h : ConstantCoeffCondition W P) : ConstantCoeffCondition (W.map f) (map f P.1, map f P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constantCoeffIdentity_5, h1], by simp [constantCoeffIdentity_5, h2], ?_⟩
  have := congrArg (map f) h3
  simpa [map_C] using this

private lemma mapSubMapMulEq (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) :
    map f (corollariesInProof_45 W P) = corollariesInProof_45 (W.map f) (map f P.1, map f P.2) := by
  have h2 : map f (2 : A⟦X⟧) = 2 := map_ofNat _ 2
  have h3 : map f (3 : A⟦X⟧) = 3 := map_ofNat _ 3
  simp [corollariesInProof_45, map_C, h2, h3]

private lemma mapZeroMapMul (W : WeierstrassCurve A) {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧}
    (h : ConstantCoeffPowerSeriesCondition W P φ) : ConstantCoeffPowerSeriesCondition (W.map f) (map f P.1, map f P.2) (map f φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [constantCoeffIdentity_5, h1, map_zero], ?_⟩
  have := congrArg (map f) h2
  rw [map_mul, ← derivativeIdentity_52, ← derivativeIdentity_52, mapSubMapMulEq] at this
  exact this

end Map

private lemma castHomEqCastRingHom (ψ : ℤ⟦X⟧) :
    map (Rat.castHom ℂ) (map (Int.castRingHom ℚ) ψ) = map (Int.castRingHom ℂ) ψ := by
  ext n
  simp [coeff_map]

private lemma normLeN_2 {a : ℕ → ℤ} (ha : DivisorsCardCondition a) (n : ℕ) :
    ‖(a n : ℂ) / n‖ ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn']
  have hcard : (n.divisors.card : ℝ) ≤ n := by exact_mod_cast Nat.card_divisors_le_self n
  have hNNRealEqBy : √(n : ℝ) ≤ n := (Real.sqrt_le_left hn'.le).2 (by nlinarith)
  calc ‖(a n : ℂ)‖ = |(a n : ℝ)| := Complex.norm_intCast (a n)
    _ ≤ n.divisors.card * √(n : ℝ) := ha n
    _ ≤ n * n := mul_le_mul hcard hNNRealEqBy (Real.sqrt_nonneg _) hn'.le

private lemma nhdsHasSum {a : ℕ → ℤ} (ha : DivisorsCardCondition a) :
    ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) (corollariesInProof_64 a q) := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
  have hq' : ‖(‖q‖ : ℝ)‖ < 1 := by simpa using hq
  have hs : Summable (fun n : ℕ ↦ (a n : ℂ) / n * q ^ n) :=
    Summable.of_norm_bounded (g := fun n : ℕ ↦ (n : ℝ) ^ 1 * ‖q‖ ^ n)
      (summable_pow_mul_geometric_of_norm_lt_one 1 hq') fun n ↦ by
        rw [norm_mul, norm_pow, pow_one]
        exact mul_le_mul_of_nonneg_right (normLeN_2 ha n) (by positivity)
  have hc : (fun n : ℕ ↦ coeff n (map (Rat.castHom ℂ)
      (PowerSeries.mk fun n ↦ (a n : ℚ) / n)) * q ^ n) = fun n ↦ (a n : ℂ) / n * q ^ n := by
    ext n
    simp [coeff_map]
  rw [hc, corollariesInProof_64]
  exact hs.hasSum

theorem constantCoeffPowerSeries : CorollariesCondition_268 := by
  intro mapInProof_3 hCoeffInProof_10 argumentInProof_64 hTypeInProof_8 hTypeInProof_12 frameInProof_98 W L a mapInProof_4 hL ha
  have hConstantCoeffEqZero : constantCoeff (PowerSeries.mk fun n ↦ (a n : ℚ) / n) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  obtain ⟨P, hP, hLogBound_60⟩ := mapInProof_3 W _ hConstantCoeffEqZero (hCoeffInProof_10 W a ha)
  have hPc := coeffZeroEqConstantCoeffApplyCoeff (Int.castRingHom ℂ) W hP
  have hCastHomIdentity := mapZeroMapMul (Rat.castHom ℂ) _ hLogBound_60
  rw [WeierstrassCurve.map_map, castHomEqCastRingHom, castHomEqCastRingHom,
    show (Rat.castHom ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from
      RingHom.ext_int _ _] at hCastHomIdentity
  obtain ⟨Q, hQ, hLogEqMulLeMulOfNonnegLeft, hSpanIdentity_3⟩ :=
    argumentInProof_64 _ L hL _ (corollariesInProof_64 a) hCastHomIdentity.1 (nhdsHasSum (frameInProof_98 W a ha))
  have htriImpl := ((hTypeInProof_8 ℂ _).2 Q _ _ _ hQ hPc hLogEqMulLeMulOfNonnegLeft hCastHomIdentity)
  have hQ1Impl : Q.1 = map (Int.castRingHom ℂ) P.1 := by
    ext n
    exact ((htriImpl (n + 1)).1.mpr fun _ _ ↦ rfl) n (Nat.lt_succ_self n)
  have hQ' : ConstantCoeffCondition (W.map (Int.castRingHom ℂ)) (map (Int.castRingHom ℂ) P.1, Q.2) := by
    rw [← hQ1Impl]
    exact hQ
  have hQ2Impl : Q.2 = map (Int.castRingHom ℂ) P.2 :=
    (hTypeInProof_12 ℂ _ _ hPc.1).unique hQ' hPc
  refine ⟨fun n ↦ coeff n P.2, ?_⟩
  filter_upwards [hSpanIdentity_3] with q hq
  rw [hQ2Impl] at hq
  simpa [coeff_map] using hq

end Corollaries
