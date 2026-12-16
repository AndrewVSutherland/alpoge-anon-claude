import P.PointedCurveHeights.FamilyHeightBounds.AbsNormSubNormLeUpper
import P.PointedCurveHeights.DiscFormComparison.LaurentSeriesIdentity

namespace Arithmetic.SmoothCurve.lamInProof
open MilnorWood Metric IntermediateField
open LaurentSeries (derivative)
open scoped LaurentSeries

private lemma hahnSeriesEqZero_3 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma hahnSeriesEqPowerSeries_2 (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma hahnSeriesEqX_2 (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma hahnSeriesEqCoeff (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma algebraMapEqC_2 (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma hasSumPowerSeries (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma evalDistinct_4 {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : IsIntegralMetricCondition B ev) {k : ℕ} (hk : 0 < k)
    {η : ℂ⸨X⸩} (hη : CoeffAlgebraMapCondition_2 B k η) : ∃ (Q H : B) (h : ℂ → ℂ), H.1 = Q.1 * η ∧
      DifferentiableOn ℂ h (Metric.ball 0 (1 / 50)) ∧ h 0 = η.coeff 0 ∧
      ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s Q ≠ 0 ∧ h s = ev s H / ev s Q := by
  obtain ⟨hneg, y, n, N, c, hy, hc, hclear⟩ := hη
  set elimInProof_4 : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : elimInProof_4 ∈ B := hB.1 _ fun k => by
    show ‖elimInProof_4.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  let Xb : B := ⟨elimInProof_4, hX⟩
  let Yb : B := ⟨y, hB.1 y hy.2⟩
  set K := k * n * N with hK
  let AlgebraicNumbersImpl : B := Xb ^ K * (∏ i, (Yb - algebraMap ℂ B (c i))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => elimInProof_4 ^ k * (y - algebraMap ℂ ℂ⸨X⸩ (c i))
  have hImageEqBy_3 : ∀ i, ∀ l < 0, (S i).coeff l = 0 := by
    intro i l hl
    simp only [S]
    rw [hahnSeriesEqCoeff, HahnSeries.coeff_sub, algebraMapEqC_2, ite_eq_right (by omega), hy.1.2 _ (by omega),
      sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [hahnSeriesEqCoeff, HahnSeries.coeff_sub, algebraMapEqC_2, ite_eq_right (by omega), zero_sub, hy.1.1, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => hahnSeriesEqX_2 _ (hImageEqBy_3 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← hahnSeriesEqPowerSeries_2, hp, hS0]
  let powerSeriesCoeff_14 : PowerSeries ℂ := PowerSeries.mk fun k => η.coeff k
  have hPLeSqrt : HahnSeries.ofPowerSeries ℤ ℂ powerSeriesCoeff_14 = η := hahnSeriesEqX_2 _ hneg
  have hQ : (AlgebraicNumbersImpl : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, AlgebraicNumbersImpl, Xb, Yb]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc k n N]
  have hAevalGtElim : (AlgebraicNumbersImpl : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, hahnSeriesEqPowerSeries_2, map_pow, map_prod]
    simp [hp0]
  let complexInProof_32 : B := Xb ^ K * ⟨_, hclear⟩
  have diteEqLeftOfEqTrue : (complexInProof_32 : ℂ⸨X⸩) = (AlgebraicNumbersImpl : ℂ⸨X⸩) * η := by
    simp only [complexInProof_32, AlgebraicNumbersImpl, Xb, Yb]
    push_cast
    ring
  have hHahnSeriesIdentity_10 : (complexInProof_32 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * powerSeriesCoeff_14) := by
    rw [diteEqLeftOfEqTrue, hQ, map_mul, hPLeSqrt]
  have hCoeffEqAlgebraMap_4 : (complexInProof_32 : ℂ⸨X⸩).coeff 0 = η.coeff 0 := by
    rw [hHahnSeriesIdentity_10, hahnSeriesEqPowerSeries_2, map_mul, ← hahnSeriesEqPowerSeries_2, ← hahnSeriesEqPowerSeries_2, ← hQ,
      hAevalGtElim, hPLeSqrt, one_mul]
  have hAlgebraicNumbersDistinct : ∀ s, 0 < ‖s‖ → ‖s‖ < 1 / 50 → ev s AlgebraicNumbersImpl ≠ 0 := by
    intro s h0 hs
    have hPowerSeriesIdentity_6 : ev s Xb = s := ((hB.2.2 Xb).1 s (sMemMetric h0 hs)).unique (hasSumPowerSeries s)
    simp only [AlgebraicNumbersImpl, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, hPowerSeriesIdentity_6]
    refine mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp h0))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr fun h => ?_))
    have h1 := (CoeffConditionCondition_3.size hB (Y := Yb) hy h0 hs).1
    have hpowImpl : ‖s‖ ^ k ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    rw [h] at h1
    have := mul_le_mul_of_nonneg_left (hc i) (pow_nonneg (norm_nonneg s) k)
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB.2.2 complexInProof_32).2.2.2 (fun k hk => by rw [hHahnSeriesIdentity_10]; exact hahnSeriesEqZero_3 _ hk)
  have hf₂ := (hB.2.2 AlgebraicNumbersImpl).2.2.2 (fun k hk => by rw [hQ]; exact hahnSeriesEqZero_3 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · complexInProof_32) 0 ((complexInProof_32 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · AlgebraicNumbersImpl) 0 ((AlgebraicNumbersImpl : ℂ⸨X⸩).coeff 0)
  have hMetricBall : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, hAevalGtElim]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact hAlgebraicNumbersDistinct s (norm_pos_iff.mpr h0) (mem_ball_zero_iff.mp hs)
  have hsub : Metric.ball (0 : ℂ) (1 / 50) ⊆ Metric.ball 0 1 := ball_subset_ball (by norm_num)
  refine ⟨AlgebraicNumbersImpl, complexInProof_32, fun s => f₁ s / f₂ s, diteEqLeftOfEqTrue, (hf₁.mono hsub).div (hf₂.mono hsub) hMetricBall, ?_, fun s h0 hs =>
    ⟨hAlgebraicNumbersDistinct s h0 hs, ?_⟩⟩
  · simp only [f₁, f₂, Function.update_self, hAevalGtElim, hCoeffEqAlgebraMap_4, div_one]
  · simp only [f₁, f₂, Function.update_of_ne (norm_pos_iff.mp h0)]

private lemma integrableOnEqIoi_2 {B : Subalgebra ℂ ℂ⸨X⸩} {ev : ℂ → B →ₐ[ℂ] ℂ} (hB : IsIntegralMetricCondition B ev) {L : Type} [Field L]
    [Countable L] (Θ : L →+* ℂ⸨X⸩) (hΘ : ∀ f, ∃ a b : B, b ≠ 0 ∧ b.1 * Θ f = a.1) : ∃ S : Set ℂ, S.Countable ∧
      ∀ s ∈ Metric.ball (0 : ℂ) 1 \ {0}, s ∉ S → ∃ χ : L →+* ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
  choose a b hb hab using hΘ
  refine ⟨_, Set.countable_iUnion fun f => (hB.2.2 (b f)).2.2.1 (hb f), fun s hs hS => ?_⟩
  have ne : ∀ f, ev s (b f) ≠ 0 := fun f h => hS (Set.mem_iUnion.mpr ⟨f, hs, h⟩)
  obtain ⟨χ, key⟩ : ∃ χ : L → ℂ, ∀ f (a b : B), b.1 * Θ f = a.1 → ev s b * χ f = ev s a := by
    refine ⟨fun f => ev s (a f) / ev s (b f), fun f a' b' h => ?_⟩
    have e : b' * a f = a' * b f := Subtype.ext (by
      push_cast
      rw [← h, ← hab]
      ring)
    rw [← mul_div_assoc, ← map_mul, e, map_mul, mul_div_cancel_right₀ _ (ne f)]
  refine ⟨⟨⟨⟨χ, by simpa using key 1 1 1 (by simp)⟩, fun f g => ?_⟩, by simpa using key 0 0 1 (by simp), fun f g => ?_⟩,
    key⟩
  · have h := key (f * g) (a f * a g) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_mul]
      ring)
    rw [map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))
  · have h := key (f + g) (a f * b g + a g * b f) (b f * b g) (by
      push_cast
      rw [← hab, ← hab, map_add]
      ring)
    rw [map_add, map_mul, map_mul, map_mul, ← key f _ _ (hab f), ← key g _ _ (hab g)] at h
    exact mul_left_cancel₀ (mul_ne_zero (ne f) (ne g)) (h.trans (by ring))

theorem slopeMax : ProConditionAvoidsCentersCondition := by
  classical
  intro slope k D M m N hk
  obtain ⟨c, slope⟩ := slope k D (M + M) hk
  refine ⟨max 1 (N * (c + c) ^ m), le_max_left _ _, ?_⟩
  intro B ev y z η L _ _ Θ Z hB hy hz hΘ hη hZImpl hx hχ
  refine le_max_of_le_right ?_
  obtain ⟨Q, H, h, hH, hd, h0, hh⟩ := evalDistinct_4 hB hk hη
  choose! p q hpq using fun x (h : x ∈ Z) => (hx x h).2.1
  obtain ⟨r, ⟨tendstoGtAtTop, hr⟩, slope⟩ := slope B ev y z (Z.image p ∪ Z.image q) hB hy hz
    ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans hZImpl) (Finset.card_image_le.trans hZImpl)))
  lift y to B using hB.1 y hy.2
  lift z to B using hB.1 z hz.2
  obtain ⟨S, hS, pts⟩ := integrableOnEqIoi_2 hB Θ fun f => by
    have sub : Algebra.adjoin ℂ {y.1, z.1} ≤ B := Algebra.adjoin_le (Set.pair_subset y.2 z.2)
    obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_iff_div.mp (hΘ f)
    by_cases b0Impl : b = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, b0Impl]⟩
    · exact ⟨⟨a, sub ha⟩, ⟨b, sub hb⟩, fun h => b0Impl (congrArg Subtype.val h), by
        rw [e]
        exact mul_div_cancel₀ _ b0Impl⟩
  have good : ∀ s, ‖s‖ = r → s ∉ S → ‖h s‖ ≤ N * (c + c) ^ m := by
    intro s hs hsS
    obtain ⟨hQ, e⟩ := hh s (by linarith) (by linarith)
    obtain ⟨χ, key⟩ := pts s (sMemMetric (by linarith) (by linarith)) hsS
    obtain ⟨x, hxZImpl, hle⟩ := hχ χ fun f a hf => by
      simpa using key f (algebraMap ℂ B a) 1 (by rw [hf]; simp)
    obtain ⟨hu, -, existsCongr⟩ := hx x hxZImpl
    obtain ⟨hNeInProof, hMem_23⟩ := hpq x hxZImpl
    obtain ⟨P, hP⟩ : ∃ P : B, P.1 = sumEqRange y.1 z.1 (p x) := ⟨_, algebraMapIdentity_193 y z _⟩
    obtain ⟨A, hA⟩ : ∃ A : B, A.1 = sumEqRange y.1 z.1 (q x) := ⟨_, algebraMapIdentity_193 y z _⟩
    obtain ⟨P', hP', -⟩ := (hB.2.2 P).2.1
    obtain ⟨A', hA', -⟩ := (hB.2.2 A).2.1
    have placeValuationIdentity := fun h0 => slope (p x) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hxZImpl)) h0 P P' hP hP' s hs
    have sAImpl := fun h0 => slope (q x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxZImpl)) h0 A A' hA hA' s hs
    rw [← hP, ← hA] at hMem_23
    have A0Impl : A.1 ≠ 0 := fun h0 => by
      have e₁ : A = 0 := Subtype.ext h0
      have e₂ : P = 0 := Subtype.ext (by rw [← hMem_23, h0, mul_zero]; rfl)
      exact hNeInProof.elim (fun h => (placeValuationIdentity h).1 (by rw [e₂, map_zero])) fun h => (sAImpl h).1 (by rw [e₁, map_zero])
    have P0 : P.1 ≠ 0 := hMem_23 ▸ mul_ne_zero hu A0Impl
    obtain ⟨instProperSpaceMatrix, matrixInProof_86⟩ := placeValuationIdentity fun h => P0 (by simp [hP, h, sumEqRange])
    obtain ⟨hAuxBnd, bAImpl⟩ := sAImpl fun h => A0Impl (by simp [hA, h, sumEqRange])
    have log : derivative ℂ x.1 / x.1 * (P.1 * A.1) = P'.1 * A.1 - P.1 * A'.1 := by
      rw [hP', hA', ← hMem_23, DiscFormComparison.SubalgebraAbsoluteValueCondition.DerivationMvPolynomialCondition_2.laurentSeriesIdentity]
      field_simp
      ring
    have rel := key x.2 (H * (P * A) ^ m) (Q * (P' * A - P * A') ^ m) (by
      push_cast
      rw [← log, hH, existsCongr, mul_pow]
      ring)
    simp only [map_mul, map_pow, map_sub] at rel
    have val : h s = χ x.2 * (ev s P' / ev s P - ev s A' / ev s A) ^ m := by
      rw [e, div_sub_div _ _ instProperSpaceMatrix hAuxBnd, div_pow, ← mul_div_assoc,
        div_eq_div_iff hQ (pow_ne_zero _ (mul_ne_zero instProperSpaceMatrix hAuxBnd)), ← rel]
      ring
    rw [val, norm_mul, norm_pow]
    have valuationLePow : ‖ev s P' / ev s P - ev s A' / ev s A‖ ≤ c + c := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr instProperSpaceMatrix)]
      · rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hAuxBnd)]
    gcongr
  have nm : ∀ θ, ‖circleMap 0 r θ‖ = r := fun θ => by rw [norm_circleMap_zero, abs_of_pos tendstoGtAtTop]
  have cont : Continuous fun θ => ‖h (circleMap 0 r θ)‖ :=
    (hd.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => mem_ball_zero_iff.mpr (by rwa [nm])).norm
  have all : ∀ θ, ‖h (circleMap 0 r θ)‖ ≤ N * (c + c) ^ m := fun θ =>
    closure_minimal (fun θ hθ => good _ (nm θ) hθ) (isClosed_le cont continuous_const)
      ((hS.preimage_circleMap 0 tendstoGtAtTop.ne').dense_compl ℝ θ)
  rw [← h0]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hd.diffContOnCl_ball (closedBall_subset_ball hr)) (fun s hs => ?_) (subset_closure (mem_ball_self tendstoGtAtTop))
  rw [frontier_ball _ tendstoGtAtTop.ne', ← abs_of_pos tendstoGtAtTop, ← range_circleMap] at hs
  obtain ⟨θ, rfl⟩ := hs
  exact all θ

end Arithmetic.SmoothCurve.lamInProof
