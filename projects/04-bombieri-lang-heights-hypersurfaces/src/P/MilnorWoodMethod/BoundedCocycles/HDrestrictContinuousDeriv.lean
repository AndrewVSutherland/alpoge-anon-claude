import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Real

namespace Arithmetic.MilnorWood.Order

private lemma circleMapIdentity_2 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (α : ℝ) :
    circleMap 0 (r ^ (e : ℝ)⁻¹) α ^ e = circleMap 0 r (e * α) := by
  rw [circleMap_zero_pow, Real.rpow_inv_natCast_pow hr.le he.ne']

private lemma circleMapEqMul_3 (b : Option ℂ) {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    elimInProof_11 b e (circleMap 0 (r ^ (e : ℝ)⁻¹) θ) = oInclusion b r (e * θ) := by
  have hc := circleMapIdentity_2 he hr θ
  cases b with
  | none => simp only [elimInProof_11, oInclusion, Option.elim, hc]
  | some c =>
    simp only [elimInProof_11, oInclusion, Option.elim]
    rw [hc]
    simp [circleMap]

private lemma circleMapIdentity_3 (e : ℕ) (ρ θ : ℝ) (j : ℕ) :
    circleMap 0 ρ ((θ + 2 * π * j) / e) = circleMap 0 ρ (θ / e) * Complex.exp (2 * π * Complex.I / e) ^ j := by
  simp only [circleMap_zero]
  rw [← Complex.exp_nat_mul, mul_assoc (ρ : ℂ), ← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma tEqCircleMap {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) (θ : ℝ) {t : ℂ}
    (ht : t ^ e = circleMap 0 r θ) : ∃ j < e, t = circleMap 0 (r ^ (e : ℝ)⁻¹) ((θ + 2 * π * j) / e) := by
  have hρ : r ^ (e : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hw : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ≠ 0 := circleMap_ne_center hρ
  have hwe : circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e) ^ e = circleMap 0 r θ := by
    rw [circleMapIdentity_2 he hr, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')]
  have h1 : (t / circleMap 0 (r ^ (e : ℝ)⁻¹) (θ / e)) ^ e = 1 := by
    rw [div_pow, ht, hwe, div_self (circleMap_ne_center hr.ne')]
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨j, hj, hζ⟩ := (Complex.isPrimitiveRoot_exp e he.ne').eq_pow_of_pow_eq_one h1
  exact ⟨j, hj, by rw [circleMapIdentity_3, hζ, mul_div_cancel₀ _ hw]⟩

private lemma circleMapIdentity_5 {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.MvPolynomialEvalCondition_7 β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ aevalIdentity_13 C) (θ : ℝ) (i : Fin k) (t : ℂ)
    (ht : t ∈ arithmeticInProof_5 (e i) r₀) (h : elimInProof_11 (β i) (e i) t = oInclusion b r θ) :
    β i = b ∧ t ^ e i = circleMap 0 r θ := by
  obtain ⟨hLtMaxOfLtRightIdentity, hroots, shrinkInProof, -⟩ := hE
  obtain ⟨ht0Impl, htrImpl⟩ := ht
  have hte : ‖t ^ e i‖ < r₀ := by rwa [norm_pow]
  have hNormEqNormPosIff_5 : 0 < ‖t ^ e i‖ := norm_pos_iff.mpr (pow_ne_zero _ ht0Impl)
  have hinv : r₀⁻¹ < ‖(t ^ e i)⁻¹‖ := by
    rw [norm_inv]; exact inv_strictAnti₀ hNormEqNormPosIff_5 hte
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  rcases hTrueIdentity : β i with _ | c' <;> rcases b with _ | c <;>
    simp only [elimInProof_11, oInclusion, hTrueIdentity, Option.elim] at h ⊢
  · exact ⟨trivial, inv_injective h⟩
  · exfalso
    have hc := (hroots c (hb c rfl)).1
    have hcmImpl : circleMap c r θ = c + circleMap 0 r θ := by rw [← circleMap_sub_center c r θ]; ring
    have : ‖circleMap c r θ‖ ≤ ‖c‖ + r := by
      rw [hcmImpl]; exact (norm_add_le _ _).trans_eq (by rw [hnc])
    rw [← h] at this
    linarith
  · exfalso
    have hc := (hroots c' ((shrinkInProof i).2.1 c' hTrueIdentity)).1
    have h2 : ‖(circleMap 0 r θ)⁻¹‖ = r⁻¹ := by rw [norm_inv, hnc]
    have h3 : ‖c' + t ^ e i‖ ≤ ‖c'‖ + ‖t ^ e i‖ := norm_add_le _ _
    rw [h, h2] at h3
    have : r₀⁻¹ < r⁻¹ := inv_strictAnti₀ hr hr₀
    linarith
  · have hCircleMap_4 := (shrinkInProof i).2.1 c' hTrueIdentity
    by_cases hcc : c' = c
    · subst hcc
      refine ⟨rfl, ?_⟩
      rw [← circleMap_sub_center c' r θ, ← h]
      ring
    · exfalso
      have h2 := (hroots c (hb c rfl)).2 c' hCircleMap_4 hcc
      have h3 : c' - c = circleMap 0 r θ - t ^ e i := by
        rw [← circleMap_sub_center c r θ, ← h]; ring
      have h4 : ‖circleMap 0 r θ - t ^ e i‖ ≤ r + ‖t ^ e i‖ := (norm_sub_le _ _).trans_eq (by rw [hnc])
      rw [← h3] at h4
      linarith

private lemma sumEqRange_10 {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r₀ r : ℝ} {b : Option ℂ} (hE : C.MvPolynomialEvalCondition_7 β e σ r₀) (hr : 0 < r)
    (hr₀ : r < r₀) (hb : ∀ c, b = some c → c ∈ aevalIdentity_13 C) (θ : ℝ) (f : X → ℝ) :
    ∑ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval (oInclusion b r θ)), f x = ∑ i with β i = b, ∑ j ∈ Finset.range (e i),
      f (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) := by
  have hEImpl := hE
  obtain ⟨hLtMaxOfLtRightIdentity, hroots, shrinkInProof, huniq⟩ := hEImpl
  set S : Finset (Σ _ : Fin k, ℕ) :=
    (Finset.univ.filter fun i => β i = b).sigma fun i => Finset.range (e i) with hS
  set s : Fin k → ℕ → ℂ := fun i j => circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i) with hs
  set G : (Σ _ : Fin k, ℕ) → X := fun z => σ z.1 (s z.1 z.2) with hGdef
  have hnc : ‖circleMap 0 r θ‖ = r := by rw [norm_circleMap_zero, abs_of_pos hr]
  have hPowEqCircleMap : ∀ i j, s i j ^ e i = circleMap 0 r θ := by
    intro i j
    have he : (e i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (shrinkInProof i).1.ne'
    simp only [hs]
    rw [circleMapIdentity_2 (shrinkInProof i).1 hr, mul_div_cancel₀ _ he, mul_comm (2 * π), ← add_comm,
      ← add_comm θ, (periodic_circleMap 0 r).nat_mul j θ]
  have hByIdentity_615 : ∀ i j, s i j ∈ arithmeticInProof_5 (e i) r₀ := by
    intro i j
    refine ⟨fun h0 => circleMap_ne_center (c := 0) (θ := θ) hr.ne' ?_, ?_⟩
    · rw [← hPowEqCircleMap i j, h0, zero_pow (shrinkInProof i).1.ne']
    · rw [← norm_pow, hPowEqCircleMap, hnc]; exact hr₀
  have hend : ∀ i, β i = b → ∀ t : ℂ, t ^ e i = circleMap 0 r θ → elimInProof_11 (β i) (e i) t = oInclusion b r θ := by
    intro i hi t ht
    rw [hi]
    rcases b with _ | c
    · simp [elimInProof_11, oInclusion, ht]
    · simp only [elimInProof_11, oInclusion, Option.elim, ht]
      rw [← circleMap_sub_center c r θ]; ring
  have valuationAlgebraMap_5 : r₀⁻¹ < ‖oInclusion b r θ‖ ∨ ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖oInclusion b r θ - c‖ < r₀ := by
    rcases b with _ | c
    · left
      simp only [oInclusion, Option.elim, norm_inv, hnc]
      exact inv_strictAnti₀ hr hr₀
    · right
      refine ⟨c, hb c rfl, ?_⟩
      simp only [oInclusion, Option.elim, circleMap_sub_center, hnc]
      exact hr₀
  have hmemS : ∀ z, z ∈ S ↔ β z.1 = b ∧ z.2 < e z.1 := by
    intro z; simp [hS]
  have hG : ∀ z ∈ S, G z ∈ C.Ω ∧ C.p (G z) 0 = oInclusion b r θ := by
    intro z hz
    obtain ⟨hzb, -⟩ := (hmemS z).1 hz
    obtain ⟨h1, h2⟩ := (shrinkInProof z.1).2.2.2 _ (hByIdentity_615 z.1 z.2)
    exact ⟨h1, h2.trans (hend z.1 hzb _ (hPowEqCircleMap _ _))⟩
  have hζ : ∀ i j, s i j = circleMap 0 (r ^ (e i : ℝ)⁻¹) (θ / e i) * Complex.exp (2 * π * Complex.I / e i) ^ j :=
    fun i j => circleMapIdentity_3 _ _ _ _
  have hinj : Set.InjOn G S := by
    rintro ⟨i, j⟩ hz ⟨i', j'⟩ hz' liftInProof_38
    have hx := hG _ hz
    have hn : r₀⁻¹ < ‖C.p (G ⟨i, j⟩) 0‖ ∨
        ∃ c, MvPolynomial.eval (fun _ => c) C.Δ = 0 ∧ ‖C.p (G ⟨i, j⟩) 0 - c‖ < r₀ := by
      rw [hx.2]; exact valuationAlgebraMap_5
    have huqImpl := (huniq _ hx.1 hn).unique (y₁ := (i, s i j)) (y₂ := (i', s i' j'))
      ⟨hByIdentity_615 i j, rfl⟩ ⟨hByIdentity_615 i' j', liftInProof_38.symm⟩
    simp only [Prod.mk.injEq] at huqImpl
    obtain ⟨rfl, hss⟩ := huqImpl
    have hjj : j = j' := by
      have hρ : r ^ (e i : ℝ)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
      rw [hζ, hζ] at hss
      exact (Complex.isPrimitiveRoot_exp (e i) (shrinkInProof i).1.ne').pow_inj ((hmemS _).1 hz).2 ((hmemS _).1 hz').2
        (mul_left_cancel₀ (circleMap_ne_center hρ) hss)
    rw [hjj]
  have hSLeUniv : C.detLogIff (mvPolynomialEqAeval (oInclusion b r θ)) = G '' S := by
    ext x
    constructor
    · rintro ⟨icc_27, hxp⟩
      have hx0 : C.p x 0 = oInclusion b r θ := congrFun hxp 0
      obtain ⟨⟨i, t⟩, ⟨htd, hσ⟩, -⟩ := huniq x icc_27 (by rw [hx0]; exact valuationAlgebraMap_5)
      have hep : elimInProof_11 (β i) (e i) t = oInclusion b r θ := by
        rw [← hx0, ← hσ]; exact ((shrinkInProof i).2.2.2 t htd).2.symm
      obtain ⟨hβ, hte⟩ := circleMapIdentity_5 hE hr hr₀ hb θ i t htd hep
      obtain ⟨j, hj, rfl⟩ := tEqCircleMap (shrinkInProof i).1 hr θ hte
      exact ⟨⟨i, j⟩, (hmemS _).2 ⟨hβ, hj⟩, hσ⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(hG z hz).1, ?_⟩
      show C.p (G z) = mvPolynomialEqAeval (oInclusion b r θ)
      funext y
      rw [Subsingleton.elim y 0]
      exact (hG z hz).2
  rw [hSLeUniv, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.sum_sigma]

private lemma integralEqRange_3 {e : ℕ} (he : 0 < e) (F : ℝ → ℂ → ℝ) (D : ℝ → ℂ)
    (hF : Continuous (Function.uncurry F)) (hhom : ∀ θ v (l : ℝ), 0 ≤ l → F θ (l • v) = l * F θ v)
    (hD : Continuous D) (hper : Function.Periodic D (2 * π)) :
    ∫ θ in (0 : ℝ)..2 * π, F θ ((e : ℝ) • D (e * θ)) =
      ∑ j ∈ Finset.range e, ∫ θ in (0 : ℝ)..2 * π, F ((θ + 2 * π * j) / e) (D θ) := by
  have heImpl : (e : ℝ) ≠ 0 := by positivity
  set G : ℝ → ℝ := fun φ => F (φ / e) (D φ) with hG
  have hCoeffMemSubring : Continuous G := hF.comp ((continuous_id.div_const _).prodMk hD)
  have h1 : ∀ θ, F θ ((e : ℝ) • D (e * θ)) = e * G (e * θ) := by
    intro θ
    rw [hhom _ _ _ (Nat.cast_nonneg e), hG]
    simp only
    congr 2
    field_simp
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun φ => G φ) heImpl,
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ heImpl, one_mul, mul_zero]
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := MeasureTheory.volume)
    (a := fun j : ℕ => 2 * π * j) (n := e) (fun j _ => hCoeffMemSubring.intervalIntegrable _ _)
  simp only [Nat.cast_zero, mul_zero] at h2
  rw [show (e : ℝ) * (2 * π) = 2 * π * e by ring, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 : ∀ θ, F ((θ + 2 * π * j) / e) (D θ) = G (θ + 2 * π * j) := by
    intro θ
    rw [hG]
    simp only
    rw [show θ + 2 * π * j = θ + j * (2 * π) by ring, (hper.nat_mul j) θ]
  simp_rw [h3]
  rw [intervalIntegral.integral_comp_add_right G (2 * π * j)]
  congr 1 <;> push_cast <;> ring

private lemma continuousDeriv (b : Option ℂ) {r : ℝ} (hr : 0 < r) :
    Continuous (deriv (oInclusion b r)) ∧ Function.Periodic (deriv (oInclusion b r)) (2 * π) := by
  have hsmooth : ContDiff ℝ 1 (oInclusion b r) := by
    cases b with
    | none =>
      exact (contDiff_circleMap 0 r).inv fun θ => by simp [circleMap, hr.ne', Complex.exp_ne_zero]
    | some c => exact contDiff_circleMap c r
  have hper : Function.Periodic (oInclusion b r) (2 * π) := by
    intro θ
    cases b <;> simp [oInclusion, periodic_circleMap _ r θ]
  refine ⟨hsmooth.continuous_deriv le_rfl, fun θ => ?_⟩
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · θ) (funext hper)

theorem hDrestrictContinuousDeriv : TopologicalSpaceAevalIdentity := by
  intro X _ C k β e σ r₀ r Φ b hE hr hr₀ hb hΦ hhom
  obtain ⟨hDrestrict, hAdjoinMembership⟩ := continuousDeriv b hr
  have hend : ∀ i, Continuous (Function.uncurry fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) := by
    intro i
    obtain ⟨heiImpl, -, cardInProof_127, hσ⟩ := hE.2.2.1 i
    have hmem : ∀ θ, circleMap 0 (r ^ (e i : ℝ)⁻¹) θ ∈ arithmeticInProof_5 (e i) r₀ := by
      intro θ
      have hρ : 0 < r ^ (e i : ℝ)⁻¹ := Real.rpow_pos_of_pos hr _
      refine ⟨?_, ?_⟩
      · simp [circleMap, hρ.ne', Complex.exp_ne_zero]
      · rw [norm_circleMap_zero, abs_of_pos hρ, Real.rpow_inv_natCast_pow hr.le heiImpl.ne']
        exact hr₀
    have hcont : Continuous fun z : ℝ × ℂ => (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) z.1), z.2) :=
      ((cardInProof_127.comp_continuous (continuous_circleMap _ _) hmem).comp continuous_fst).prodMk continuous_snd
    exact hΦ.comp_continuous hcont fun z => ⟨(hσ _ (hmem z.1)).1, mem_univ _⟩
  have htermImpl : ∀ i (j : ℕ), Continuous fun θ =>
      Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) ((θ + 2 * π * j) / e i))) (deriv (oInclusion b r) θ) := fun i j =>
    (hend i).comp (((continuous_id.add continuous_const).div_const _).prodMk hDrestrict)
  unfold jumpInProof_2
  simp only [sumEqRange_10 hE hr hr₀ hb]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => htermImpl i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heiImpl := (hE.2.2.1 i).1
  rw [intervalIntegral.integral_finsetSum fun j _ => (htermImpl i j).intervalIntegrable _ _]
  have hfunImpl : (fun θ => elimInProof_11 b (e i) (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) = fun θ => oInclusion b r (e i * θ) :=
    funext (circleMapEqMul_3 b heiImpl hr)
  simp only [hfunImpl, deriv_comp_mul_left]
  rw [integralEqRange_3 heiImpl (fun θ v => Φ (σ i (circleMap 0 (r ^ (e i : ℝ)⁻¹) θ)) v) _ (hend i)
    (fun θ v l hl => hhom _ v l hl) hDrestrict hAdjoinMembership]

end Arithmetic.MilnorWood.Order
