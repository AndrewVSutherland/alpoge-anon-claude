import P.ArithmeticMiyaokaYau.PlaceIntegrality.DegreeBoundCondition
import P.ArithmeticMiyaokaYau.PlaceIntegrality.NumberFieldSmoothCurveCondition

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree IsDedekindDomain
open scoped Classical

theorem finLeFinrank (pl : NumberFieldPlaceCondition) {E E' : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] [Field E'] [NumberField E']
    [Algebra E' AlgebraicClosureCarrier] {T : Ext E'} (D : BelowInProof E T) (R : FinitePlace E →₀ ℝ) {M : ℕ} (hM : M ≠ 0) :
    ∃ S : Finset (FinitePlace E'), (∀ v ∈ S, R (D.fin v) ≠ 0) ∧
      finrank ℚ E' * (R.sum (fun l k => k * dNotMemAdjoin l) - finrank ℚ E * Real.log M) ≤
        finrank ℚ E * ∑ v ∈ S, (D.t v * (R (D.fin v) * dNotMemAdjoin (D.fin v)) + Real.log (v M)) := by
  have hfin : (D.fin ⁻¹' (R.support : Set _)).Finite := R.support.finite_toSet.preimage' fun l _ => D.fibre l
  have hmem : ∀ v, v ∈ hfin.toFinset ↔ R (D.fin v) ≠ 0 := fun v => by simp
  refine ⟨hfin.toFinset, fun v hvImpl => (hmem v).1 hvImpl, ?_⟩
  have hs : Function.support (fun l => R l * dNotMemAdjoin l) ⊆ R.support := fun l hl => by
    simpa using left_ne_zero_of_mul hl
  have h1 := D.sumEqFinrank _ (R.support.finite_toSet.subset hs)
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun v hvImpl =>
    (hmem v).2 (left_ne_zero_of_mul (right_ne_zero_of_mul hvImpl))] at h1
  obtain ⟨h2, h3⟩ := (pl.plain E').2.2.2.2 M hM
  have h4 : -(finrank ℚ E' * Real.log M) ≤ ∑ v ∈ hfin.toFinset, Real.log (v M) := by
    rw [← h3, finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ h2.toFinset) _ fun v hvImpl => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]; exact .inr hvImpl]
    refine Finset.sum_le_sum_of_subset_of_nonpos' Finset.subset_union_left fun v _ _ => ?_
    refine Real.log_nonpos (apply_nonneg _ _) ?_
    exact IsNonarchimedean.apply_natCast_le_one (f := v.1) (by simp) (map_one _) (FinitePlace.add_le v)
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
  rw [Finset.sum_add_distrib, Finsupp.sum]
  linarith

theorem evalEqZero (pl : NumberFieldPlaceCondition) (baseInProof_25 : ConeFintypeDecEqLabelData.Base) (sumElimInProof_5 : ConeFintypeDecEqLabelData.EtaleCoordinatesCoordConstPrimesData) (hF : NumberFieldSmoothCurveCondition_4)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) (hM : NumberFieldGenusCondition_3) (hS : FrameAbsoluteValueCondition) (hL : FrameFinitePlaceCondition_2) (hD : DegreeBoundCondition) :
    NumberFieldSmoothCurveCondition_22 fun g _ _ _ C _ e => NumberFieldSmoothCurveCondition_21 C ((2 * g + 1) / (g - 1) * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e) ∧
      4 * (g - 1) * transcendentalEqFinrank C 1 ≤ g * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + e := by
  intro g d ε hg hε
  obtain ⟨n, hSingleIdentity_18, hspImpl⟩ := hSP g hg d
  obtain ⟨N₀, A₀, hm⟩ := hM g n hg
  obtain ⟨M, hM0Impl, hs⟩ := hS g N₀
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (|A₀| + 1) * (|hSingleIdentity_18| + 1) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨η, hη, hPowerSeriesIdentity_3⟩ : ∃ η : ℝ, 0 < η ∧ (2 * g + 2) * (η * c) = ε :=
    ⟨ε / ((2 * g + 2) * c), by positivity, by field_simp⟩
  obtain ⟨A, hm⟩ := hm η hη
  have hN := Nat.le_self_pow two_ne_zero N₀
  obtain ⟨A₁, h₁⟩ := hD N₀ (33 * N₀ ^ 2) 1 g η hη (by omega) one_pos hg
  obtain ⟨A₂, h₂⟩ := hD N₀ (33 * N₀ ^ 2) 2 g η hη (by omega) two_pos hg
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have valueEqZero_22 := Real.log_natCast_nonneg M
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = d * (|A| + |A₁| + |A₂| + Real.log M) := ⟨_, rfl⟩
  refine ⟨ε * (1 + d) + (8 * g + 2) * B, fun F _ _ C S N hd hgen hgood hNe => ?_⟩
  obtain ⟨z, G, hplImpl, hFinrankIdentity⟩ := hspImpl F C S hd hgen hgood
  obtain ⟨K, _, _, _, _, j, P, zetaInProof_5, hsmoothInProof, hH, hH0, logHeightLeNum⟩ := baseInProof_25 F C n z G hplImpl
  have hg' : genusImpl AlgebraicClosureCarrier K = g := hsmoothInProof.trans hgen
  obtain ⟨X, s, b, V₁, V₂, Z, rankOneInProof, hb, v1, v2, hslImpl, hlo⟩ := hm F K P hg'
  obtain ⟨a1, -⟩ := h₁ F K C j zetaInProof_5 n P X s b V₁ hg' logHeightLeNum rankOneInProof v1
  obtain ⟨-, a2⟩ := h₂ F K C j zetaInProof_5 n P X s b V₂ hg' logHeightLeNum rankOneInProof v2
  have e1 : transcendentalEqFinrank C 1 ≤ _ := csInf_le (hF F C 1 (hgen ▸ hg) one_pos).2 a1
  have e2 : _ ≤ transcendentalEqFinrank C 2 := le_csInf (hF F C 2 (hgen ▸ hg) two_pos).1 fun h hh => sub_le_iff_le_add.2 (a2 h hh)
  have hHcoordEachIdentity : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDBound_4 : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hL0Impl : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _
  have hD0 := ConeFintypeDecEqLabelData.logNonneg_17 F
  have inlInr_2 : 0 ≤ N := by linarith
  have hQ : finrank ℚ F * P.H ≤ |hSingleIdentity_18| * (N + 1) := by
    unfold SmoothCurve.bound at hFinrankIdentity
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self hSingleIdentity_18) hL0Impl
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self hSingleIdentity_18) hD0
    have h3 := le_abs_self hSingleIdentity_18
    rw [hNe]
    linarith
  have p0 := abs_nonneg A₀
  have p1 := abs_nonneg hSingleIdentity_18
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have q1Impl : finrank ℚ F * P.H ≤ c * (N + 1 + d) :=
    hQ.trans (mul_le_mul (by rw [hc]; nlinarith [mul_nonneg p0 p1]) (by linarith) (by linarith) c0.le)
  have q2Impl : finrank ℚ F * ht b ≤ c * (N + 1 + d) := by
    have h1 := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hHcoordEachIdentity.le
    have h2 := mul_le_mul_of_nonneg_left hQ p0
    have h3 := mul_le_mul_of_nonneg_left hDBound_4 p0
    have h4 := mul_nonneg p0 inlInr_2
    have h5 := mul_nonneg p1 inlInr_2
    have h6Impl := mul_nonneg p1 d0
    have h7 := mul_nonneg p0 h6Impl
    rw [hc]
    linarith
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = η * (c * (N + 1 + d)) := ⟨_, rfl⟩
  have submoduleInProof_24 : 0 ≤ W := by rw [hW]; positivity
  have hAddIdentity_127 : (2 * g + 2) * W = ε * N + ε * (1 + d) := by rw [hW, ← hPowerSeriesIdentity_3]; ring
  have q3Impl := hW ▸ mul_le_mul_of_nonneg_left q1Impl hη.le
  have q4Impl := hW ▸ mul_le_mul_of_nonneg_left q2Impl hη.le
  have coeffEqSupport : ∀ x y : ℝ, x ≤ y → 0 ≤ y → y ≤ |A| + |A₁| + |A₂| + Real.log M → finrank ℚ F * x ≤ B := fun x y h h' h'' =>
    hB ▸ (mul_le_mul_of_nonneg_left h hHcoordEachIdentity.le).trans (mul_le_mul hDBound_4 h'' h' d0)
  have tendstoGtAtTop := abs_nonneg A
  have r1 := abs_nonneg A₁
  have r2 := abs_nonneg A₂
  have mvPolynomialInProof := coeffEqSupport _ _ (le_abs_self A) tendstoGtAtTop (by linarith)
  have k1Impl := coeffEqSupport _ _ (le_abs_self A₁) r1 (by linarith)
  have k2Impl := coeffEqSupport _ _ (le_abs_self A₂) r2 (by linarith)
  have k3 := coeffEqSupport _ _ le_rfl valueEqZero_22 (by linarith)
  have constantZeroImpl : 0 ≤ B := (mul_nonneg hHcoordEachIdentity.le valueEqZero_22).trans k3
  have differentiableOnGtEval : finrank ℚ F * (V₂ - V₁) ≤ transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1 + (W + 2 * B) := by linarith
  have subalgebraEqTop := mul_nonneg (show (0 : ℝ) ≤ g by linarith) submoduleInProof_24
  have gBImpl := mul_nonneg (show (0 : ℝ) ≤ g by linarith) constantZeroImpl
  refine ⟨fun E _ _ _ C' p S' m hp hS' => ?_, ?_⟩
  swap
  · have h1 := mul_le_mul_of_nonneg_left hslImpl hHcoordEachIdentity.le
    have h2 := mul_le_mul_of_nonneg_left differentiableOnGtEval (show (0 : ℝ) ≤ g by linarith)
    have h3 := mul_le_mul_of_nonneg_left (show transcendentalEqFinrank C 1 ≤ finrank ℚ F * V₁ + B by linarith)
      (show (0 : ℝ) ≤ 4 * (g - 1) by linarith)
    linarith
  have : Algebra.IsAlgebraic ℚ E := NumberField.isAlgebraic E
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : E →ₐ[F] AlgebraicClosureCarrier := IsAlgClosed.lift
  let _ : Algebra E AlgebraicClosureCarrier := φ.toRingHom.toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := fun a => φ.commutes a
  obtain ⟨j', hHcomp, hRationalPointUnivCard⟩ := sumElimInProof_5 F K C j zetaInProof_5 n P logHeightLeNum E C' p hcomp hp
  have hx : X.x ∈ Set.range j' := (hRationalPointUnivCard _).1 fun γ _ => rankOneInProof.rat γ fun a => γ.commutes a
  obtain ⟨E', _, _, _, hE, hZImpl⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below E E' T hE
  obtain ⟨PrImpl⟩ := pl.idealNeZero E
  obtain ⟨R, hR, hRs⟩ := ConeFintypeDecEqLabelData.maximalIdealEqLog S' fun l => m l
  obtain ⟨S'', hS1, hS2⟩ := finLeFinrank pl D R hM0Impl
  have h1 := hlo E' T S'' _ hZImpl fun v hvImpl => by
    have hl : (D.fin v).maximalIdeal ∈ S' := by_contra fun h => hS1 v hvImpl (by rw [hR, if_neg h])
    have hq := PrImpl.size (D.fin v)
    have hnm : 0 < dNotMemAdjoin (D.fin v) := (Real.log_pos (by exact_mod_cast (PrImpl.prime _).one_lt)).trans_le (PrImpl.le _)
    have h := hs F K n P X s b (T.fin v) _ rankOneInProof (hT.fin v) (hg' ▸ hL E K C' j' hHcomp X (D.fin v) _ (PrImpl.π (D.fin v))
      (T.fin v) (hg' ▸ hg) hx ⟨hT.fin v, D.t v, one_pos.trans_le (D.pos v), D.evalEqZero_10 v⟩
      (fun h => by rw [h, map_zero] at hq; exact (Real.exp_pos _).ne hq)
      (by rw [hq]; exact Real.exp_lt_one_iff.2 (by linarith)) (PrImpl.top _) (hS' _ hl))
    have e : T.fin v M = v M := by rw [← T.evalEqZero_10 v, up, map_natCast (algebraMap E' AlgebraicClosureCarrier)]
    rw [D.evalEqZero_10, hq, ← Real.exp_mul, Real.log_exp, e] at h
    show ValFrameCondition g (T.fin v) X b _ (D.t v * (R (D.fin v) * dNotMemAdjoin (D.fin v)) + Real.log (v M))
    convert h using 2
    rw [hR, if_pos hl]
    ring
  have hEImpl : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast Module.finrank_pos
  have hEF : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F E).symm.trans (mul_comm _ _)
  have g1 : (0 : ℝ) < g - 1 := by linarith
  have h2 : (g - 1) * (∑ l ∈ S', m l * Real.log (Ideal.absNorm l.asIdeal) - finrank ℚ E * Real.log M) ≤
      finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) := by
    refine le_of_mul_le_mul_left ?_ hEImpl
    have h3 := mul_le_mul_of_nonneg_left hS2 g1.le
    have h4 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (finrank ℚ E))
    rw [hRs] at h3
    linarith
  refine le_of_mul_le_mul_left ?_ g1
  have h3 := mul_le_mul_of_nonneg_left differentiableOnGtEval (show (0 : ℝ) ≤ 2 * g + 1 by linarith)
  have h4 := mul_le_mul_of_nonneg_left k3 g1.le
  have h5 : 0 ≤ (g - 2) * (ε * N + (ε * (1 + d) + (8 * g + 2) * B)) := mul_nonneg (by linarith) (by positivity)
  have h6Impl : finrank ℚ F * ((2 * g + 1) * (V₂ - V₁) + η * P.H + A) + (g - 1) * (finrank ℚ F * Real.log M) ≤ (g - 1) *
      ((2 * g + 1) / (g - 1) * (transcendentalEqFinrank C 2 - transcendentalEqFinrank C 1) + (ε * N + (ε * (1 + d) + (8 * g + 2) * B))) := by
    rw [mul_add (g - 1 : ℝ) (_ * _), ← mul_assoc _ (_ / _), mul_div_cancel₀ _ g1.ne']
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6Impl (Nat.cast_nonneg (α := ℝ) (finrank F E))
  rw [hEF] at h2
  linarith

theorem placeSchemeScheme (pl : NumberFieldPlaceCondition) (baseInProof_25 : ConeFintypeDecEqLabelData.Base) (sumElimInProof_5 : ConeFintypeDecEqLabelData.EtaleCoordinatesCoordConstPrimesData) (hF : NumberFieldSmoothCurveCondition_4)
    (hSP : ∀ g, 2 ≤ g → SmoothCurve.NumberFieldSmoothCurveCondition g) (hM : NumberFieldGenusCondition_3) (hS : FrameAbsoluteValueCondition) (hL : FrameFinitePlaceCondition_2) (hD : DegreeBoundCondition) :
    NumberFieldAddSubmonoidCondition ∧ MatrixLinearIndependentCondition_2 :=
  have h := SlopeInequality.evalEqZero pl baseInProof_25 sumElimInProof_5 hF hSP hM hS hL hD
  ⟨fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => (h F C S N c d e f).1,
    fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => (h F C S N c d e f).2⟩

end Arithmetic.Parshin.SlopeInequality
