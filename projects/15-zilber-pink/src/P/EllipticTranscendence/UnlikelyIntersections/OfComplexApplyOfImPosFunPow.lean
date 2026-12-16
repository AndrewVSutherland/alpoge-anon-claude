import Mathlib
import P.EllipticTranscendence.UnlikelyIntersections.Base
import P.EllipticTranscendence.PeriodLattices.ToFunConst
import P.EllipticTranscendence.UnlikelyIntersections.ContinuousLinearMap

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SubmoduleDimCondition.MulIdentityMvPolynomialCondition

open Filter Topology MvPolynomial JInvariantUnlikelyIntersections.P UnlikelyIntersections.Z.CoeImPosOneCoeTheory
open JInvariantUnlikelyIntersections (AlgebraicNumbersImpl)
open UnlikelyIntersections.Z (subringInProof_2 IooCarrier)
open UnlikelyIntersections.F (eeImpl)
open DimFinrankCondition_2 (aevalEqZero subgroupInProof_19)

noncomputable section

theorem aevalEqZero_7 {σ : Type} [Fintype σ] (P : σ → ℂ) (I : Finset σ) (hind : AlgebraicIndependent AlgebraicNumbersImpl fun i : I => P i)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin AlgebraicNumbersImpl (Set.range fun i : I => P i)) (P i))
    (Y : I → ℂ → ℂ) (hY : ∀ i, AnalyticAt ℂ (Y i) 0 ∧ Y i 0 = P i) :
    ∃ g : IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P) → ℂ → ℂ, (∀ f, AnalyticAt ℂ (g f) 0 ∧ g f 0 = f) ∧
      (∀ (i : I) (f : IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P)), (f : ℂ) = P i → g f =ᶠ[𝓝 0] Y i) ∧
      ∀ (κ : Type) (v : κ → IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P)) (F : MvPolynomial κ AlgebraicNumbersImpl),
        aeval (fun k => (v k : ℂ)) F = 0 → ∀ᶠ u in 𝓝 0, aeval (fun k => g (v k) u) F = 0 := by
  let e := (Fintype.equivFin I).symm
  obtain ⟨φ, h1, h2, h3⟩ := intermediateFieldEqAlgebraMap_2 AlgebraicNumbersImpl (fun j => P (e j)) Finset.univ
    (hind.comp (fun j : (Finset.univ : Finset (Fin (Fintype.card I))) => e j) (e.injective.comp Subtype.val_injective))
    (fun j => ExistsEventuallyEqPowSmulNonzeroTheory.analyticAtInProof_5 (Y (e j)) (hY _).1) fun j => (hY _).2
  have hs : (fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))) = Set.range fun i : I => P i := by
    rw [Finset.coe_univ, Set.image_univ]
    exact e.surjective.range_comp fun i : I => P i
  rw [← hs] at halg
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range P) fun z ⟨i, hi⟩ => hi ▸ (halg i).isIntegral
  obtain ⟨η, k1Impl, k2Impl⟩ := algebraMapIdentity_162 (IntermediateField.adjoin _ (Set.range P)) φ h1
  have hle : IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P) ≤ (IntermediateField.adjoin (IntermediateField.adjoin AlgebraicNumbersImpl
      ((fun j => P (e j)) '' (Finset.univ : Finset (Fin (Fintype.card I))))) (Set.range P)).restrictScalars AlgebraicNumbersImpl :=
    IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin _ _)
  let θ : IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P) →+* idealMvPowerSeries := η.comp (IntermediateField.inclusion hle).toRingHom
  choose g g1 g2 using fun f => (θ f).2
  refine ⟨g, fun f => ⟨g1 f, (congrArg Germ.value (g2 f)).trans (k1Impl _)⟩, fun i f hf => ?_, fun κ v F hF => ?_⟩
  · obtain ⟨j, rfl⟩ := e.surjective i
    have h4 : θ f = _ := ((congrArg η (Subtype.ext hf)).trans (k2Impl _)).trans (h2 ⟨j, Finset.mem_univ j⟩)
    exact Germ.coe_eq.1 ((g2 f).trans (congrArg Subtype.val h4))
  · have h4 : eval₂ (algebraMap AlgebraicNumbersImpl _) v F = 0 := Subtype.ext ((comp_aeval_apply v (IntermediateField.val _) F).trans hF)
    have h5 := eval₂_comp_left (idealMvPowerSeries.subtype.comp θ) (algebraMap AlgebraicNumbersImpl _) v F
    rw [h4, map_zero] at h5
    refine Germ.coe_eq.1 ((mvPolynomialAeval_24 _ F).trans (Eq.trans ?_ h5.symm))
    congr 1
    · exact RingHom.ext fun c => congrArg Subtype.val ((k2Impl _).trans (h3 c)).symm
    · exact funext fun k => g2 _

theorem differentialEqAevalAeval {κ : Type} [Fintype κ] (H : κ → ℂ → ℂ) (H' : κ → ℂ) (h : ∀ k, HasDerivAt (H k) (H' k) 0)
    (F : MvPolynomial κ AlgebraicNumbersImpl) :
    HasDerivAt (fun u => aeval (fun k => H k u) F) (∑ k, aeval (fun k => H k 0) (pderiv k F) * H' k) 0 := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) (algebraMap AlgebraicNumbersImpl ℂ c)
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [pderiv_X_of_ne hk.symm]) (by simp)]
      simp

theorem algebraicIndependentAlgebraic_6 {κ : Type} (v : Option κ → ℂ) (ht : Transcendental AlgebraicNumbersImpl (v none))
    (hc : ∀ F : MvPolynomial (Option κ) AlgebraicNumbersImpl, aeval v F = 0 → ∀ i, aeval v (pderiv (some i) F) = 0) :
    AlgebraicIndependent AlgebraicNumbersImpl v := by
  classical
  rw [algebraicIndependent_iff]
  intro F
  induction h : F.totalDegree using Nat.strong_induction_on generalizing F with
  | _ n ih =>
    intro hF
    have h1 : ∀ i, pderiv (some i) F = 0 := fun i => by
      by_contra h0
      refine h0 (ih _ ?_ _ rfl (hc F hF i))
      obtain ⟨m, hm, h2⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h0) fun s => s.sum fun _ e => e
      rw [mem_support_iff, coeff_pderiv] at hm
      have h3 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at h3
      rw [totalDegree, h2]
      omega
    obtain ⟨G, rfl⟩ := exists_rename_eq_of_vars_subset_range F (fun _ : Unit => none) (fun _ _ _ => rfl) (by
      rintro (_ | i) hi
      · exact ⟨(), rfl⟩
      obtain ⟨m, hm, h2⟩ := (mem_vars _).1 hi
      have h3 := coeff_pderiv (i := some i) F (m - Finsupp.single (some i) 1)
      rw [h1, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h2)))]
        at h3
      exact absurd h3.symm (mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)))
    rw [aeval_rename] at hF
    rw [algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2 ht) G hF, map_zero]

theorem existsLinearIndependentIntermediate {σ : Type} [Fintype σ] (P : σ → ℂ) (κ : Type) [Fintype κ] :
    ∃ μ : κ → ℂ, LinearIndependent (IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P)) μ := by
  have h1 : Countable AlgebraicNumbersImpl := ((Algebraic.countable ℚ ℂ).mono fun z hz => mem_algebraicClosure_iff.1 hz).to_subtype
  have h2 : Countable (IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P)) := Cardinal.mk_le_aleph0_iff.1
    ((IntermediateField.cardinalMk_adjoin_le _ _).trans (by simp))
  obtain ⟨t, ht⟩ := UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.faithfulSMulFaithfulSMulIffAlgebra ((IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P)).restrictScalars ℚ) h2
    (Fintype.card κ)
  exact ⟨_, (ht.comp _ (Fintype.equivFin κ).injective).linearIndependent⟩

theorem lift (φ H : ℂ → ℂ) (p : ℂ) (h1 : AnalyticAt ℂ φ p) (h2 : deriv φ p ≠ 0) (h3 : AnalyticAt ℂ H 0)
    (h4 : H 0 = φ p) : ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p ∧ ∀ᶠ u in 𝓝 0, φ (Z u) = H u :=
  ⟨_, (h1.analyticAt_localInverse h2).comp_of_eq h3 h4, by
    rw [Function.comp, h4]; exact HasStrictFDerivAt.localInverse_apply_image ..,
    (h4 ▸ h3.continuousAt.tendsto).eventually (h1.hasStrictDerivAt.eventually_right_inverse h2)⟩

theorem analyticAtInProof_33 {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ UnlikelyIntersections.upperHalfPlaneOfComplex z := by
  simpa [Function.comp_def] using (analyticAtGtAdd_3 hz).comp_of_eq (f := fun w => w - z) (x := z)
    (analyticAt_id.sub analyticAt_const) (by simp)

theorem isAlgebraicInProof_68 {z : ℂ} (hz : 0 < z.im) (h : deriv UnlikelyIntersections.upperHalfPlaneOfComplex z = 0) : IsAlgebraic ℚ (UnlikelyIntersections.upperHalfPlaneOfComplex z) := by
  obtain ⟨-, r2, addBound⟩ := UnlikelyIntersections.Z.derivativeInProof_6 ⟨z, hz⟩
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  rw [Derivative.normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ hπ] at r2 addBound
  have mulLePow := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₄ ⟨z, hz⟩)).hasDerivAt
  have valueEqZero_18 := (UpperHalfPlane.mdifferentiableAt_iff.1 (ModularFormClass.holo ModularForm.E₆ ⟨z, hz⟩)).hasDerivAt
  have hNeInProof := UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory.powNeZero_7 ⟨z, hz⟩
  have d := ((((mulLePow.fun_pow 3).const_mul 1728).fun_div ((mulLePow.fun_pow 3).fun_sub (valueEqZero_18.fun_pow 2)) (by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using hNeInProof)).congr_of_eventuallyEq (f₁ := UnlikelyIntersections.upperHalfPlaneOfComplex) (by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w (hw : 0 < w.im)
      simp [UnlikelyIntersections.upperHalfPlaneOfComplex, hw, UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory.powIdentity_160, UpperHalfPlane.ofComplex_apply_of_im_pos hw])).deriv
  rw [r2, addBound] at d
  replace d := (div_eq_zero_iff.1 (d.symm.trans h)).resolve_right (by simpa [UpperHalfPlane.ofComplex_apply_of_im_pos hz] using hNeInProof)
  simp only [Function.comp, UpperHalfPlane.ofComplex_apply_of_im_pos hz] at d
  rw [UnlikelyIntersections.upperHalfPlaneOfComplex, dif_pos hz, UnlikelyIntersections.Z.E2SlashActionHasDerivAtDenomZpowTheory.powIdentity_160]
  generalize ModularForm.E₄ ⟨z, hz⟩ = Q at d hNeInProof ⊢
  generalize ModularForm.E₆ ⟨z, hz⟩ = R at d hNeInProof ⊢
  have h1 : 2 * Real.pi * Complex.I * (Q ^ 3 - R ^ 2) * (Q ^ 2 * R) = 0 := by
    push_cast at d
    linear_combination (-1 / 1728) * d
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero hπ hNeInProof)) with h2 | h2
  · simpa [pow_eq_zero_iff two_ne_zero |>.1 h2] using isAlgebraic_zero
  · rw [h2, zero_pow two_ne_zero, sub_zero] at hNeInProof ⊢
    rw [mul_div_cancel_right₀ _ hNeInProof]
    exact isAlgebraic_nat 1728

theorem tailGtIffFrame {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ((δ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (mul_pos hδ ht.1).le]
  exact mul_lt_of_lt_one_right hδ ht.2

def constantCoeffEqAlgebraMap {δ : ℝ} (hδ : 0 < δ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 δ)) : subringInProof_2 :=
  ⟨fun t => f ((δ * t : ℝ) : ℂ), fun t => f ((δ * t : ℝ) : ℂ), fun t ht =>
    AnalyticAt.comp (g := f) (f := fun t : ℝ => ((δ * t : ℝ) : ℂ)) (hf _ (tailGtIffFrame hδ ht)).restrictScalars
      ((Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)), fun _ => rfl⟩

theorem mulIff_21 {δ : ℝ} (hδ : 0 < δ) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.ball 0 δ)) (c : ℂ) :
    (∀ t : IooCarrier, f ((δ * t : ℝ) : ℂ) = c) ↔ ∀ᶠ u in 𝓝 0, f u = c := by
  refine ⟨fun h => ((hf 0 (Metric.mem_ball_self hδ)).frequently_eq_iff_eventually_eq analyticAt_const).1 ?_,
    fun h t => hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hδ) h (tailGtIffFrame hδ t.2)⟩
  have h1 : Tendsto (fun t : ℝ => ((δ * t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 (mul_pos hδ ht).ne'⟩
  refine h1.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using h ⟨t, ht⟩

theorem sumIdentity_264 {ι : Type} [Fintype ι] (b : ι → ℤ) (w : ι → ℂ) : eeImpl (∑ j, b j * w j) = aevalEqZero b fun j => eeImpl (w j) := by
  simp only [eeImpl, aevalEqZero, Finset.mul_sum, Complex.exp_sum, ← Complex.exp_int_mul, mul_left_comm]

theorem toNatIdentity_2 {ι : Type} [Fintype ι] (b : ι → ℤ) (x : ι → ℂ) (hx : subgroupInProof_19 x) :
    aevalEqZero b x * ∏ j, x j ^ (-b j).toNat = ∏ j, x j ^ (b j).toNat := by
  rw [aevalEqZero, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx j)]
  congr 1
  omega

theorem elimAnalyticAt : SubmoduleDimCondition.BaseSubmoduleMatrixCondition_8 := by
  classical
  intro _ α ι _ _ ξ y I hy hind halg
  set P := Sum.elim ξ y with hP
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
  set φ : α ⊕ ι → ℂ → ℂ := Sum.elim (fun _ => UnlikelyIntersections.upperHalfPlaneOfComplex) fun _ => eeImpl with hφ
  have hp : ∀ k, ∃ p, φ k p = P k ∧ AnalyticAt ℂ (φ k) p ∧ (deriv (φ k) p = 0 → IsAlgebraic ℚ (P k)) ∧
      ∀ i, k = .inl i → 0 < p.im := by
    rintro (i | j)
    · obtain ⟨τ, hτ⟩ := JInvariantUnlikelyIntersections.J.symOfApply (ξ i)
      have h1 : UnlikelyIntersections.upperHalfPlaneOfComplex τ = ξ i := (dif_pos τ.im_pos).trans hτ
      exact ⟨τ, h1, analyticAtInProof_33 τ.im_pos, fun h => (congrArg _ h1).mp (isAlgebraicInProof_68 τ.im_pos h), fun _ _ => τ.im_pos⟩
    · refine ⟨Complex.log (y j) / (2 * Real.pi * Complex.I), ?_, (analyticAt_const.mul analyticAt_id).cexp',
        fun h => absurd (((hasDerivAt_id' _).const_mul _).cexp.deriv.symm.trans h) (by simp), by simp⟩
      exact (congrArg Complex.exp (mul_div_cancel₀ _ hπ)).trans (Complex.exp_log (hy j))
  choose p p1 p2 p3Impl primrecGtPair using hp
  obtain ⟨μ, hμ⟩ := existsLinearIndependentIntermediate P I
  have htrImpl : ∀ i : I, ¬ IsAlgebraic ℚ (P i) := fun i h => hind.transcendental i (h.tower_top AlgebraicNumbersImpl)
  have hlinImpl : ∀ (a b : ℂ), AnalyticAt ℂ (fun u => a + b * u) 0 := fun a b => by fun_prop
  obtain ⟨g, g1, g2, continuousLinearMapInProof⟩ := aevalEqZero_7 P I hind halg (fun i u => φ i (p i + μ i / deriv (φ i) (p i) * u)) fun i =>
    ⟨(p2 i).comp_of_eq (hlinImpl _ _) (by simp), by simp [p1]⟩
  set Q : α ⊕ ι → IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P) :=
    fun k => ⟨P k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ with hQ
  have hc : ∀ f, (∃ c, ∀ᶠ u in 𝓝 0, g f u = c) ↔ IsAlgebraic ℚ (f : ℂ) := fun f => by
    constructor
    · rintro ⟨c, hc⟩
      haveI : Algebra.IsAlgebraic ℚ AlgebraicNumbersImpl := algebraicClosure.isAlgebraic ℚ ℂ
      refine IsAlgebraic.restrictScalars ℚ (S := AlgebraicNumbersImpl) (by_contra fun ht => ?_)
      have h1 := algebraicIndependentAlgebraic_6 (fun o : Option I => ((o.elim f fun i => Q i : _) : ℂ)) ht fun F hF i => by
        have h2 := (differentialEqAevalAeval (fun o : Option I => g (o.elim f fun i => Q i)) (fun o => o.elim 0 μ) (by
          rintro (_ | i)
          · exact (hasDerivAt_const 0 c).congr_of_eventuallyEq hc
          · refine (((p2 i).differentiableAt.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).const_mul
              _).const_add _) (by simp)).congr_deriv ?_).congr_of_eventuallyEq (g2 i _ rfl)
            rw [mul_one, mul_div_cancel₀ _ (mt (p3Impl i) (htrImpl i))]
            rfl) F).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (continuousLinearMapInProof _ _ F hF))
        have h3 := fun G => comp_aeval_apply (fun o : Option I => (o.elim f fun i => Q i : _))
          (IntermediateField.val _) G
        simp only [(g1 _).2, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add] at h2
        exact (h3 _).symm.trans (congrArg Subtype.val (Fintype.linearIndependent_iff.1 hμ _
          ((Finset.sum_congr rfl fun k _ => congrArg (· * μ k) (h3 (pderiv (some k) F))).trans h2) i))
      refine (hind.option_iff_transcendental f).1 (by convert h1 using 2 with o; cases o <;> rfl)
        (IntermediateField.isAlgebraic_adjoin_iff.1 (mem_algebraicClosure_iff.1 ?_))
      exact (IntermediateField.adjoin_le_iff (T := (algebraicClosure _ ℂ).restrictScalars AlgebraicNumbersImpl)).2
        (Set.range_subset_iff.2 fun k => (IntermediateField.mem_restrictScalars AlgebraicNumbersImpl).2
          (mem_algebraicClosure_iff.2 (halg k))) f.2
    · intro h
      refine ⟨f, (continuousLinearMapInProof Unit (fun _ => f) (X () - C ⟨f, mem_algebraicClosure_iff.2 h⟩) (by simp)).mono fun u hu => ?_⟩
      simpa [sub_eq_zero] using hu
  have hZImpl : ∀ k, ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p k ∧ (∀ᶠ u in 𝓝 0, φ k (Z u) = g (Q k) u) ∧
      (k ∈ I → ∃ b, ∀ u, Z u = p k + b * u) ∧ (IsAlgebraic ℚ (P k) → ∀ u, Z u = p k) := fun k => by
    by_cases h1 : k ∈ I
    · exact ⟨_, hlinImpl _ _, by simp, (g2 ⟨k, h1⟩ _ rfl).symm, fun _ => ⟨_, fun _ => rfl⟩,
        fun h => absurd h (htrImpl ⟨k, h1⟩)⟩
    by_cases h2 : IsAlgebraic ℚ (P k)
    · obtain ⟨c, h3⟩ := (hc (Q k)).2 h2
      exact ⟨fun _ => p k, analyticAt_const, rfl, h3.mono fun u hu => by
        rw [hu, ← h3.self_of_nhds, (g1 _).2, p1], fun h => absurd h h1, fun _ _ => rfl⟩
    · obtain ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := lift (φ k) _ _ (p2 k) (mt (p3Impl k) h2) (g1 (Q k)).1 ((g1 _).2.trans (p1 k).symm)
      exact ⟨Z, z1Impl, z2Impl, powMemAddSubmonoid, fun h => absurd h h1, fun h => absurd h h2⟩
  choose Z z1Impl z2Impl powMemAddSubmonoid finCasesExacts connInProof using hZImpl
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun k => (powMemAddSubmonoid k).and
    ((z1Impl k).eventually_analyticAt.and (g1 (Q k)).1.eventually_analyticAt)).and (eventually_all.2 fun i =>
      (z1Impl (.inl i)).continuousAt.tendsto.eventually (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (show 0 < (Z _ 0).im from z2Impl _ ▸ primrecGtPair _ i rfl))))
  have posOfNeZero : ∀ k, AnalyticOnNhd ℂ (Z k) (Metric.ball 0 δ) := fun k u hu => ((hb u hu).1 k).2.1
  have elimMono : ∀ k, AnalyticOnNhd ℂ (g (Q k)) (Metric.ball 0 δ) := fun k u hu => ((hb u hu).1 k).2.2
  refine ⟨fun i => constantCoeffEqAlgebraMap hδ _ (posOfNeZero (.inl i)), fun i => constantCoeffEqAlgebraMap hδ _ (elimMono (.inl i)), fun j => constantCoeffEqAlgebraMap hδ _ (posOfNeZero (.inr j)),
    fun j => constantCoeffEqAlgebraMap hδ _ (elimMono (.inr j)), ⟨fun i s => ⟨(hb _ (tailGtIffFrame hδ s.2)).2 i,
      ((hb _ (tailGtIffFrame hδ s.2)).1 (.inl i)).1.symm⟩, fun j s => ((hb _ (tailGtIffFrame hδ s.2)).1 (.inr j)).1.symm⟩,
    fun G => ?_, fun k hk => ?_, fun i => ?_, fun b => ?_⟩
  · refine Iff.trans (forall_congr' fun s => Eq.congr_left (congrArg (aeval · G) (funext fun k => by cases k <;> rfl)))
      ((mulIff_21 hδ (fun u => aeval (fun k => g (Q k) u) G)
        (fun u hu => analyticAtGtMvPolynomial_3 _ u (fun k => elimMono k u hu) G) 0).trans ⟨fun h => ?_, continuousLinearMapInProof _ Q G⟩)
    simpa only [(g1 _).2] using h.self_of_nhds
  · obtain ⟨b, h⟩ := finCasesExacts k hk
    exact ⟨p k, b * δ, fun s => by cases k <;> exact (h _).trans (by push_cast; ring)⟩
  · refine ⟨fun ⟨c, h⟩ => (hc (Q (.inl i))).1 ⟨UnlikelyIntersections.upperHalfPlaneOfComplex c, ?_⟩, fun h => ⟨_, fun s => connInProof (.inl i) h _⟩⟩
    filter_upwards [(mulIff_21 hδ _ (posOfNeZero (.inl i)) c).1 h, powMemAddSubmonoid (.inl i)] with u h1 h2
    rw [← h2, h1]
    rfl
  · have hW : ∀ b : ι → ℤ, SubmoduleDimCondition.CsImpl (∑ j, b j • constantCoeffEqAlgebraMap hδ _ (posOfNeZero (.inr j))) ↔ IsAlgebraic ℚ (aevalEqZero b y) := fun b => by
      have artinLSeriesCutOutInWeight_3 : AnalyticOnNhd ℂ (fun u => ∑ j, b j * Z (.inr j) u) (Metric.ball 0 δ) := fun u hu =>
        Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (posOfNeZero _ u hu)
      have hm : aevalEqZero b y ∈ IntermediateField.adjoin AlgebraicNumbersImpl (Set.range P) := prod_mem fun j _ => zpow_mem (Q (.inr j)).2 _
      have h1 : ∀ᶠ u in 𝓝 0, g ⟨_, hm⟩ u = eeImpl (∑ j, b j * Z (.inr j) u) := by
        filter_upwards [continuousLinearMapInProof (Option ι) (fun o => o.elim ⟨_, hm⟩ fun j => Q (.inr j)) (X none * ∏ j, X (some j) ^
          (-b j).toNat - ∏ j, X (some j) ^ (b j).toNat) (by simpa [sub_eq_zero, hQ, hP] using toNatIdentity_2 b y hy),
          eventually_all.2 powMemAddSubmonoid] with u h2 h3
        have h4 : subgroupInProof_19 fun j => eeImpl (Z (.inr j) u) := fun j => Complex.exp_ne_zero _
        refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h4 j))
          (Eq.trans ?_ ((congrArg (· * _) (sumIdentity_264 _ _)).trans (toNatIdentity_2 b _ h4)).symm)
        simpa [sub_eq_zero, ← h3, hφ] using h2
      refine Iff.trans (exists_congr fun c => Iff.trans (forall_congr' fun s => Eq.congr_left (by simp [constantCoeffEqAlgebraMap]))
        (mulIff_21 hδ _ artinLSeriesCutOutInWeight_3 c)) (Iff.trans ⟨fun ⟨c, h⟩ => ⟨eeImpl c, ?_⟩, fun ⟨c, h⟩ => ⟨∑ j, b j * Z (.inr j) 0, ?_⟩⟩
          (hc ⟨_, hm⟩))
      · filter_upwards [h, h1] with u h2 h3 using by rw [h3, h2]
      · filter_upwards [h, h1, (artinLSeriesCutOutInWeight_3 0 (Metric.mem_ball_self hδ)).continuousAt.tendsto.eventually
          (Metric.ball_mem_nhds _ one_pos)] with u h2 h3 h4
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
          (h3.symm.trans (h2.trans (h.self_of_nhds.symm.trans h1.self_of_nhds)))
        rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' hπ] at hn
        rw [dist_eq_norm, hn, add_sub_cancel_left, Complex.norm_intCast] at h4
        rw [hn, Int.abs_lt_one_iff.1 (show |n| < 1 by exact_mod_cast h4), Int.cast_zero, add_zero]
    refine ⟨fun h => Submodule.subset_span ⟨⟨_, mem_algebraicClosure_iff.2 ((hW b).1 h)⟩, rfl⟩, fun h => ?_⟩
    induction h using Submodule.span_induction with
    | mem a ha => exact (hW a).2 (ha.choose_spec ▸ mem_algebraicClosure_iff.1 ha.choose.2)
    | zero => exact ⟨0, by simp⟩
    | add a a' _ _ h1 h2 =>
      obtain ⟨c, h1⟩ := h1
      obtain ⟨c', h2⟩ := h2
      exact ⟨c + c', fun s => by simp [← h1 s, ← h2 s, add_mul, Finset.sum_add_distrib]⟩
    | smul n a _ h1 =>
      obtain ⟨c, h1⟩ := h1
      exact ⟨n * c, fun s => by simp [← h1 s, Finset.mul_sum, mul_assoc]⟩

end

end SubmoduleDimCondition.MulIdentityMvPolynomialCondition
