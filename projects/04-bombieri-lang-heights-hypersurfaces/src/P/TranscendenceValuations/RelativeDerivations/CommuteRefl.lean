import P.TranscendenceValuations.RelativeDerivations.AddSubmonoidTotalDegreeCondition
import P.TranscendenceValuations.RelativeDerivations.Subgroup
import P.TranscendenceValuations.RelativeDerivations.AlgebIdentity
set_option autoImplicit false
noncomputable section
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter UniformBounds
open UniformPoints.V (instMulIdentityCard subgroupInProof_8)
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem commuteRefl (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (subMembership : UniformBounds.SubringSubCondition) (cert : UniformBounds.GeneralTypeCardCondition_2) (init : UniformBounds.CardAevalIdentityCondition) (fin : UniformBounds.MvPolynomialEvalCondition_4) (chartAtEqFderiv : UniformBounds.SubmoduleFiniteDimensionalCondition) (uniformBounds_9 : UniformBounds.SubmoduleCardCondition_12) (spanBound_4 : UniformBounds.SubmoduleCondition_13) (uniformBounds_28 : UniformBounds.SubmoduleSubringCondition_3) (uniformBounds_37 : UniformBounds.SubmoduleSpanCondition_28) : UniformPoints.V.ValuationConditionLieCondition := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW M x θ e N minpolyIdentity m
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  have hm : m = e * (Fintype.card κ + 2) + 1 := rfl
  clear_value m
  have rtImpl : range (instMulIdentityCard t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (adjoin AlgebraicClosureCarrier (range (instMulIdentityCard t))) Ω := rtImpl ▸ tb.isAlgebraic_field
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos minpolyIdentity.pos (Nat.succ_pos _))
  have addBound_2 := (cert Ω R xEqZero.fg κ y D xEqZero M x θ e N minpolyIdentity).2
  obtain ⟨V, eVImpl, hV⟩ : ∃ V : Submodule Ω R, ratFuncSubmodule D m = V ∧ ∀ g, g ∈ V ↔ TwoFamGenSymData D m (fun _ => 1) g := ⟨_, rfl, fun _ => submoduleIff_5⟩
  have fVImpl : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R xEqZero.fg κ y D xEqZero Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (aevalIdentity_58 μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have submoduleZMod_10 := permInProof_13.trans xEqZero.fg
  obtain ⟨D₀, f₀, -⟩ := (vEqZero AlgebraicClosureCarrier Ω permInProof_13 τ t tb).1
  obtain ⟨D', f', -⟩ := (vEqZero AlgebraicClosureCarrier R submoduleZMod_10 _ _ (isTranscendenceBasisElim tb xEqZero.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, zilberPinkConjectureEqToL, d0, addSubmonoidInProof_2⟩ := chartAtEqFderiv Ω R xEqZero.fg κ y D xEqZero M x θ e N minpolyIdentity τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.algebraMapIdentity f' c).1 a).symm⟩) fVImpl (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have submoduleZMod_8 : ∀ i ≤ ρ, (K i).FG := fun i h => (fgSpanSingletonAevalIdentity _ x θ _ _).of_le (hK i h)
  have proveClosedDistanceConstraints := spanBound_4 Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW m m1 (e * l) ρ V K fVImpl hV fun i h => ⟨submoduleZMod_8 i h, fun g p => wt i ▸ addBound_2 _ _ (sd i h) g (hK i h p)⟩
  have ld := uniformBounds_9 Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW M x θ e N l (K 0) minpolyIdentity m hm d zilberPinkConjectureEqToL d0 addSubmonoidInProof_2
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init AlgebraicClosureCarrier Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt M x θ e N minpolyIdentity (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose hXIdentity_3 wittVector_5 hAbsNormMulFinprodFinitePlaceEqOne dotProductInProof submoduleMatrix_6 _ hK' using fun i : Fin (ρ + 1) =>
    init AlgebraicClosureCarrier Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt M x θ e N minpolyIdentity _ _ (sd i i.is_le) _ (hK i i.is_le)
  have MvPolynomialCardCondition_5 : submoduleAddSubmonoid Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ addBound_2 _ 1 (by omega) g p)
  have algebraMapInl_3 : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ submoduleAddSubmonoid Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J hJImpl using fun o : Option κ => minpolyIdentity.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [submoduleAddSubmonoid, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ submoduleInProof_53 Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext hJImpl)).trans (pderivDivisibilityEqOne xEqZero)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ aevalIdentity_2 Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize submoduleAddSubmonoid Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ MvPolynomialCardCondition_5 algebraMapInl_3
  have ev := uniformBounds_28 Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW m m1 (e * l) ρ E V K D' f' fVImpl ρV MvPolynomialCardCondition_5 ch proveClosedDistanceConstraints ld
  have := permInProof_13.coeffIffRange
  have := submoduleZMod_10.coeffIffRange
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, subgroupInProof W t y m (e * l) ρ E V K p G) → subgroupInProof W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, subgroupInProof W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨MvPolynomialCardCondition_5 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨MvPolynomialCardCondition_5 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG mapDomainEqDegree using key
  have ex : ∀ᶠ p in filterInProof, p % m = 1 → subgroupInProof W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (UniformBoundedness.RelativeReductionModP.evalEqPow W hW Ω R).1, (UniformBoundedness.RelativeReductionModP.evalEqPow W hW AlgebraicClosureCarrier R).1, (UniformBoundedness.RelativeReductionModP.indFinBasis W hW R R).2 _ _ D' f'.finrankIdentity, UniformBoundedness.RelativeReductionModP.inlInr_2.filterPrime,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : filterInProof ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp logLeNatAbs h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p (UniformBoundedness.ReductionModP.ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (logLeNatAbs.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact mapDomainEqDegree p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨G, ?_, fun p g q => (hG p g).1 ((span_mul_span Ω _ _).trans_le (span_le.2 ?_) q)⟩
  swap
  · rintro _ ⟨_, rfl, a, h, rfl⟩
    exact algebraMapInl_3 a h
  rw [subgroupInProof_8, eVImpl]
  refine ⟨fun p g => (hG p g).2, fun I _ _ L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have s4Impl := uniformBounds_37 Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW I L ι finrankEqSubmodule V
  obtain ⟨c₁, h₀⟩ := h₀ I
  obtain ⟨M₀, c₀, a1, a2, a3⟩ := algebIdentity subMembership (instMulIdentityCard t) al (h₀ L ι finrankEqSubmodule)
  rw [prodEqAevalIdentity, s₀] at a2
  have : ∀ i, ∃ U : Submodule AlgebraicClosureCarrier L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, ValuationCondition AlgebraicClosureCarrier t y ι (m * (e * l + i)) c' (instMulIdentityCard t) g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, c', u1, primrecGtUnpair, wittVector⟩ := algebIdentity subMembership (instMulIdentityCard t) al (q L ι finrankEqSubmodule)
      exact ⟨U, fun _ => ⟨submoduleZMod_8 i h, u1, by rw [primrecGtUnpair, prodEqAevalIdentity, submoduleMatrix_6], c', wt i ▸ wittVector⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 spanInProof_19 using this
  have it : ∀ a, ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧ (∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) (instMulIdentityCard t) g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      UniformBounds.subringInProof_10 W t y m (e * l) fun p _ C J => ∀ F n, subalgebraInProof_3 W y ρ E V K p C J F n → SubmoduleSpanCondition W ι p (finrankEqGenus W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono MvPolynomialCardCondition_5) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(s4Impl M₀ fVImpl a1).1 E MvPolynomialCardCondition_5 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, primrecGtUnpair, wittVector⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (s4Impl M fVImpl u1).2 m m1 (e * l) ρ _ _ (instMulIdentityCard t) K 𝒦 rtImpl.ge proveClosedDistanceConstraints spanInProof_19 primrecGtUnpair
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [wittVector, v3] with p h h' _ C j J c1 c2 c3Impl F n q
      exact h' C j J c1 c2 c3Impl _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 c3Impl F n q)
  obtain ⟨M, u1, primrecGtUnpair, wittVector⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(primrecGtUnpair g q).1.mono (by omega) subset_rfl, (primrecGtUnpair g q).2⟩, ?_⟩
  filter_upwards [wittVector, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, c3Impl, q, hDLeG⟩ := h' pm
  change SubmoduleSpanCondition W ι p (G p) M
  rw [hDLeG, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 c3Impl F n q
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory.V
