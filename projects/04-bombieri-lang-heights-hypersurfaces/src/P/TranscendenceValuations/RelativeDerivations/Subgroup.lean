import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ReductionModPrimes.Fin

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem IntermediateFieldCharZeroCondition.coeffIffRange {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  { zeroLocusGt AlgebraicClosureCarrier K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem subringInProof_4.finrankIdentity {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : subringInProof_4 z D) : frameInProof z D :=
  ⟨h.dual, h.tb.1, h.fin, h.totalDegreeEqAeval_2⟩
theorem pderivDivisibilityEqOne {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : subringInProof_4 y D) :
    pderivDivisibility (D ·) (Option.elim · 1 y) = 1 := by
  rw [pderivDivisibility, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem prodEqAevalIdentity {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (aevalIdentity_2 Ω g).map (ι i).toLinearMap := by
  simp only [aevalIdentity_2, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def subalgebraInProof_3 [subringMvPolynomial_3 (W Ω p) (W R p)] (C : ValuationSubringOverCondition (W R p) →+ ValuationSubringOverCondition (W R p)) (J : ℕ) (F : ℕ → Submodule (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = grpOver _ _ E ∧ ∀ a, n a ≤ ρ ∧ grpOver _ _ E ≤ F a ∧ F a ≤ grpOver _ _ V ∧ ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (F a ^ (J - n a) * grpOver _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def subgroupInProof (G : Set R) : Prop := ∃ (_ : subringMvPolynomial_3 (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ subalgebraInProof_3 W y ρ E V K p C J F n ∧ G = finrankEqGenus W V p (F ρ)
end
theorem modelCert : SubmoduleConditionUniformBounds_3 := by
  intro vEqZero _ pow model cert init fin chartAtEqFderiv uniformBounds_9 spanBound_4 uniformBounds_28 uniformBounds_37 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  obtain ⟨M, x, θ, e, N, minpolyIdentity⟩ := model Ω R xEqZero.fg κ y D xEqZero gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos minpolyIdentity.pos (Nat.succ_pos _))
  have addBound_2 := (cert Ω R xEqZero.fg κ y D xEqZero M x θ e N minpolyIdentity).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ TwoFamGenSymData D m (fun _ => 1) g := ⟨_, fun _ => submoduleIff_5⟩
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
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (wittVector_5 i))).fin_param
  have valueNeZero_6 := pow_ne_zero (Fintype.card κ + 2) minpolyIdentity.ne
  have x1 := algebraMapInl_3 1 (minpolyIdentity.mem (.inl rfl))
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
    obtain ⟨C, hC⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (logLeNatAbs.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact mapDomainEqDegree p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, fVImpl, fun z => valueNeZero_6 (by simpa [z] using x1), MvPolynomialCardCondition_5, top_unique (minpolyIdentity.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, algebraMapInl_3 a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ valueNeZero_6]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have s4Impl := uniformBounds_37 Ω R τ κ t y D permInProof_13 tb xEqZero aMemIntermediateField gt W hW I L ι finrankEqSubmodule V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, ValuationCondition AlgebraicClosureCarrier t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule AlgebraicClosureCarrier L, U.FG ∧ span Ω U = ∏ i, (aevalIdentity_2 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, ValuationCondition AlgebraicClosureCarrier t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (prodEqAevalIdentity ι g), fun f q => submoduleIffValuationCondition.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => submoduleIffValuationCondition.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι finrankEqSubmodule)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule AlgebraicClosureCarrier L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, ValuationCondition AlgebraicClosureCarrier t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (wittVector_5 i)) _).trans subset_union_right) (q L ι finrankEqSubmodule)
      exact ⟨U, fun _ => ⟨submoduleZMod_8 i h, u1, by rw [primrecGtUnpair, submoduleMatrix_6], c, wt i ▸ wittVector⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 spanInProof_19 using this
  have it : ∀ a, ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧ (∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      subringInProof_10 W t y m (e * l) fun p _ C J => ∀ F n, subalgebraInProof_3 W y ρ E V K p C J F n → SubmoduleSpanCondition W ι p (finrankEqGenus W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono MvPolynomialCardCondition_5) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(s4Impl M₀ fVImpl a1).1 E MvPolynomialCardCondition_5 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, primrecGtUnpair, wittVector⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (s4Impl M fVImpl u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) proveClosedDistanceConstraints spanInProof_19 primrecGtUnpair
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
end UniformBounds
