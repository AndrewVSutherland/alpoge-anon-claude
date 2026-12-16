import P.TranscendenceValuations.ResidueMaps.UniformBoundsCondition
import P.TranscendenceValuations.RelativeDerivations.Subgroup
import P.TranscendenceValuations.ResidueMaps.SpanSingletonPow

set_option autoImplicit false
noncomputable section
namespace UniformBounds.ForallMemRangeFinParamTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem uniformBounds_103 : UniformBounds.UniformBoundsCondition_6 := by
  intro vEqZero uniformBounds_2 fin uniformBounds_4 uniformBounds_19 uniformBounds_48 dNeCoeff contDiffAtGtFderiv uniformBounds_64 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ permInProof_13 tb xEqZero aMemIntermediateField sys W hW
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  obtain ⟨m₀, m0, n, s, s0, hs, valuationLtIsAlgebraic⟩ := aevalDistinct_2 uniformBounds_4 xEqZero sys.factorialBound
  obtain ⟨M, a, c, x, θ, yx, top, valueNeZero_6, a0, c0, hx, ld⟩ := uniformBounds_48 Ω R τ κ t y D μ permInProof_13 tb xEqZero aMemIntermediateField sys W hW m₀ m0 n s s0 (fun i => (hs i).2) valuationLtIsAlgebraic
  obtain ⟨heightOneSpectrum_37, wK⟩ := subalgebraGt uniformBounds_4 xEqZero uniformBounds_2 m0 hs hx yx
  replace heightOneSpectrum_37 := heightOneSpectrum_37 a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld heightOneSpectrum_37 m1
  obtain ⟨casesZero, x', hx'⟩ := sys.fin
  obtain ⟨V, fVImpl, hV⟩ := subalgebraIff_7 uniformBounds_4 xEqZero fin hx' m
  have submoduleZMod_10 := permInProof_13.trans xEqZero.fg
  obtain ⟨D₀, f₀, -⟩ := (vEqZero AlgebraicClosureCarrier Ω permInProof_13 τ t tb).1
  obtain ⟨D', f', -⟩ := (vEqZero AlgebraicClosureCarrier R submoduleZMod_10 _ _ (isTranscendenceBasisElim tb xEqZero.tb)).1
  obtain ⟨c', d, d0, hc⟩ := uniformBounds_19 Ω R M x θ valueNeZero_6 (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.algebraMapIdentity f' c).1 a).symm⟩) fVImpl
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, addSubmonoidInProof_2⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) addSubmonoidInProof_2
  have finsuppStrictBound : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have hSubalgebraIdentity_22 : ∀ i ≤ ρ, ∀ g ∈ K i, subalgebraInProof_8 D μ.ackMembership (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ SubalgebraDerivationCondition D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (finsuppStrictBound i) g (hK i h p)
  generalize m₀ * c * q = N at ld finsuppStrictBound hSubalgebraIdentity_22
  have submoduleZMod_8 : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((aevalIdentity_58 x).pow _)).of_le (hK i h)
  have proveClosedDistanceConstraints := dNeCoeff Ω R τ κ t y D μ permInProof_13 tb xEqZero aMemIntermediateField sys W hW m m1 N ρ V K fVImpl hV fun i h => ⟨submoduleZMod_8 i h, fun g p => (hSubalgebraIdentity_22 i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, subalgebraInProof_8 D μ.ackMembership w (fun _ => 1) g ∧ SubalgebraDerivationCondition D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), aevalIdentity_2 Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, CharZeroCondition_3 AlgebraicClosureCarrier Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.mvPowerSeriesCoeff_4 w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (aevalIdentity_58 s)).mul ((aevalIdentity_58 x).pow _)) heightOneSpectrum_37
  choose hXIdentity_3 wittVector_5 hAbsNormMulFinprodFinitePlaceEqOne dotProductInProof submoduleMatrix_6 hK' using fun i : Fin (ρ + 1) => init _ (finsuppStrictBound i) _ (submoduleZMod_8 i i.is_le) (hSubalgebraIdentity_22 i i.is_le)
  have algebraMapInl_3 : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * aevalIdentity_2 Ω s * aevalIdentity_2 Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ aevalIdentity_2 Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ aevalIdentity_2 Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * aevalIdentity_2 Ω s * aevalIdentity_2 Ω x ^ a = E at ld s₀ heightOneSpectrum_37 algebraMapInl_3
  have MvPolynomialCardCondition_5 : E ≤ V := fun g p => (hV g).2 (heightOneSpectrum_37 g p).1
  have subalgebraInProof_4 : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (algebraMapInl_3 _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a valueNeZero_6))
  have E1Impl : AdjoinDerivationCondition Ω (E : Set R) := top_unique (valuationLtIsAlgebraic.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, algebraMapInl_3 g p, _, algebraMapInl_3 g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a valueNeZero_6)).symm⟩))
  have ev := contDiffAtGtFderiv Ω R τ κ t y D μ permInProof_13 tb xEqZero aMemIntermediateField sys W hW m m1 N ρ E V K D' f' fVImpl ρV MvPolynomialCardCondition_5 ch proveClosedDistanceConstraints ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (wittVector_5 i))).fin_param
  have := permInProof_13.coeffIffRange
  have := submoduleZMod_10.coeffIffRange
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, subgroupInProof W t y m N ρ E V K p G) → subgroupInProof W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, subgroupInProof W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨MvPolynomialCardCondition_5 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨MvPolynomialCardCondition_5 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG mapDomainEqDegree using key
  have ex : ∀ᶠ p in filterInProof, p % m = 1 → subgroupInProof W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (UniformBoundedness.RelativeReductionModP.evalEqPow W hW Ω R).1, (UniformBoundedness.RelativeReductionModP.evalEqPow W hW AlgebraicClosureCarrier R).1, (UniformBoundedness.RelativeReductionModP.indFinBasis W hW R R).2 _ _ D' f'.finrankIdentity, UniformBoundedness.RelativeReductionModP.inlInr_2.filterPrime,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : filterInProof ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp logLeNatAbs h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (logLeNatAbs.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact mapDomainEqDegree p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, fVImpl, subalgebraInProof_4, MvPolynomialCardCondition_5, E1Impl, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι finrankEqSubmodule => ?_⟩
  have s4Impl := uniformBounds_64 Ω R τ κ t y D μ permInProof_13 tb xEqZero aMemIntermediateField sys W hW I L ι finrankEqSubmodule V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule AlgebraicClosureCarrier L, U.FG ∧ span Ω U = ∏ i, (aevalIdentity_2 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (prodEqAevalIdentity ι g), fun f q => uniformBoundsAlgebraMap uniformBounds_4 (forall_mem_range.2 fun J => monoPowLePowLeft (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι finrankEqSubmodule)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule AlgebraicClosureCarrier L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, primrecGtUnpair, wittVector⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (wittVector_5 i)) _).trans subset_union_right) (q L ι finrankEqSubmodule)
      exact ⟨U, fun _ => ⟨submoduleZMod_8 i h, u1, by rw [primrecGtUnpair, submoduleMatrix_6], c, wittVector⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 spanInProof_19 using this
  have it : ∀ a, ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧ (∀ g ∈ M, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      subringInProof_10 W t y m N fun p _ C J => ∀ F n, subalgebraInProof_3 W y ρ E V K p C J F n → SubmoduleSpanCondition W ι p (finrankEqGenus W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨monoPowLePowLeft (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono MvPolynomialCardCondition_5) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(s4Impl M₀ fVImpl a1).1 E MvPolynomialCardCondition_5 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, primrecGtUnpair, wittVector⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (s4Impl M fVImpl u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) proveClosedDistanceConstraints spanInProof_19 primrecGtUnpair
      refine ⟨M', v1, fun g q => ⟨monoPowLePowLeft (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [wittVector, v3] with p h h' _ C j J c1 c2 c3Impl F n q
      exact h' C j J c1 c2 c3Impl _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 c3Impl F n q)
  obtain ⟨M, u1, primrecGtUnpair, wittVector⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨monoPowLePowLeft (primrecGtUnpair g q).1 (by omega) subset_rfl, (primrecGtUnpair g q).2⟩, ?_⟩
  filter_upwards [wittVector, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, c3Impl, q, hDLeG⟩ := h' pm
  rw [hDLeG, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 c3Impl F n q
end UniformBounds.ForallMemRangeFinParamTheory
