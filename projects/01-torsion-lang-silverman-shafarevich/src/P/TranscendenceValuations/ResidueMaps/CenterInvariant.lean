import P.TranscendenceValuations.PrimeReductionFilters.SpanSpanOfTowerOneEqSpan

set_option autoImplicit false
noncomputable section
namespace UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory
open Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver matrixInProof_20 charPOfInjectiveAlgebraMapAlgebra)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleIff_13 submoduleIdentity_14)
open UniformBoundedness.RelativeReductionModP.inlInr_2 (algebraMapEqSubmodule surjectiveSubmodule grpOverIdentity_7 filterPrime prodMembership submoduleEqW)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem ofRealIdentity_3 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m m' : ℕ} {g : K}
    {γ γ' : O.ValueGroup} (a : BoundedByJacobianPower D O m g γ) (e : m = m') (l : γ ≤ γ') : BoundedByJacobianPower D O m' g γ' := e ▸ a.mono l
theorem ackBound {c c' q m : ℕ} (a : c ≤ c' + 1) (b : (q + 1) * (m + 2) ≤ c') : c * (m + 1) + q * (m + 2) < c' * (m + 2) := by
  nlinarith [Nat.mul_le_mul_right (m + 1) a]
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I] {W : Wf AlgebraicClosureCarrier} {ι : I → R →ₐ[Ω] L} [IsScalarTower AlgebraicClosureCarrier Ω R] [IsScalarTower AlgebraicClosureCarrier Ω L] [subringPadicAlgCl AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier R] [subringPadicAlgCl AlgebraicClosureCarrier L]
theorem centerInvariant (hW : KillingFormToSubmoduleCondition W) (t : τ → Ω) {M 𝒦 B : Submodule AlgebraicClosureCarrier L} (ptsImage : M.FG) (secInProof_6 : 𝒦.FG) (hB : B = span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t)))) (m q N i : ℕ) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)] [subringMvPolynomial_3 (W Ω p) (W L p)] j J, p = (m + 2) * j + (1 + (m + 2) * (N + i)) → J + N = (m + 1) * (j + (N + i)) + 1 →
      grpOver (W AlgebraicClosureCarrier p) (W L p) (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * grpOver _ _ (M ^ (1 + (N + i) * m) * 𝒦 * B ^ (q * (m + 2) * (N + i))) =
      span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) ^ (q * (p - 1)) * (grpOver _ _ M ^ (J - i) * grpOver _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have specInProof_3 : B.FG := hB ▸ fg_span f
  have mu := fun U U' a b => ((evalEqPow W hW AlgebraicClosureCarrier L).2.2.2 U U' a b).1
  filter_upwards [mu _ _ (ptsImage.pow (m + 1)) (specInProof_3.pow (q * (m + 2))), mu _ _ ((ptsImage.pow (1 + (N + i) * m)).mul secInProof_6) (specInProof_3.pow (q * (m + 2) * (N + i))), mu _ _ (ptsImage.pow (1 + (N + i) * m)) secInProof_6,
    grpOverIdentity_14 hW ptsImage (m + 1), grpOverIdentity_14 hW ptsImage (1 + (N + i) * m), grpOverIdentity_14 hW specInProof_3 (q * (m + 2)), grpOverIdentity_14 hW specInProof_3 (q * (m + 2) * (N + i)), (evalEqPow W hW AlgebraicClosureCarrier L).2.2.1 _ f]
    with p a1 a2 a3 b1Impl b2Impl b3Impl b4Impl c _ _ j J hp hJImpl
  have e1 : p - 1 = (m + 2) * (j + (N + i)) := Nat.sub_eq_of_eq_add (hp.trans (by ring))
  have e2 : J - i = (m + 1) * j + (1 + (N + i) * m) := Nat.sub_eq_of_eq_add (Nat.add_right_cancel (hJImpl.trans (by ring : _ = (m + 1) * j + (1 + (N + i) * m) + i + N)))
  have e3Impl : grpOver (W AlgebraicClosureCarrier p) (W L p) B = span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, submoduleEqW, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebraMapEqSubmodule _ _).symm)
  rw [e1, e2, a1.1, a2.1, a3.1, b1Impl, b2Impl, b3Impl, b4Impl, e3Impl]
  exact vanishingIdealIff _ _ _ _ _ _ _
theorem ackMembership (uniformBounds_22 : SubmoduleToLinearMapCondition) (lim : SubringCharZeroCondition_2) (hW : KillingFormToSubmoduleCondition W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : subringInProof_4 (k := AlgebraicClosureCarrier) (Z t y ι) D₂) (un : ∀ D, subringInProof_4 (k := AlgebraicClosureCarrier) (Z t y ι) D → D = D₂) {V K : Submodule Ω R} {M 𝒦 : Submodule AlgebraicClosureCarrier L} (fVImpl : V.FG) (submoduleZMod_8 : K.FG) (ptsImage : M.FG)
    (secInProof_6 : 𝒦.FG) {m N i c c' l : ℕ} {b : Fin l → Ω} (hb : range t ⊆ range b)
    (proveClosedDistanceConstraints : subringInProof_10 W t y (m + 2) N fun p _ C J => ∀ g ∈ grpOver (W Ω p) (W R p) V ^ (J - i) * grpOver _ _ K, C g ∈ grpOver (W Ω p) (W R p) V) (spanInProof_22 : span Ω (𝒦 : Set L) = pm ι K)
    (valuationCondition_98 : ∀ g ∈ 𝒦, ValuationCondition AlgebraicClosureCarrier t y ι ((m + 2) * (N + i)) c' b g) (hM : ∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι (m + 2) c b g ∧ g ∈ pm ι V) : ∃ M' : Submodule AlgebraicClosureCarrier L, M'.FG ∧
      (∀ g ∈ M', ValuationCondition AlgebraicClosureCarrier t y ι (m + 2) (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b g ∧ g ∈ pm ι V) ∧
      subringInProof_10 W t y (m + 2) N fun p _ C J => ∀ F ≤ grpOver (W Ω p) (W R p) V, ∀ F' ≤ grpOver (W Ω p) (W R p) V, ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (F ^ (J - i) * grpOver _ _ K) F' →
        SubmoduleSpanCondition W ι p (finrankEqGenus W V p F) M → SubmoduleSpanCondition W ι p (finrankEqGenus W V p F') M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have specInProof_3 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have grpOverEqSpan := centerInvariant hW t ptsImage secInProof_6 hB m (Fintype.card τ) N i
  have cr := aevalIff_3 uniformBounds_22 hW f₀ f₁ f₂
  obtain ⟨M', hSpanEqBy_2, hLimSuccPos, aevalEqZero, val⟩ := lim W hW L _ (Z t y ι) (m + 2) (1 + (m + 2) * (N + i)) _ _ (Nat.succ_pos _) ((ptsImage.pow (m + 1)).mul (specInProof_3.pow (Fintype.card τ * (m + 2))))
    (((ptsImage.pow (1 + (N + i) * m)).mul secInProof_6).mul (specInProof_3.pow (Fintype.card τ * (m + 2) * (N + i)))) D₂ f₂
  unfold subringInProof_10 at proveClosedDistanceConstraints ⊢
  have hUBound := aevalEqZero Ω (pm ι V) (prodMembership Finset.univ fun i => fVImpl.map (ι i).toLinearMap) (by
    unfold UniformBoundedness.RelativeReductionModP.ValuationCondition
    filter_upwards [filterInProof_19 Ω R L hW, hom ι hW, cr, grpOverEqSpan, proveClosedDistanceConstraints, grpOverIdentity_12 ι hW fVImpl, grpOverIdentity_12 ι hW submoduleZMod_8, spanEqGrpOver Ω hW secInProof_6] with p o hm cr grpOverEqSpan proveClosedDistanceConstraints bV wittVector_5 powBoundCastInjective _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
    have hJImpl : (m + 1) * j + (1 + (N + i) * m) + i + N = (m + 1) * (j + (N + i)) + 1 := by ring
    have a := (sec ι' h C C' hC hC' _ _ (proveClosedDistanceConstraints C (j + (N + i)) _ hC (hp.trans (by ring)) hJImpl)).1 g (sMemEval ι' (submoduleInProof_2 _ ∘ t) (M := grpOver (W AlgebraicClosureCarrier p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := submoduleIff_13.1 x
        exact submoduleIff_13.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (bV ι' h).le) (Eq.trans powBoundCastInjective (by rw [spanInProof_22]; exact wittVector_5 ι' h)) ((grpOverEqSpan j _ hp hJImpl).le hg))
    obtain ⟨g', a1, -, a2⟩ := submoduleIff_13.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', hSpanEqBy_2, fun g hg => ⟨fun D mvPolynomialLam O comapInProof => ?_, hUBound hg⟩, ?_⟩
  · rw [un D mvPolynomialLam]
    obtain ⟨β, -, hValuePos_27, hβ⟩ := valuationDistinct (algebraMap Ω L ∘ b) O
    have h1 := oneBound_2 (algebraMap Ω L ∘ b) O
    have elimInProof_8 : M ≤ submoduleInProof_104 D₂ (m + 2) (ht (algebraMap Ω L ∘ b) O ^ c) AlgebraicClosureCarrier comapInProof.2 := fun g x => (hM g x).1 D₂ f₂ O comapInProof
    have hSubmoduleBound : 𝒦 ≤ submoduleInProof_104 D₂ ((m + 2) * (N + i)) (ht (algebraMap Ω L ∘ b) O ^ c') AlgebraicClosureCarrier comapInProof.2 := fun g x => valuationCondition_98 g x D₂ f₂ O comapInProof
    have botGt : B ≤ submoduleInProof_104 D₂ 0 (ht (algebraMap Ω L ∘ b) O) AlgebraicClosureCarrier comapInProof.2 := hB.le.trans (span_le.2 (by
      rintro _ (rfl | ⟨a, rfl⟩)
      · exact mvPolynomialEqZero_2.2 ((map_one _).trans_le h1)
      · obtain ⟨x, e⟩ := hb ⟨a, rfl⟩
        have := heightBound (algebraMap Ω L ∘ b) O x
        rw [Function.comp_apply, e] at this
        exact mvPolynomialEqZero_2.2 this))
    have aG := mulLeSubmodule_2 (powLeSubmodule elimInProof_8 (m + 1)) (powLeSubmodule botGt (Fintype.card τ * (m + 2)))
    have aH := mulLeSubmodule_2 (mulLeSubmodule_2 (powLeSubmodule elimInProof_8 (1 + (N + i) * m)) hSubmoduleBound) (powLeSubmodule botGt (Fintype.card τ * (m + 2) * (N + i)))
    have nm := ackBound (c := c) (q := Fintype.card τ) (m := m) (c' := max (c - 1) ((Fintype.card τ + 1) * (m + 2))) (Nat.le_add_of_sub_le (le_max_left _ _)) (le_max_right _ _)
    show BoundedByJacobianPower D₂ O (m + 2) g (ht (algebraMap Ω L ∘ b) O ^ max (c - 1) ((Fintype.card τ + 1) * (m + 2)))
    generalize max (c - 1) ((Fintype.card τ + 1) * (m + 2)) = e at nm ⊢
    generalize ht (algebraMap Ω L ∘ b) O = h at aG aH h1 hβ ⊢
    have hvImpl : O.valuation (β ^ e) = h ^ e := by rw [map_pow, hβ]
    refine ofRealIdentity_3 (val O comapInProof (m + 1) (β ^ e) (pow_ne_zero _ hValuePos_27) ?_ g hg) rfl hvImpl.le
    rw [hvImpl]
    rcases h1.eq_or_lt with rfl | u
    · exact .inr ⟨fun g x => ofRealIdentity_3 (aG x) (by ring) (by simp), fun g x => ofRealIdentity_3 (aH x) (by ring) (by simp)⟩
    · refine .inl ⟨_, ?_, fun g x => ofRealIdentity_3 (aG x) (by ring) le_rfl⟩
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right₀ u nm
  · unfold UniformBoundedness.RelativeReductionModP.ValuationCondition at hLimSuccPos
    filter_upwards [filterInProof_19 Ω R L hW, hom ι hW, cr, grpOverEqSpan, grpOverIdentity_12 ι hW submoduleZMod_8, spanEqGrpOver Ω hW secInProof_6, hLimSuccPos, (eventually_ge_atTop (1 + (m + 2) * (N + i))).filter_mono (inf_le_left : filterInProof ≤ atTop)]
      with p o hm cr grpOverEqSpan wittVector_5 powBoundCastInjective idealIdentity ge _ C j J hC hp hJImpl F lF F' wittVectorIdealIdentity on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + i ≤ j from Nat.le_of_mul_le_mul_left (show (m + 2) * (N + i) ≤ (m + 2) * j by omega) (Nat.succ_pos _))
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F' := hT.trans (submoduleIdentity_54 h h' wittVectorIdealIdentity)
    have hp' : p = (m + 2) * j + (1 + (m + 2) * (N + i)) := hp.trans (by ring)
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ grpOver (W AlgebraicClosureCarrier p) (W L p) M, span (ValuationSubringOverCondition (W Ω p)) (M₀ : Set (ValuationSubringOverCondition (W L p))) = pm ι' F :=
      ⟨(pm ι' F).restrictScalars _ ⊓ grpOver _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' F) (submoduleIdentity_54 h h' lF).symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (J - i) * grpOver _ _ 𝒦) on.2 (by rw [spanIdentity_64, e₀, powBoundCastInjective, spanInProof_22, wittVector_5 ι' h, powIdentity_93])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), idealIdentity C' hC' j _ (Finset.mem_singleton_self _) hp' g
      ((grpOverEqSpan j J hp' hJImpl).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
end
theorem uniformBounds_37 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (uniformBounds_22 : UniformBounds.SubmoduleToLinearMapCondition) (lim : UniformBounds.SubringCharZeroCondition_2) : UniformBounds.SubmoduleSpanCondition_28 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D permInProof_13 tb isHomogeneousIdentity aMemIntermediateField _ W hW I _ _ L _ _ _ _ ι finrankEqSubmodule V M fVImpl ptsImage
  have := zeroLocusGt AlgebraicClosureCarrier Ω
  obtain ⟨fL, -, -, hSec_5, -⟩ := pow.2 Ω R isHomogeneousIdentity.fg aMemIntermediateField L I ι finrankEqSubmodule
  have submoduleZMod_10 := IntermediateFieldCharZeroCondition.trans permInProof_13 isHomogeneousIdentity.fg
  replace fL := IntermediateFieldCharZeroCondition.trans permInProof_13 fL
  have := coeffIffRange permInProof_13
  have := coeffIffRange submoduleZMod_10
  have := coeffIffRange fL
  obtain ⟨⟨D₀, f₀, -⟩, -⟩ := vEqZero AlgebraicClosureCarrier Ω permInProof_13 τ t tb
  obtain ⟨⟨D₁, f₁, -⟩, -⟩ := vEqZero AlgebraicClosureCarrier R submoduleZMod_10 _ _ (isTranscendenceBasisElim tb isHomogeneousIdentity.tb)
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := vEqZero AlgebraicClosureCarrier L fL _ (Z t y ι) (isTranscendenceBasisElim tb (hSec_5 κ y isHomogeneousIdentity.tb))
  refine ⟨fun E lE mulBoundInProof_3 => ?_, fun m hm N ρ c l b K 𝒦 hb proveClosedDistanceConstraints hK hM => ?_⟩
  · obtain ⟨s, rfl⟩ := ptsImage
    rw [span_span_of_tower] at mulBoundInProof_3
    filter_upwards [hom ι hW, grpOverIdentity_12 ι hW (fVImpl.of_le lE), (evalEqPow W hW Ω L).2.2.1 s s.finite_toSet] with p hm cardFactorial_2 bs _ _ T hT
    obtain ⟨ι', h, h'⟩ := hm
    obtain rfl : T = span _ (submoduleInProof_2 (W L p) '' s) := hT.trans ((submoduleIdentity_54 h h' (show grpOver _ _ E ≤ grpOver _ _ V from span_mono (image_mono lE))).trans
      ((cardFactorial_2 ι' h).symm.trans ((congrArg _ mulBoundInProof_3.symm).trans bs.1)))
    exact span_mono fun a x => ⟨subset_span x, image_mono subset_span x⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ m from hm)
    have le := fun i : Fin (ρ + 1) => Nat.lt_succ_iff.1 i.2
    choose c' hc using fun i : Fin (ρ + 1) => (hK i (le i)).2.2.2
    unfold IsAlgebraicSubfieldCondition subringInProof_10 at proveClosedDistanceConstraints
    choose M' a1 a2 a3 using fun i : Fin (ρ + 1) => ackMembership uniformBounds_22 lim hW f₀ f₁ f₂ un fVImpl (hK i (le i)).1 ptsImage (hK i (le i)).2.1 (m := m) (N := N) (i := i) hb
      (by
        unfold subringInProof_10
        filter_upwards [proveClosedDistanceConstraints] with p h _ C j J x y z using h C j J x y z i (le i)) (hK i (le i)).2.2.1 (hc i) hM
    refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
    · have : ⨆ i, M' i ≤ submoduleInProof_318 AlgebraicClosureCarrier (m + 2) t y ι (max (c - 1) ((Fintype.card τ + 1) * (m + 2))) b ⊓ (pm ι V).restrictScalars AlgebraicClosureCarrier :=
        iSup_le fun i g x => ⟨submoduleIffValuationCondition.2 (a2 i g x).1, (a2 i g x).2⟩
      exact ⟨submoduleIffValuationCondition.1 (this hg).1, (this hg).2⟩
    · unfold subringInProof_10 at a3 ⊢
      filter_upwards [eventually_all.2 a3] with p h _ C j J x y z i hi F lF F' wittVectorIdealIdentity on sp _ T hT
      exact (h ⟨i, Nat.lt_succ_of_le hi⟩ C j J x y z F lF F' wittVectorIdealIdentity on sp T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory
