import P.TranscendenceValuations.PrimeReductionFilters.ToLinearMapCondition
import P.TranscendenceValuations.PrimeReductionFilters.PowMemPowMulMemMul
import P.TranscendenceValuations.PrimeReductionFilters.SpanSpanOfTowerOneEqSpan
import P.TranscendenceValuations.PrimeReductionFilters.VMembership

set_option autoImplicit false
noncomputable section
namespace PointwiseStopTheory.IrreducibleOrFactorSubsetSdiffTheory
open ValuationHeightToolkit Submodule Set Filter UniformBounds UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory Pointwise
open UniformBoundedness.ReductionModP (GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver charPOfInjectiveAlgebraMapAlgebra)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleIff_13 submoduleIdentity_6)
open UniformBoundedness.RelativeReductionModP.inlInr_2 (algebraMapEqSubmodule surjectiveSubmodule grpOverIdentity_7 grpOverEqSpan_2 filterPrime prodMembership submoduleEqW)
open DynamicalSetting (AlgebraicClosureCarrier)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def submoduleInProof_138 (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (m : ℕ) (P : ∀ p [subringMvPolynomial_3 (W Ω p) (W R p)], (ValuationSubringOverCondition (W R p) →+ ValuationSubringOverCondition (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] C j, GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = m * j + 1 → P p C j
def submoduleResidueField (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (m : ℕ) (U H V : Submodule Ω R) : Prop :=
  submoduleInProof_138 W t y m fun p _ C j => ∀ g ∈ grpOver (W Ω p) (W R p) U ^ j * grpOver _ _ H, C g ∈ grpOver (W Ω p) (W R p) V
variable {W : Wf AlgebraicClosureCarrier} {ι : I → R →ₐ[Ω] L} [IsScalarTower AlgebraicClosureCarrier Ω R] [IsScalarTower AlgebraicClosureCarrier Ω L] [subringPadicAlgCl AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier R] [subringPadicAlgCl AlgebraicClosureCarrier L] {t : τ → Ω} {y : κ → R}
theorem proveClosedDistanceConstraints (lim : SubringCharZeroCondition_2) (hW : KillingFormToSubmoduleCondition W) {D₀ D₁} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {m : ℕ} (m0 : 0 < m) {v h : Set R} (stepSub : v.Finite)
    (baseSuppIdentity : h.Finite) {V : Submodule Ω R} (mem : ∀ g, (∀ O, KillKillData AlgebraicClosureCarrier O → matrixInProof_25 D₁ O m (span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω R ∘ t))) ^ (Fintype.card τ * m) * span AlgebraicClosureCarrier v)
      (span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω R ∘ t))) ^ Fintype.card τ * span AlgebraicClosureCarrier h) g) → g ∈ V) : submoduleResidueField W t y m (span Ω v) (span Ω h) V := by
  have submoduleInProof_51 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := AlgebraicClosureCarrier) submoduleInProof_51).pow n
  obtain ⟨M, -, valuationLtOne, -, hM⟩ := lim W hW R (τ ⊕ κ) _ m 1 _ _ m0 ((f1 (Fintype.card τ * m)).mul (fg_span stepSub)) ((f1 (Fintype.card τ)).mul (fg_span baseSuppIdentity)) D₁ f₁
  have subringInProof_11 : ∀ g ∈ M, g ∈ V := fun g hg => mem g fun O o β b c => hM O o 0 β b c g hg
  unfold submoduleResidueField submoduleInProof_138
  unfold UniformBoundedness.RelativeReductionModP.ValuationCondition at valuationLtOne
  filter_upwards [valuationLtOne, (evalEqPow W hW AlgebraicClosureCarrier R).1, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity f₀), filterPrime, ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f1 (Fintype.card τ * m)) (fg_span stepSub)).1,
    ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f1 (Fintype.card τ)) (fg_span baseSuppIdentity)).1, grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier submoduleInProof_51 (Fintype.card τ * m), grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier submoduleInProof_51 (Fintype.card τ),
    (evalEqPow W hW AlgebraicClosureCarrier R).2.2.1 _ stepSub, (evalEqPow W hW AlgebraicClosureCarrier R).2.2.1 _ baseSuppIdentity, (evalEqPow W hW Ω R).2.2.1 _ stepSub, (evalEqPow W hW Ω R).2.2.1 _ baseSuppIdentity] with p valuationLtOne oneMemPow powBoundInProof f2 hp b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := charPOfInjectiveAlgebraMapAlgebra p _ _ τ _ E hp f2
  have e1 : submoduleInProof_2 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 _ ∘ t)) := by
    rw [image_insert_eq, submoduleEqW, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebraMapEqSubmodule _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds.StopLinTheory.vMembership_9 (k := ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) p C hC.lin (submoduleInProof_2 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := valuationLtOne C hC j 1 (Finset.mem_singleton_self _) hj x (by
    rw [b1Impl.1, b2Impl.1, b3Impl, b4Impl, pointSubmoduleLePow.1, phiInProof.1, existsMvPolynomialAeval_2, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', subringInProof_11 x' hx', e⟩
theorem grpOverEqSpan (hW : KillingFormToSubmoduleCondition W) (t : τ → Ω) {M B : Submodule AlgebraicClosureCarrier L} (𝒦 : Submodule AlgebraicClosureCarrier L) (ptsImage : M.FG) (hB : B = span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t)))) (m q : ℕ) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)] [subringMvPolynomial_3 (W Ω p) (W L p)] j, p = m * j + 1 → grpOver (W AlgebraicClosureCarrier p) (W L p) (M * B ^ (q * m)) ^ j * grpOver _ _ 𝒦 =
      span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) ^ (q * (p - 1)) * (grpOver _ _ M ^ j * grpOver _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have specInProof_3 : B.FG := hB ▸ fg_span f
  filter_upwards [((evalEqPow W hW AlgebraicClosureCarrier L).2.2.2 _ _ ptsImage (specInProof_3.pow (q * m))).1, grpOverIdentity_14 hW specInProof_3 (q * m), (evalEqPow W hW AlgebraicClosureCarrier L).2.2.1 _ f] with p a b c _ _ j hp
  have e1 : p - 1 = m * j := Nat.sub_eq_of_eq_add hp
  have e3Impl : grpOver (W AlgebraicClosureCarrier p) (W L p) B = span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, submoduleEqW, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebraMapEqSubmodule _ _).symm)
  rw [e1, a.1, b, e3Impl]
  exact toFunInvFun_2 _ _ _ _ _ _
theorem ackMembership (uniformBounds_22 : SubmoduleToLinearMapCondition) (lim : SubringCharZeroCondition_2) (hW : KillingFormToSubmoduleCondition W) {D₀ D₁ D₂} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : subringInProof_4 (k := AlgebraicClosureCarrier) (Z t y ι) D₂) {U H V : Submodule Ω R} {𝒰 𝒦 : Submodule AlgebraicClosureCarrier L} (fU : U.FG) (frameIsForm : H.FG) (fVImpl : V.FG) (fgSpan : 𝒰.FG) (secInProof_6 : 𝒦.FG) {m : ℕ} (m0 : 0 < m)
    (spanInProof_23 : span Ω (𝒰 : Set L) = pm ι U) (spanInProof_22 : span Ω (𝒦 : Set L) = pm ι H) (cl : submoduleResidueField W t y m U H V) : ∃ M : Submodule AlgebraicClosureCarrier L, M.FG ∧
      (∀ g ∈ M, g ∈ pm ι V ∧ ∀ O, KillKillData AlgebraicClosureCarrier O → matrixInProof_25 D₂ O m (𝒰 * span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t))) ^ (Fintype.card τ * m)) 𝒦 g) ∧
      submoduleInProof_138 W t y m fun p _ C j => ∀ F ≤ grpOver (W Ω p) (W R p) V, ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (grpOver _ _ U ^ j * grpOver _ _ H) F → SubmoduleSpanCondition W ι p (finrankEqGenus W V p F) M := by
  obtain ⟨B, hB⟩ : ∃ B, B = span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  rw [← hB]
  have specInProof_3 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := grpOverEqSpan hW t 𝒦 fgSpan hB m (Fintype.card τ)
  have cr := aevalIff_3 uniformBounds_22 hW f₀ f₁ f₂
  obtain ⟨M, ptsImage, intermediateFieldInProof_7, aevalEqZero, val⟩ := lim W hW L _ (Z t y ι) m 1 _ _ m0 (fgSpan.mul (specInProof_3.pow (Fintype.card τ * m))) secInProof_6 D₂ f₂
  unfold submoduleResidueField submoduleInProof_138 at cl
  unfold submoduleInProof_138
  have hUBound := aevalEqZero Ω (pm ι V) (prodMembership Finset.univ fun i => fVImpl.map (ι i).toLinearMap) (by
    unfold UniformBoundedness.RelativeReductionModP.ValuationCondition
    filter_upwards [filterInProof_19 Ω R L hW, hom ι hW, cr, ke, cl, grpOverIdentity_12 ι hW fVImpl, grpOverIdentity_12 ι hW fU, grpOverIdentity_12 ι hW frameIsForm, spanEqGrpOver Ω hW fgSpan, spanEqGrpOver Ω hW secInProof_6] with p o hm cr ke cl bV containsSpecialLinear_16 discriminantDerivDeriv bu powBoundCastInjective _ C' hC' j r hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    obtain rfl := Finset.mem_singleton.1 hr
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
    have a := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (sMemEval ι' (submoduleInProof_2 _ ∘ t) (M := grpOver (W AlgebraicClosureCarrier p) (W L p) 𝒰)
      (Eq.trans bu (by rw [spanInProof_23]; exact containsSpecialLinear_16 ι' h)).le (Eq.trans powBoundCastInjective (by rw [spanInProof_22]; exact discriminantDerivDeriv ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := submoduleIff_13.1 ((bV ι' h).ge a)
    exact ⟨g', a1, a2⟩)
  refine ⟨M, ptsImage, fun g hg => ⟨hUBound hg, fun O o β b c => val O o 0 β b c g hg⟩, ?_⟩
  unfold UniformBoundedness.RelativeReductionModP.ValuationCondition at intermediateFieldInProof_7
  filter_upwards [filterInProof_19 Ω R L hW, hom ι hW, cr, ke, grpOverIdentity_12 ι hW fU, grpOverIdentity_12 ι hW frameIsForm, spanEqGrpOver Ω hW fgSpan, spanEqGrpOver Ω hW secInProof_6, intermediateFieldInProof_7] with p o hm cr ke containsSpecialLinear_16 discriminantDerivDeriv bu powBoundCastInjective idealIdentity _ C j hC hp F lF on _ T hT
  obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
  obtain ⟨ι', h, h'⟩ := hm
  obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
  have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
  obtain rfl : T = pm ι' F := hT.trans (submoduleIdentity_54 h h' lF)
  have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (grpOver _ _ 𝒰 ^ j * grpOver _ _ 𝒦) on.2 (by rw [spanIdentity_64, bu, powBoundCastInjective, spanInProof_23, spanInProof_22, containsSpecialLinear_16 ι' h, discriminantDerivDeriv ι' h, powIdentity_93])
  refine e1.ge.trans (span_mono ?_)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), idealIdentity C' hC' j _ (Finset.mem_singleton_self _) hp g ((ke j hp).ge hg)⟩
theorem nz (hW : KillingFormToSubmoduleCondition W) {a : R} (h : a ≠ 0) : ∀ᶠ p in filterInProof, submoduleInProof_2 (W R p) a ≠ 0 := by
  filter_upwards [hW.mem R a, hW.mem R a⁻¹] with p m m'
  have := submoduleIdentity_6 m m'
  rw [mul_inv_cancel₀ h, submoduleEqW] at this
  exact left_ne_zero_of_mul_eq_one this.symm
theorem grpOverBound_9 (hW : KillingFormToSubmoduleCondition W) {U K : Submodule Ω R} (f : U.FG) (f' : K.FG) (j : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)], grpOver (W Ω p) (W R p) (U ^ j * K) = grpOver _ _ U ^ j * grpOver _ _ K := by
  filter_upwards [grpOverIdentity_7 evalEqPow hW (Finset.range j) fun _ => f, ((evalEqPow W hW Ω R).2.2.2 _ _ (f.pow j) f').1] with p a b _
  have := a
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
  rw [b.1, this]
theorem rangeIdentity_2 (evalEqZero_22 : SubmoduleFinrankCondition_3) (hW : KillingFormToSubmoduleCondition W) {D₀ D₁} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG)
    (fVImpl : V.FG) {n m : ℕ} (lt : Module.finrank Ω V < n) (submoduleZMod_8 : ∀ i ≤ n, (K i).FG ∧ K i ≠ ⊥) (ch : MvPolynomialReflMoveIntegerCases (D₁ <| .inl ·) U K n) {ρ : R} (r : ρ ≠ 0)
    (hρ : span Ω {ρ} * span Ω (insert 1 (range y)) ^ ((Fintype.card κ + 2) * m) ≤ U) (cl : ∀ i : Fin (n + 1), submoduleResidueField W t y m U (U ^ (n - i) * K i) V) :
    submoduleInProof_138 W t y m fun p _ C j => ∃ i : Fin (n + 1), ∃ F ≤ grpOver (W Ω p) (W R p) V, ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (grpOver _ _ U ^ j * grpOver _ _ (U ^ (n - i) * K i)) F ∧
      ∃ h ≠ 0, ∀ x ∈ insert 1 (range (submoduleInProof_2 (W R p) ∘ y)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 fVImpl
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η hOneBound_26 hNormEqBy using fun i : Fin (n + 1) => subgroupEquivEval y r hρ (submoduleZMod_8 i i.is_le).2 (n - i)
  have submoduleZMod_11 := (finite_range y).insert 1
  unfold submoduleResidueField submoduleInProof_138 at cl
  unfold submoduleInProof_138
  filter_upwards [eventually_all.2 cl, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, filterPrime, (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity f₀), (indFinBasis W hW R R).2 _ _ D₁ (finrankIdentity f₁),
    (evalEqPow W hW Ω R).2.2.1 _ (finite_range g), eventually_all.2 fun i : Fin (n + 1) => grpOverBound_9 hW fU (submoduleZMod_8 i i.is_le).1 (n - i), eventually_all.2 fun i => nz hW (hNormEqBy i), nz hW r,
    grpOverBound_9 hW (fg_span (R := Ω) submoduleZMod_11) (fg_span_singleton ρ) ((Fintype.card κ + 2) * m), (evalEqPow W hW Ω R).2.2.1 _ submoduleZMod_11, (evalEqPow W hW Ω R).2.2.1 _ (finite_singleton ρ)]
    with p c1 oneMemPow powBoundInProof pp k1Impl k2Impl evalEqSuccAbove wittVector_5 hNonnegativeEqMatrixSubfield hNormEqNormOfNonneg b1Impl b2Impl b3Impl _ C j hC hp
  replace c1 := fun i => c1 i C j hC hp
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨E₀, g₀, -⟩ := k1Impl
  obtain ⟨Δ, f, hΔ⟩ := k2Impl
  have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W R p)
  have ez : submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 (W Ω p) ∘ t) (submoduleInProof_2 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(algebraMapEqSubmodule _ _).symm, rfl]
  rw [ez] at f hC
  have eVImpl : grpOver (W Ω p) (W R p) V = span _ (range (submoduleInProof_2 (W R p) ∘ g)) :=
    (congrArg (grpOver (W Ω p) (W R p)) hg.symm).trans (evalEqSuccAbove.1.trans (congrArg (span _) (range_comp _ _).symm))
  have submoduleInProof_8 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → submoduleInProof_2 _ a * submoduleInProof_2 _ b ∈ grpOver (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, submoduleIdentity_6 p q⟩
  have e : ∀ i : Fin (n + 1), grpOver (W Ω p) (W R p) U ^ (j + n - i) * grpOver _ _ (K i) = grpOver _ _ U ^ j * grpOver _ _ (U ^ (n - i) * K i) := fun i => by
    rw [wittVector_5 i, Nat.add_sub_assoc i.is_le, pow_add, mul_assoc]
  have hSpanLeGrpOver : span (ValuationSubringOverCondition (W Ω p)) {submoduleInProof_2 (W R p) ρ} * span _ (insert 1 (range (submoduleInProof_2 (W R p) ∘ y))) ^ ((Fintype.card κ + 2) * m) ≤ grpOver (W Ω p) (W R p) U := by
    have : grpOver (W Ω p) (W R p) _ ≤ grpOver (W Ω p) (W R p) U := span_mono (image_mono ((mul_comm _ _).trans_le hρ))
    rwa [b1Impl, b2Impl.1, b3Impl.1, image_singleton, image_insert_eq, submoduleEqW, ← range_comp, mul_comm] at this
  obtain ⟨x1, x2Impl⟩ := evalEqZero_22 p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := x2Impl (grpOver _ _ U) (grpOver _ _ V) (fun i => grpOver _ _ (K i)) n (j + n) (by rw [eVImpl]; exact fg_span (finite_range _))
    (by rw [eVImpl]; exact ((finrank_range_le_card (submoduleInProof_2 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v hvImpl η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := submoduleIff_13.1 hvImpl
      obtain ⟨η, e1, e2, rfl⟩ := submoduleIff_13.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨submoduleInProof_8 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨submoduleInProof_8 (hΔ _ v v2).1 e2 (a2 a).1, submoduleInProof_8 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ g ((e ⟨i, Nat.lt_succ_of_le hi⟩).le hg)
  lift i to Fin (n + 1) using Nat.lt_succ_of_le hi
  beta_reduce at on
  rw [e i] at on
  obtain ⟨c, α, h0⟩ := x1 _ (mul_ne_zero (pow_ne_zero j hNormEqNormOfNonneg) (hNonnegativeEqMatrixSubfield i))
  exact ⟨i, F, lF, on, _, h0, prodMemF C lin _ hSpanLeGrpOver hp pp.two_le (show _ ∈ grpOver (W Ω p) (W R p) (U ^ (n - i) * K i) from subset_span ⟨_, hOneBound_26 i, rfl⟩) on.1 c α⟩
end PointwiseStopTheory.IrreducibleOrFactorSubsetSdiffTheory
