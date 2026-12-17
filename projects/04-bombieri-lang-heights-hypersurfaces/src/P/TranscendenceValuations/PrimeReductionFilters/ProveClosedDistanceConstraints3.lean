import P.TranscendenceValuations.PrimeReductionFilters.MNePolynomial
import P.TranscendenceValuations.PrimeReductionFilters.ProveClosedDistanceConstraints2
import P.TranscendenceValuations.PrimeReductionFilters.EvalEqZero

set_option autoImplicit false
noncomputable section
namespace UniformPoints.PowLePowLeftLeAddSelfTheory.V
open ValuationHeightToolkit Submodule Set Filter UniformBounds UniformBounds.SpanSpanOfTowerLeAddOfSubLeTheory
open Fintype (card)
open UniformBoundedness.ReductionModP (GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver charPOfInjectiveAlgebraMapAlgebra)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleIff_13 submoduleIdentity_6 submoduleIdentity_14)
open UniformBoundedness.RelativeReductionModP.inlInr_2 (algebraMapEqSubmodule grpOverIdentity_7 grpOverEqSpan_2 filterPrime prodMembership submoduleEqW)
open DynamicalSetting (AlgebraicClosureCarrier)
open PointwiseStopTheory.IrreducibleOrFactorSubsetSdiffTheory (nz grpOverBound_9 spanInsert)
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra AlgebraicClosureCarrier Ω] [Algebra Ω R] [Algebra AlgebraicClosureCarrier R] [Algebra Ω L] [Algebra AlgebraicClosureCarrier L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] [DecidableEq I]
def matrixInProof_7 (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (s r : ℕ) (P : ∀ p [subringMvPolynomial_3 (W Ω p) (W R p)], (ValuationSubringOverCondition (W R p) →+ ValuationSubringOverCondition (W R p)) → ℕ → Prop) : Prop :=
  ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] C j, GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = s * j + (r + 1) → P p C j
def submoduleResidueField (W : Wf AlgebraicClosureCarrier) (t : τ → Ω) (y : κ → R) (s r a : ℕ) (U H V : Submodule Ω R) : Prop :=
  matrixInProof_7 W t y s r fun p _ C j => ∀ g ∈ grpOver (W Ω p) (W R p) U ^ (a * j) * grpOver _ _ H, C g ∈ grpOver (W Ω p) (W R p) V
variable {W : Wf AlgebraicClosureCarrier} {ι : I → R →ₐ[Ω] L} [IsScalarTower AlgebraicClosureCarrier Ω R] [IsScalarTower AlgebraicClosureCarrier Ω L] [subringPadicAlgCl AlgebraicClosureCarrier Ω] [subringPadicAlgCl AlgebraicClosureCarrier R] [subringPadicAlgCl AlgebraicClosureCarrier L] {t : τ → Ω} {y : κ → R}
theorem cartierImageInDerivSubmodule (lim : SubringCharZeroCondition_2) (hW : KillingFormToSubmoduleCondition W) {D₀ D₁} {D : κ → Derivation Ω R R} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (rel : ∀ O, KillKillData Ω O → ∀ m g γ, BoundedByJacobianPower D₁ O m g γ ↔ BoundedByJacobianPower D O m g γ) {s r a : ℕ} (s0 : 0 < s) {U H : Submodule Ω R} (fU : U.FG) (frameIsForm : H.FG) (hUBound : U ≤ ratFuncSubmodule D s)
    (logInProof_23 : H ≤ ratFuncSubmodule D ((r + 1) * a + 1)) : submoduleResidueField W t y s r a U H (ratFuncSubmodule D (a + 1)) := by
  obtain ⟨v, stepSub, rfl⟩ := fg_def.1 fU
  obtain ⟨h, baseSuppIdentity, rfl⟩ := fg_def.1 frameIsForm
  have submoduleInProof_51 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have f1 := fun n => (fg_span (R := AlgebraicClosureCarrier) submoduleInProof_51).pow n
  have f2 := (fg_span (R := AlgebraicClosureCarrier) stepSub).pow a
  obtain ⟨M, -, valuationLtOne, -, hM⟩ := lim W hW R (τ ⊕ κ) _ s (r + 1) _ _ s0 ((f1 (card τ * s)).mul f2) ((f1 (card τ * (r + 1))).mul (fg_span baseSuppIdentity)) D₁ f₁
  have subringInProof_11 : ∀ g ∈ M, g ∈ ratFuncSubmodule D (a + 1) := fun g hg => matrixInProof_60.2 fun O o => (rel O o _ _ _).1 (by
    have o' : KillKillData AlgebraicClosureCarrier O := o.transitionMapImpl
    have := hM O o' a 1 one_ne_zero (.inr (by
      rw [map_one, one_pow, one_pow]
      exact ⟨spanInsert_2 t o'.2 o.2 _ _ fun x hx => (rel O o _ _ _).2 (matrixInProof_60.1 (hUBound (subset_span hx)) O o),
        spanInsert t o'.2 o.2 _ fun x hx => (rel O o _ _ _).2 (matrixInProof_60.1 (logInProof_23 (subset_span hx)) O o)⟩)) g hg
    rwa [map_one] at this)
  unfold submoduleResidueField matrixInProof_7
  unfold UniformBoundedness.RelativeReductionModP.ValuationCondition at valuationLtOne
  filter_upwards [valuationLtOne, (evalEqPow W hW AlgebraicClosureCarrier R).1, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity f₀), filterPrime, ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f1 (card τ * s)) f2).1,
    ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f1 (card τ * (r + 1))) (fg_span baseSuppIdentity)).1, grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier submoduleInProof_51 (card τ * s), grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier submoduleInProof_51 (card τ * (r + 1)),
    grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier stepSub a, (evalEqPow W hW AlgebraicClosureCarrier R).2.2.1 _ baseSuppIdentity, (evalEqPow W hW Ω R).2.2.1 _ stepSub, (evalEqPow W hW Ω R).2.2.1 _ baseSuppIdentity] with p valuationLtOne oneMemPow powBoundInProof f2 hp b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof c1 c2 _ C j hC hj g hg
  obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨E, f2, -⟩ := f2
  obtain ⟨C₀, hC₀⟩ := charPOfInjectiveAlgebraMapAlgebra p _ _ τ _ E hp f2
  have e1 : submoduleInProof_2 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 _ ∘ t)) := by
    rw [image_insert_eq, submoduleEqW, ← range_comp]
    exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebraMapEqSubmodule _ _).symm)
  rw [c1.1, c2.1] at hg
  refine UniformBounds.StopLinTheory.vMembership_9 (k := ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) p C hC.lin (submoduleInProof_2 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
  obtain ⟨x', hx', e⟩ := valuationLtOne C hC j (r + 1) (Finset.mem_singleton_self _) hj x (by
    rw [b1Impl.1, b2Impl.1, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof.1, valuationEqOne_5, e1, ← hj]
    exact hx)
  exact subset_span ⟨x', subringInProof_11 x' hx', e⟩
theorem grpOverEqSpan (hW : KillingFormToSubmoduleCondition W) (t : τ → Ω) {M 𝒦 B : Submodule AlgebraicClosureCarrier L} (ptsImage : M.FG) (secInProof_6 : 𝒦.FG) (hB : B = span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t)))) (s q r a : ℕ) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W AlgebraicClosureCarrier p) (W L p)] [subringMvPolynomial_3 (W Ω p) (W L p)] j, p = s * j + (r + 1) → grpOver (W AlgebraicClosureCarrier p) (W L p) (M ^ a * B ^ (q * s)) ^ j * grpOver _ _ (𝒦 * B ^ (q * r)) =
      span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) ^ (q * (p - 1)) * (grpOver _ _ M ^ (a * j) * grpOver _ _ 𝒦) := by
  have f := (finite_range (algebraMap Ω L ∘ t)).insert 1
  have specInProof_3 : B.FG := hB ▸ fg_span f
  filter_upwards [((evalEqPow W hW AlgebraicClosureCarrier L).2.2.2 _ _ (ptsImage.pow a) (specInProof_3.pow (q * s))).1, ((evalEqPow W hW AlgebraicClosureCarrier L).2.2.2 _ _ secInProof_6 (specInProof_3.pow (q * r))).1, grpOverIdentity_14 hW ptsImage a, grpOverIdentity_14 hW specInProof_3 (q * s),
    grpOverIdentity_14 hW specInProof_3 (q * r), (evalEqPow W hW AlgebraicClosureCarrier L).2.2.1 _ f] with p a1 a2 b1Impl b2Impl b3Impl c _ _ j hp
  have e1 : p - 1 = s * j + r := Nat.sub_eq_of_eq_add hp
  have e3Impl : grpOver (W AlgebraicClosureCarrier p) (W L p) B = span (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W L p)) ∘ submoduleInProof_2 _ ∘ t))) := by
    rw [hB, c.1, image_insert_eq, submoduleEqW, ← range_comp]
    exact congrArg (fun u => span _ (insert 1 (range u))) (funext fun a => (algebraMapEqSubmodule _ _).symm)
  rw [e1, a1.1, a2.1, b1Impl, b2Impl, b3Impl, e3Impl]
  exact toFunInvFun_2 _ _ _ _ _ _ _ _
theorem ackMembership (uniformBounds_22 : SubmoduleToLinearMapCondition) (lim : SubringCharZeroCondition_2) (hW : KillingFormToSubmoduleCondition W) {D₀ D₁ D₂} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : subringInProof_4 (k := AlgebraicClosureCarrier) (Z t y ι) D₂) (un : ∀ D, subringInProof_4 (k := AlgebraicClosureCarrier) (Z t y ι) D → D = D₂) {U K V : Submodule Ω R} {M 𝒦 : Submodule AlgebraicClosureCarrier L} (fU : U.FG) (submoduleZMod_8 : K.FG) (fVImpl : V.FG)
    (ptsImage : M.FG) (secInProof_6 : 𝒦.FG) {s r a c l : ℕ} (s0 : 0 < s) {b : Fin l → Ω} (hb : range t ⊆ range b) (cl : submoduleResidueField W t y s r a U K V) (spanInProof_22 : span Ω (𝒦 : Set L) = pm ι K)
    (valuationCondition_98 : ∀ g ∈ 𝒦, ValuationCondition AlgebraicClosureCarrier t y ι ((r + 1) * a + 1) c b g) (hM : ∀ g ∈ M, ValuationCondition AlgebraicClosureCarrier t y ι s ((card τ + 1) * s) b g ∧ g ∈ pm ι U) : ∃ M' : Submodule AlgebraicClosureCarrier L, M'.FG ∧
      (∀ g ∈ M', ValuationCondition AlgebraicClosureCarrier t y ι (a + 1) ((card τ + 1) * (a + 1)) b g ∧ g ∈ pm ι V) ∧ matrixInProof_7 W t y s r fun p _ C j => ∀ G : Set R, (∀ g ∈ G, g ∈ W R p) →
        ∀ F ≤ grpOver (W Ω p) (W R p) V, ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (span _ (submoduleInProof_2 (W R p) '' G) ^ (a * j) * grpOver _ _ K) F → SubmoduleSpanCondition W ι p G M → SubmoduleSpanCondition W ι p (finrankEqGenus W V p F) M' := by
  obtain ⟨B, hB⟩ : ∃ B, B = span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω L ∘ t))) := ⟨_, rfl⟩
  have specInProof_3 : B.FG := hB ▸ fg_span ((finite_range _).insert 1)
  have ke := grpOverEqSpan hW t ptsImage secInProof_6 hB s (card τ) r a
  have cr := aevalIff_3 uniformBounds_22 hW f₀ f₁ f₂
  obtain ⟨M', hSpanEqBy_2, hLimSuccPos, aevalEqZero, val⟩ := lim W hW L _ (Z t y ι) s (r + 1) _ _ s0 ((ptsImage.pow a).mul (specInProof_3.pow (card τ * s))) (secInProof_6.mul (specInProof_3.pow (card τ * r))) D₂ f₂
  unfold submoduleResidueField matrixInProof_7 at cl
  unfold matrixInProof_7
  have hUBound := aevalEqZero Ω (pm ι V) (prodMembership Finset.univ fun i => fVImpl.map (ι i).toLinearMap) (by
    unfold UniformBoundedness.RelativeReductionModP.ValuationCondition
    filter_upwards [filterInProof_19 Ω R L hW, hom ι hW, cr, ke, cl, grpOverIdentity_12 ι hW fVImpl, grpOverIdentity_12 ι hW fU, grpOverIdentity_12 ι hW submoduleZMod_8, spanEqGrpOver Ω hW secInProof_6] with p o hm cr ke cl bV containsSpecialLinear_16 wittVector_5 powBoundCastInjective _ C' hC' j r' hr hp g hg
    obtain ⟨⟨_⟩, ⟨_⟩, -, ⟨_⟩, ⟨_⟩⟩ := o
    rw [Finset.mem_singleton.1 hr] at hp
    obtain ⟨ι', h, -⟩ := hm
    obtain ⟨⟨C, hC⟩, -, sec⟩ := cr
    have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
    have u := (sec ι' h C C' hC hC' _ _ (cl C j hC hp)).1 g (sMemEval ι' (submoduleInProof_2 _ ∘ t) (M := grpOver (W AlgebraicClosureCarrier p) (W L p) M)
      ((span_le.2 fun a x => by
        obtain ⟨g, a1, a2, a3⟩ := submoduleIff_13.1 x
        exact submoduleIff_13.2 ⟨g, (hM g a1).2, a2, a3⟩).trans (containsSpecialLinear_16 ι' h).le) (Eq.trans powBoundCastInjective (by rw [spanInProof_22]; exact wittVector_5 ι' h)) ((ke j hp).le hg))
    obtain ⟨g', a1, -, a2⟩ := submoduleIff_13.1 ((bV ι' h).ge u)
    exact ⟨g', a1, a2⟩)
  refine ⟨M', hSpanEqBy_2, fun g hg => ⟨fun D mvPolynomialLam O comapInProof => ?_, hUBound hg⟩, ?_⟩
  · rw [un D mvPolynomialLam]
    refine mNePolynomial comapInProof.2 (b := algebraMap Ω L ∘ b) ?_ hB s0 (fun g x => (hM g x).1 D₂ f₂ O comapInProof) (fun g x => valuationCondition_98 g x D₂ f₂ O comapInProof) fun β b0Impl h => val O comapInProof a β b0Impl h g hg
    rw [range_comp, range_comp]
    exact image_mono hb
  · unfold UniformBoundedness.RelativeReductionModP.ValuationCondition at hLimSuccPos
    filter_upwards [filterInProof_19 Ω R L hW, hom ι hW, cr, ke, grpOverIdentity_12 ι hW submoduleZMod_8, spanEqGrpOver Ω hW secInProof_6, hLimSuccPos] with p o hm cr ke wittVector_5 powBoundCastInjective idealIdentity _ C j hC hp G hG F lF on sp _ T hT
    obtain ⟨⟨_⟩, ⟨_⟩, ⟨_⟩, -, -⟩ := o
    obtain ⟨ι', h, h'⟩ := hm
    obtain ⟨-, ⟨C', hC'⟩, sec⟩ := cr
    have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W L p)
    obtain rfl : T = pm ι' F := hT.trans (submoduleIdentity_54 h h' lF)
    have hDLeG := spanIdentity_13 ι' (submoduleInProof_2 (W R p)) (fun g => submoduleInProof_2 (W L p) (∏ i, ι i (g i))) (G := G) fun g q =>
      (submoduleIdentity_14 _ fun i => h' i _ (hG _ (q i))).trans (Finset.prod_congr rfl fun i _ => (h i _).symm)
    obtain ⟨E, hE⟩ : ∃ E, E = span (ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) '' G) := ⟨_, rfl⟩
    rw [← hE] at on hDLeG
    obtain ⟨M₀, l₀, e₀⟩ : ∃ M₀ ≤ grpOver (W AlgebraicClosureCarrier p) (W L p) M, span (ValuationSubringOverCondition (W Ω p)) (M₀ : Set (ValuationSubringOverCondition (W L p))) = pm ι' E :=
      ⟨(pm ι' E).restrictScalars _ ⊓ grpOver _ _ M, inf_le_right, le_antisymm (span_le.2 fun _ a => a.1)
        ((sp (pm ι' E) hDLeG.symm).trans (span_mono fun a x => ⟨x.1, subset_span x.2⟩))⟩
    have e1 := (sec ι' h C C' hC hC' _ _ on.1).2 (M₀ ^ (a * j) * grpOver _ _ 𝒦) on.2 (by rw [spanIdentity_64, e₀, powBoundCastInjective, spanInProof_22, wittVector_5 ι' h, powIdentity_93])
    refine e1.ge.trans (span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨e1.le (subset_span ⟨g, hg, rfl⟩), idealIdentity C' hC' j _ (Finset.mem_singleton_self _) hp g
      ((ke j hp).ge (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' l₀ _) le_rfl) hg))⟩
theorem rangeIdentity_2 (hW : KillingFormToSubmoduleCondition W) {z : Option κ → R} {D₀ D₁ D₃} (f₀ : subringInProof_4 (k := AlgebraicClosureCarrier) t D₀) (f₁ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₃ : subringInProof_4 (k := AlgebraicClosureCarrier) (Sum.elim (algebraMap Ω R ∘ t) (z ∘ some)) D₃) {U V : Submodule Ω R} {K : ℕ → Submodule Ω R} (fU : U.FG) (fVImpl : V.FG) {n s a N J : ℕ}
    (lt : Module.finrank Ω V < n) (submoduleZMod_8 : ∀ i ≤ n, K i ≠ ⊥) (ch : MvPolynomialReflMoveIntegerCases (D₁ <| .inl ·) (U ^ a) K n) {ρ : R} (r : ρ ≠ 0) (s0 : 0 < s) (hJImpl : (card κ + 2) * s ≤ J * a)
    (cl : ∀ i : Fin (n + 1), submoduleResidueField W t y s (s * (N + i)) a U (K i) V) : matrixInProof_7 W t y s 0 fun p _ C _ => ∀ G ≤ grpOver (W Ω p) (W R p) U,
      grpOver (W Ω p) (W R p) (span Ω (insert 1 (range z)) ^ J * span Ω {ρ}) ≤ G → ∃ (i : Fin (n + 1)) (j : ℕ), p = s * j + (s * (N + i) + 1) ∧ ∃ F ≤ grpOver (W Ω p) (W R p) V,
        ValuationSubringFintyCondition p (submoduleInProof_2 _ ∘ y) C (G ^ (a * j) * grpOver _ _ (K i)) F ∧ ∃ h ≠ 0, ∀ x ∈ insert 1 (range (submoduleInProof_2 (W R p) ∘ z)), h * x ∈ F := by
  have := Module.Finite.iff_fg.2 fVImpl
  obtain ⟨g, hg⟩ : ∃ g : Fin (Module.finrank Ω V) → R, span Ω (range g) = V := ⟨V.subtype ∘ Module.finBasis Ω V, by
    rw [range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top, Submodule.range_subtype]⟩
  choose η hOneBound_26 hNormEqBy using fun i : Fin (n + 1) => (Submodule.ne_bot_iff _).1 (submoduleZMod_8 i i.is_le)
  have submoduleZMod_11 := (finite_range z).insert 1
  unfold submoduleResidueField matrixInProof_7 at cl
  unfold matrixInProof_7
  filter_upwards [eventually_all.2 cl, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, filterPrime, (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity f₀), (indFinBasis W hW R R).2 _ _ D₁ (finrankIdentity f₁),
    (indFinBasis W hW R R).2 _ _ D₃ (finrankIdentity f₃), (evalEqPow W hW Ω R).2.2.1 _ (finite_range g), grpOverIdentity_7 evalEqPow hW (Finset.range a) fun _ => fU, eventually_all.2 fun i => nz hW (hNormEqBy i), nz hW r,
    grpOverBound_9 hW (fg_span (R := Ω) submoduleZMod_11) (fg_span_singleton ρ) J, (evalEqPow W hW Ω R).2.2.1 _ submoduleZMod_11, (evalEqPow W hW Ω R).2.2.1 _ (finite_singleton ρ),
    (eventually_ge_atTop ((card κ + 2) * (s * (N + n) + 1))).filter_mono (inf_le_left : filterInProof ≤ atTop)] with p c1 oneMemPow powBoundInProof pp k1Impl k2Impl k3 evalEqSuccAbove containsSpecialLinear_16 hNonnegativeEqMatrixSubfield hNormEqNormOfNonneg b1Impl b2Impl b3Impl logLeNatAbs _ C j hC hp G hPowLeG hSpanLeGrpOver
  replace c1 := fun i j => c1 i C j hC
  have lin := hC.lin
  obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨E₀, g₀, -⟩ := k1Impl
  obtain ⟨Δ, f, hΔ⟩ := k2Impl
  obtain ⟨hGt_27, g₃, -⟩ := k3
  obtain ⟨C₃, hValuePos_31⟩ := charPOfInjectiveAlgebraMapAlgebra p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ _ _ hGt_27 pp g₃
  have := mapDomainEqDegree (W AlgebraicClosureCarrier p) (W Ω p) (W R p)
  have ez : ∀ y : κ → R, submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 (W Ω p) ∘ t) (submoduleInProof_2 (W R p) ∘ y) := fun y => funext fun i => by
    rcases i with i | i
    exacts [(algebraMapEqSubmodule _ _).symm, rfl]
  rw [ez] at f hC hValuePos_31
  have eVImpl : grpOver (W Ω p) (W R p) V = span _ (range (submoduleInProof_2 (W R p) ∘ g)) :=
    (congrArg (grpOver (W Ω p) (W R p)) hg.symm).trans (evalEqSuccAbove.1.trans (congrArg (span _) (range_comp _ _).symm))
  have submoduleInProof_8 : ∀ {U : Submodule Ω R} {a b : R}, a ∈ W R p → b ∈ W R p → a * b ∈ U → submoduleInProof_2 _ a * submoduleInProof_2 _ b ∈ grpOver (W Ω p) (W R p) U := fun p q h => subset_span ⟨_, h, submoduleIdentity_6 p q⟩
  have hCastLeIdentity_4 := containsSpecialLinear_16
  rw [Finset.prod_const, Finset.prod_const, Finset.card_range] at hCastLeIdentity_4
  rw [b1Impl, b2Impl.1, b3Impl.1, image_singleton, image_insert_eq, submoduleEqW, ← range_comp] at hSpanLeGrpOver
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show N + n ≤ j from Nat.le_of_mul_le_mul_left
    (Nat.le_of_add_le_add_right (((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans logLeNatAbs).trans_eq hp)) s0)
  have pi : ∀ i ≤ n, p = s * (j + n - i) + (s * (N + i) + 1) := fun i hi => by
    rw [← add_assoc, ← mul_add, show j + n - i + (N + i) = j + (N + n) by omega]
    exact hp
  obtain ⟨x1, x2Impl⟩ := PointwiseStopTheory.StopLinTheory.evalEqZero_22 p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) τ κ _ _ E₀ Δ C pp g₀ f hC
  obtain ⟨i, hi, F, lF, on⟩ := x2Impl (G ^ a) (grpOver _ _ V) (fun i => grpOver _ _ (K i)) n (j + n) (by rw [eVImpl]; exact fg_span (finite_range _))
    (by rw [eVImpl]; exact ((finrank_range_le_card (submoduleInProof_2 (W R p) ∘ g)).trans_eq (Fintype.card_fin _)).trans_lt lt) le_add_self (fun i hi v hvImpl η hη => by
      obtain ⟨v, v1, v2, rfl⟩ := submoduleIff_13.1 (hCastLeIdentity_4.ge (pow_le_pow_left' hPowLeG a hvImpl))
      obtain ⟨η, e1, e2, rfl⟩ := submoduleIff_13.1 hη
      obtain ⟨a1, a2⟩ := ch i hi v v1 η e1
      refine ⟨submoduleInProof_8 v2 e2 a1, fun a => ?_⟩
      beta_reduce
      rw [(hΔ _ v v2).2, (hΔ _ η e2).2]
      exact ⟨submoduleInProof_8 (hΔ _ v v2).1 e2 (a2 a).1, submoduleInProof_8 v2 (hΔ _ η e2).1 (a2 a).2⟩) fun i hi g hg => c1 ⟨i, Nat.lt_succ_of_le hi⟩ _ (pi i hi) g
        (mul_le_mul' ((pow_mul G _ _).ge.trans (pow_le_pow_left' hPowLeG _)) le_rfl hg)
  beta_reduce at on
  rw [← pow_mul] at on
  obtain ⟨_, _, u0⟩ := x1 1 one_ne_zero
  obtain ⟨c, α, h0⟩ := prodNeZero_6 C lin hValuePos_31.gen u0 (mul_ne_zero (pow_ne_zero (a * (j + n - i)) hNormEqNormOfNonneg) (hNonnegativeEqMatrixSubfield ⟨i, Nat.lt_succ_of_le hi⟩))
  exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, _, pi i hi, F, lF, on, _, h0, prodMemF C lin _ hSpanLeGrpOver (sMemSubmodule_2 (pi i hi) ((Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hi N)))).trans logLeNatAbs) hJImpl) (show _ ∈ grpOver (W Ω p) (W R p) (K i) from subset_span ⟨_, hOneBound_26 ⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩) on.1 c α⟩
end UniformPoints.PowLePowLeftLeAddSelfTheory.V
