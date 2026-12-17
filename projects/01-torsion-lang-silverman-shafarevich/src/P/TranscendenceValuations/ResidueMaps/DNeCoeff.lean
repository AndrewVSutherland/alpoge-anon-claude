import P.TranscendenceValuations.ResidueMaps.UniformBoundsCondition
import P.TranscendenceValuations.ResidueMaps.SpanBound
import P.TranscendenceValuations.ResidueMaps.SubEqZero

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CeilDivLeIffLeMulLeMulInvIffTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open UniformBoundedness.RelativeReductionModP.inlInr_2 (grpOverEqSpan_2 algebraMapEqSubmodule surjectiveSubmodule submoduleEqW filterPrime)
open DynamicalSetting (AlgebraicClosureCarrier)
open UniformBounds.StopLinTheory (regMemBot vMembership_9 existsMvPolynomialAeval_2)
theorem relativeInequalityAtIff_6 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {O : ValuationSubring K} {m q : ℕ} {g π : K} (n : π ≠ 0) :
    BoundedByJacobianPower D O m (g * π ^ q) 1 ↔ BoundedByJacobianPower D O m g (O.valuation (π⁻¹ ^ q)) := exists_congr fun _ => and_congr_right fun _ => powIff_24 _ n g q _
theorem dNeCoeff (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (pderivGt : UniformBounds.MvPolynomialCardCondition) (lim : UniformBounds.SubringCharZeroCondition_2) : UniformBounds.SubmoduleSubalgebraCondition_4 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ permInProof_13 tb xEqZero _ _ W hW m m1 N ρ V K fVImpl hV hK
  have evalEqPow : UniformBoundedness.RelativeReductionModP.ProConditionCharPCondition AlgebraicClosureCarrier := UniformBoundedness.RelativeReductionModP.evalEqPow
  have submoduleZMod_10 : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier R := permInProof_13.trans xEqZero.fg
  have _b := regMemBot permInProof_13
  have _c := regMemBot submoduleZMod_10
  obtain ⟨D', subringInProof_8, -⟩ := (vEqZero AlgebraicClosureCarrier R submoduleZMod_10 (τ ⊕ κ) _ (isTranscendenceBasisElim tb xEqZero.tb)).1
  obtain ⟨D₀, f₀, -⟩ := (vEqZero AlgebraicClosureCarrier Ω permInProof_13 τ t tb).1
  have rel := (pderivGt AlgebraicClosureCarrier Ω R (τ ⊕ κ) κ _ D' D Function.Embedding.inr subringInProof_8 xEqZero (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  obtain ⟨v, stepSub, rfl⟩ := Submodule.fg_def.1 fVImpl
  have submoduleInProof_51 := (finite_range (algebraMap Ω R ∘ t)).insert 1
  have key : ∀ i ∈ Iic ρ, ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)] C j J, GenLinMonPerfectFieldData p (submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p = (a + 1) * j + 1 → J + N = (a + 1 - 1) * j + 1 →
      ∀ g ∈ grpOver (W Ω p) (W R p) (span Ω v) ^ (J - i) * grpOver _ _ (K i), C g ∈ grpOver (W Ω p) (W R p) (span Ω v) := fun i hi => by
    obtain ⟨w, submoduleInProof_37, hw⟩ := Submodule.fg_def.1 (hK i hi).1
    obtain ⟨e, he⟩ : ∃ e, e + (N + i) = a * (N + ρ) + 1 := by
      have h1 : N + ρ ≤ a * (N + ρ) := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : i ≤ ρ := hi
      exact ⟨a * (N + ρ) + 1 - (N + i), by omega⟩
    generalize N + ρ = A at he
    obtain ⟨r, hr⟩ : ∃ r, r = (a + 1) * A + 1 := ⟨_, rfl⟩
    have f1 := fun n => (fg_span (R := AlgebraicClosureCarrier) submoduleInProof_51).pow n
    have f2 := fun n => (fg_span (R := AlgebraicClosureCarrier) stepSub).pow n
    have f3Impl := (f2 e).mul (fg_span submoduleInProof_37)
    obtain ⟨M, -, valuationLtOne, -, hM⟩ := lim W hW R (τ ⊕ κ) _ (a + 1) r _ _ (Nat.succ_pos a) ((f1 (Fintype.card τ * (a + 1))).mul (f2 a)) ((f1 (Fintype.card τ * r)).mul f3Impl) D' subringInProof_8
    have subringInProof_11 : ∀ g ∈ M, g ∈ span Ω v := fun g hg => (hV g).2 fun O o π u => (relativeInequalityAtIff_6 u.1).2 ((rel O o _ _ _).1 (by
      have o' : KillKillData AlgebraicClosureCarrier O := o.transitionMapImpl
      have t0 : span AlgebraicClosureCarrier (insert 1 (range (algebraMap Ω R ∘ t))) ≤ submoduleInProof_104 D' 0 1 AlgebraicClosureCarrier o'.2 := span_le.2 (by
        rintro _ (rfl | ⟨l, rfl⟩)
        exacts [mvPolynomialEqZero_2.2 (map_one _).le, mvPolynomialEqZero_2.2 ((O.valuation_le_one_iff _).2 (o.2 _))])
      have v0 : span AlgebraicClosureCarrier v ≤ submoduleInProof_104 D' (a + 1) (O.valuation (π⁻¹ ^ (a + 1 - (a + 1) ⌈/⌉ μ.ackMembership O))) AlgebraicClosureCarrier o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((relativeInequalityAtIff_6 u.1).1 ((hV x).1 (subset_span hx) O o π u))
      have finsuppStrictBound : span AlgebraicClosureCarrier w ≤ submoduleInProof_104 D' ((a + 1) * (N + i)) (O.valuation (π⁻¹ ^ ((a + 1) * (N + i) - ((a + 1) * (N + i)) ⌈/⌉ μ.ackMembership O))) AlgebraicClosureCarrier o'.2 := span_le.2 fun x hx => (rel O o _ _ _).2 ((relativeInequalityAtIff_6 u.1).1 ((hK i hi).2 x (hw.le (subset_span hx)) O o π u))
      have g1 := mulLeSubmodule_2 (powLeSubmodule t0 (Fintype.card τ * (a + 1))) (powLeSubmodule v0 a)
      have g2 := mulLeSubmodule_2 (powLeSubmodule t0 (Fintype.card τ * r)) (mulLeSubmodule_2 (powLeSubmodule v0 e) finsuppStrictBound)
      simp only [mul_zero, zero_add, one_pow, one_mul] at g1 g2
      rw [mul_comm a] at g1
      rw [show e * (a + 1) + (a + 1) * (N + i) = r * a + 1 by rw [mul_comm e, ← mul_add, he, hr]; ring] at g2
      refine hM O o' a _ (pow_ne_zero _ (inv_ne_zero u.1)) ?_ g hg
      by_cases z : a + 1 - (a + 1) ⌈/⌉ μ.ackMembership O = 0
      · simp only [subEqZero_12 (by omega) z, pow_zero, map_one, one_pow, one_mul] at g1 g2 ⊢
        exact .inr ⟨fun x hx => g1 hx, fun x hx => g2 hx⟩
      · exact .inl ⟨_, valuationDistinct_7 _ u.1 u.2.1 z a, fun x hx => g1 hx⟩))
    filter_upwards [valuationLtOne, (evalEqPow W hW AlgebraicClosureCarrier R).1, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (UniformBoundedness.RelativeReductionModP.indFinBasis W hW Ω R).2 τ t D₀ ⟨f₀.dual, f₀.tb.1, f₀.fin, f₀.totalDegreeEqAeval_2⟩, filterPrime,
      (eventually_ge_atTop r).filter_mono (inf_le_left : filterInProof ≤ atTop), ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f1 (Fintype.card τ * (a + 1))) (f2 a)).1,
      ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f1 (Fintype.card τ * r)) f3Impl).1, ((evalEqPow W hW AlgebraicClosureCarrier R).2.2.2 _ _ (f2 e) (fg_span submoduleInProof_37)).1, grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier submoduleInProof_51 (Fintype.card τ * (a + 1)),
      grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier submoduleInProof_51 (Fintype.card τ * r), grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier stepSub a, grpOverEqSpan_2 evalEqPow hW AlgebraicClosureCarrier stepSub e, (evalEqPow W hW AlgebraicClosureCarrier R).2.2.1 w submoduleInProof_37, (evalEqPow W hW Ω R).2.2.1 v stepSub,
      (evalEqPow W hW Ω R).2.2.1 w submoduleInProof_37] with p valuationLtOne oneMemPow powBoundInProof fr hp pr b1Impl b2Impl b3Impl b4Impl pointSubmoduleLePow phiInProof phiInProof_2 aclInProof c1 c2 _ C j J hC hj hJImpl g hg
    obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
    obtain ⟨⟨_⟩, -⟩ := powBoundInProof
    obtain ⟨D₁, fr, -⟩ := fr
    obtain ⟨C₀, hC₀⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra p _ _ τ _ D₁ hp fr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + A := ⟨j - A, (Nat.sub_add_cancel (Nat.le_of_mul_le_mul_left (show (a + 1) * A ≤ (a + 1) * j by omega) (Nat.succ_pos a))).symm⟩
    have p1 : p = (a + 1) * j + r := by rw [hj, hr]; ring
    have LamAlgebraicNumbersCondition : J - i = a * j + e := by
      rw [Nat.add_sub_cancel, mul_add] at hJImpl
      omega
    have e1 : submoduleInProof_2 (W R p) '' insert 1 (range (algebraMap Ω R ∘ t)) = insert 1 (range (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 _ ∘ t)) := by
      rw [image_insert_eq, submoduleEqW, ← range_comp]
      exact congrArg (fun f => insert 1 (range f)) (funext fun l => (algebraMapEqSubmodule _ _).symm)
    rw [← hw, c1.1, c2.1] at hg
    refine vMembership_9 (k := ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) p C hC.lin (submoduleInProof_2 _ ∘ t) hC₀.gen _ _ _ _ (fun x hx => ?_) g hg
    obtain ⟨x', hx', ex⟩ := valuationLtOne C hC j r (Finset.mem_singleton_self _) p1 x (by
      rw [b1Impl.1, b2Impl.1, b3Impl.1, b4Impl, pointSubmoduleLePow, phiInProof, phiInProof_2, aclInProof.1, existsMvPolynomialAeval_2, e1, ← p1, ← LamAlgebraicNumbersCondition]
      exact hx)
    exact subset_span ⟨x', subringInProof_11 x' hx', ex⟩
  exact ((eventually_all_finite (finite_Iic ρ)).2 key).mono fun p h _ C j J a b c i hi => h i hi C j J a b c
end UniformBounds.CeilDivLeIffLeMulLeMulInvIffTheory
