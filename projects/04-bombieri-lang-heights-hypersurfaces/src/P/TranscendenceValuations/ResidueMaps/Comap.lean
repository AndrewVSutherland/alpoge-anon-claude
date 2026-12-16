import P.TranscendenceValuations.PrimeReductionFilters.HImageDisjoint
import P.TranscendenceValuations.ResidueMaps.ProdHomRelToSquareBlockProp
import P.TranscendenceValuations.ReductionModPrimes.Fin
set_option autoImplicit false

namespace UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases
open IntermediateField Set UniformBoundedness.ReductionModP.J ValuationHeightToolkit Submodule Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver arithmeticEqMvPolynomial)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem coeffIffRange {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  { charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier K).injective with
    fg := h
    reg := fun _ p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
noncomputable def comapInProof_2 {K : Type} [Field K] (V : ValuationSubring K) : V →+* ValuationSubringOverCondition V := IsLocalRing.residue V
theorem residueIffSub {K : Type} [Field K] {V : ValuationSubring K} {a : K} (h : a ∈ V) : mvPowerSeries (comapInProof_2 V) a (submoduleInProof_2 V a) := ⟨h, (dif_pos h : submoduleInProof_2 V a = comapInProof_2 V ⟨a, h⟩).symm⟩
theorem rangeInclusionGen {K : Type} [Field K] {V : ValuationSubring K} {a : K} {b : ValuationSubringOverCondition V} (h : mvPowerSeries (comapInProof_2 V) a b) : submoduleInProof_2 V a = b := (residueIffSub h.1).2.symm.trans h.2

theorem spanEqTop {W : Wf AlgebraicClosureCarrier} (red : KillingFormToSubmoduleCondition W) {S σ : Type} [Field S] [Algebra AlgebraicClosureCarrier S] [subringPadicAlgCl AlgebraicClosureCarrier S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation AlgebraicClosureCarrier S S}
    (f : subringInProof_4 w Δ) {A : S} {r : ℕ} {G H N : Submodule AlgebraicClosureCarrier S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W w 1 G {r + 1} (fun _ => H) U)
    (a : A * ∏ j, h j ∈ G) (b : A ^ (r + 1) * (∏ j, h j) ^ r * evalInProof Δ h ∈ H) : A * evalInProof Δ h ∈ N := by
  by_cases z : evalInProof Δ h = 0
  · rw [z, mul_zero]
    exact zero_mem N
  have : subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier := coeffIffRange (fg_top_iff.2 inferInstance)
  have : filterInProof.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := UniformBoundedness.RelativeReductionModP.evalEqPow W red AlgebraicClosureCarrier S
  have e1 : ∀ᶠ p in filterInProof, p.Prime ∧ r + 1 ≤ p := Eventually.and (mem_inf_of_right (mem_principal_self _)) (mem_inf_of_left (eventually_ge_atTop _))
  obtain ⟨p, ⟨⟨pp, l⟩, ⟨o⟩, _, _⟩, ⟨q1Impl, q2Impl⟩, ⟨q3Impl, q4Impl⟩, m1, prodEqMul, maxLeMaxRightMap⟩ := ((e1.and k1Impl).and (((k2Impl {A * evalInProof Δ h} (finite_singleton _)).and
    (k3 _ N (fg_span_singleton (A * evalInProof Δ h)) fN).1).and ((((UniformBoundedness.RelativeReductionModP.indFinBasis W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (finiteDimensionalAdjoin f).1, (finiteDimensionalAdjoin f).2⟩).and valuationLtOne).and
      ((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (evalInProof Δ h)⁻¹)))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  obtain ⟨D, fr, d⟩ := q3Impl
  obtain ⟨C, c⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra _ _ _ σ _ D pp fr
  have J : mvPowerSeries (comapInProof_2 _) (evalInProof Δ h) (arithmeticEqMvPolynomial D (submoduleInProof_2 (W S (j + (r + 1))) ∘ h)) := mvPowerSeries.det fun a b => (residueIffSub (d a _ (prodEqMul b)).1).imp fun _ q => q.trans (d a _ (prodEqMul b)).2.symm
  have T : mvPowerSeries (comapInProof_2 _) (∏ i, h i) (∏ i, (submoduleInProof_2 (W S (j + (r + 1))) ∘ h) i) := mvPowerSeries.inlMemInr fun i => residueIffSub (prodEqMul i)
  have LamAlgebraicNumbersCondition := J.mul (residueIffSub maxLeMaxRightMap)
  rw [mul_inv_cancel₀ z] at LamAlgebraicNumbersCondition
  obtain ⟨C', c', e⟩ := UniformBoundedness.ReductionModP.differentiableAtEqToP _ _ _ σ _ D pp fr C _ c (left_ne_zero_of_mul_eq_one (LamAlgebraicNumbersCondition.2.symm.trans (map_one _)))
  have boundedDegreeRename_2 : ∀ (X : Submodule AlgebraicClosureCarrier S) a b, a ∈ X → mvPowerSeries (comapInProof_2 _) a b → b ∈ grpOver (W AlgebraicClosureCarrier (j + (r + 1))) (W S (j + (r + 1))) X := fun X a b m q =>
    subset_span ⟨a, m, rangeInclusionGen q⟩
  have x := q4Impl C c j _ (Finset.mem_singleton_self _) (by rw [one_mul]) _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (boundedDegreeRename_2 _ _ _ a ((residueIffSub m1).mul T)) j)
    (boundedDegreeRename_2 _ _ _ b ((((residueIffSub m1).pow (r + 1)).mul (T.pow r)).mul J)))
  have y : C' ((∏ i, (submoduleInProof_2 (W S (j + (r + 1))) ∘ h) i) ^ (j + r)) = 1 := (congrArg C' (Finset.prod_pow _ _ _).symm).trans
    ((c'.mon fun _ => ⟨j + r, (j + r).lt_succ_self⟩).trans (ite_eq_left fun _ => rfl))
  rw [show ∀ a T J : ValuationSubringOverCondition (W S (j + (r + 1))), (a * T) ^ j * (a ^ (r + 1) * T ^ r * J) = a ^ (j + (r + 1)) * T ^ (j + r) * J from fun _ _ _ => by ring,
    e, c'.lin, y, mul_one, ← rangeInclusionGen ((residueIffSub m1).mul J)] at x
  exact q2Impl.2.2 (q1Impl.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem redPtsImage (uniformBounds : UpdateSubringCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) (lim : SubringCharZeroCondition_2) (res : MvPolynomialExpCondition) {L S σ : Type} [Field L] [Field S] [Algebra AlgebraicClosureCarrier L] [Algebra AlgebraicClosureCarrier S] [Fintype σ] [DecidableEq σ]
    {O : ValuationSubring L} {φ : O →+* S} (injectiveIdentity : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : AlgebraicClosureCarrier, mvPowerSeries φ (algebraMap AlgebraicClosureCarrier L c) (algebraMap AlgebraicClosureCarrier S c))
    (i : σ) : SubringEvalCondition_2 AlgebraicClosureCarrier φ i := by
  intro u E w Δ f natDegreeBound un hw f' g η A h r hg hη
  obtain ⟨W, red⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  have := coeffIffRange f.fg
  have := coeffIffRange f'.fg
  obtain ⟨M, ptsImage, valuationLtOne, -, l⟩ := lim W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, valuationSubringInProof_7, -⟩ := uniformBounds AlgebraicClosureCarrier L f.fg σ O u i natDegreeBound
  have overSpec_2 : ∀ a b, a * b ∈ O → ∀ b' ∈ span AlgebraicClosureCarrier {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have spanInProof_21 : ∀ m ∈ M, u i * m ∈ O := fun m q => valuationEqOne_2 uniformBounds_2 f d natDegreeBound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [pow_one, map_inv₀]
    exact (one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1, aevalEqSpan ⟨u, valuationSubringInProof_7, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      ((one_mul _).trans (pow_zero _)).symm⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := evalDistinct cs ptsImage spanInProof_21
  obtain ⟨m, q, e⟩ := (hN _).1 (spanEqTop (A := A) (h := h) (U := integrableGtNorm φ ((u i * ·) '' M)) red f' fN (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, spanInProof_21 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (res W red L σ u 1 (r + 1) _ _ one_pos (fg_span_singleton g) (fg_span_singleton η) S O i φ w M natDegreeBound un injectiveIdentity lo cs hw ptsImage
      (fun b q => one_mul b ▸ overSpec_2 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (overSpec_2 _ _ hη.1 a p) (spanInProof_21 a' p')) valuationLtOne) (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  refine ⟨m, e, fun U logDetGt a β hValuePos_27 x y => l U logDetGt a β hValuePos_27 (.inr ⟨aevalEqSpan ?_ logDetGt.2, aevalEqSpan y logDetGt.2⟩) m q⟩
  rwa [one_mul, pow_one]

end UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases

theorem UniformBounds.ValuationSurjectivePosIffTheory.uniformBounds_60 : UniformBounds.UniformBoundsCondition_5 := by
  intro vEqZero uniformBounds _ uniformBounds_2 rel log lim res Ω L S τ κ _ _ _ _ _ _ _ _ _ _ _ _ t y i O φ s y' D Δ fg _ natDegreeBound injectiveIdentity lo cs hs hy f f' M x x' ρ a w c h
  exact UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases.integralBoundEqMin vEqZero uniformBounds uniformBounds_2 rel log (UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases.redPtsImage uniformBounds uniformBounds_2 lim res injectiveIdentity lo cs _) fg natDegreeBound injectiveIdentity lo cs hs hy f f'
    (fun U => pow_ne_zero a (one_pos.trans_le (le_max_left _ _)).ne') h
