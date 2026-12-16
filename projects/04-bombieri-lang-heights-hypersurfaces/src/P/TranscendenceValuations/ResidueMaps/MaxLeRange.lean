import P.TranscendenceValuations.ResidueMaps.MonForallCongrRight
import P.TranscendenceValuations.ResidueMaps.Comap
set_option autoImplicit false

namespace UniformBounds.MonLinTheory
open IntermediateField Set UniformBoundedness.ReductionModP.J ValuationHeightToolkit Submodule Filter UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver arithmeticEqMvPolynomial)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem evalMemN {W : Wf AlgebraicClosureCarrier} (red : KillingFormToSubmoduleCondition W) {S σ : Type} [Field S] [Algebra AlgebraicClosureCarrier S] [subringPadicAlgCl AlgebraicClosureCarrier S] [Fintype σ] [DecidableEq σ] {w h : σ → S} {Δ : σ → Derivation AlgebraicClosureCarrier S S}
    (f : subringInProof_4 w Δ) {A : S} {n r : ℕ} {G H N : Submodule AlgebraicClosureCarrier S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W w n G {r} (fun _ => H) U)
    (z : evalInProof Δ h ≠ 0) (n0 : 0 < n) (finrankIdentity_2 : r % n = 1 % n) {P : MvPolynomial σ AlgebraicClosureCarrier} {γ : σ →₀ ℕ} (hγ : γ ∈ P.support) (a : (A * ∏ j, h j) ^ n ∈ G)
    (b : (A * ∏ j, h j) ^ r * MvPolynomial.aeval h P / (∏ i, h i ^ (γ i + 1)) * evalInProof Δ h ∈ H) : A * evalInProof Δ h ∈ N := by
  have h0 : ∀ i, h i ≠ 0 := fun i e => z (Matrix.det_eq_zero_of_column_eq_zero i fun a => (congrArg (Δ a) e).trans (map_zero _))
  obtain ⟨c, c1, b⟩ : ∃ c : (σ →₀ ℕ) → AlgebraicClosureCarrier, c γ = 1 ∧ (A * ∏ j, h j) ^ r * (∑ α ∈ P.support, algebraMap AlgebraicClosureCarrier S (c α) * ∏ i, h i ^ α i) *
      (∏ i, (h i)⁻¹ ^ (γ i + 1)) * evalInProof Δ h ∈ H := by
    refine ⟨fun α => (P.coeff γ)⁻¹ * P.coeff α, inv_mul_cancel₀ (MvPolynomial.mem_support_iff.1 hγ), ?_⟩
    convert H.smul_mem (P.coeff γ)⁻¹ b using 1
    simp only [map_mul, mul_assoc (algebraMap AlgebraicClosureCarrier S _), ← Finset.mul_sum, inv_pow, Finset.prod_inv_distrib]
    rw [Algebra.smul_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    ring
  have : subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier := coeffIffRange (fg_top_iff.2 inferInstance)
  obtain ⟨k1Impl, -, k2Impl, k3⟩ := UniformBoundedness.RelativeReductionModP.evalEqPow W red AlgebraicClosureCarrier S
  have e0 : ∃ᶠ p in filterInProof, p.Prime ∧ p ≡ 1 [MOD n] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one n0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in filterInProof, r ≤ p ∧ P.totalDegree < p := mem_inf_of_left ((eventually_ge_atTop _).and (eventually_gt_atTop _))
  obtain ⟨p, ⟨pp, p1⟩, ⟨⟨l, l'⟩, ⟨o⟩, _, _⟩, ⟨q1Impl, q2Impl⟩, ⟨q3Impl, q4Impl⟩, ⟨m1, prodEqMul, maxLeMaxRightMap⟩, modelInProof, sizeInProof⟩ := (e0.and_eventually ((e1.and k1Impl).and (((k2Impl {A * evalInProof Δ h} (finite_singleton _)).and
    (k3 _ N (fg_span_singleton (A * evalInProof Δ h)) fN).1).and ((((UniformBoundedness.RelativeReductionModP.indFinBasis W red S S).2 σ w Δ ⟨f.dual, f.tb.1, (finiteDimensionalAdjoin f).1, (finiteDimensionalAdjoin f).2⟩).and valuationLtOne).and
      (((red.mem S A).and ((eventually_all.2 fun j => red.mem S (h j)).and (red.mem S (evalInProof Δ h)⁻¹))).and
        ((eventually_all.2 fun j => red.mem S (h j)⁻¹).and ((eventually_all_finset P.support).2 fun α _ => red.mem S (algebraMap AlgebraicClosureCarrier S (c α))))))))).exists
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l).1 (Nat.ModEq.trans finrankIdentity_2 p1.symm)
  replace hj : p = n * j + r := by omega
  obtain ⟨D, fr, d⟩ := q3Impl
  obtain ⟨C, cc⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra _ _ _ σ _ D pp fr
  have J : mvPowerSeries (comapInProof_2 _) (evalInProof Δ h) (arithmeticEqMvPolynomial D (submoduleInProof_2 (W S p) ∘ h)) := mvPowerSeries.det fun a b => (residueIffSub (d a _ (prodEqMul b)).1).imp fun _ q => q.trans (d a _ (prodEqMul b)).2.symm
  have T : mvPowerSeries (comapInProof_2 _) (∏ i, h i) (∏ i, (submoduleInProof_2 (W S p) ∘ h) i) := mvPowerSeries.inlMemInr fun i => residueIffSub (prodEqMul i)
  have I : mvPowerSeries (comapInProof_2 _) (∏ i, (h i)⁻¹ ^ (γ i + 1)) (∏ i, submoduleInProof_2 (W S p) (h i)⁻¹ ^ (γ i + 1)) := mvPowerSeries.inlMemInr fun i => (residueIffSub (modelInProof i)).pow _
  have Y : mvPowerSeries (comapInProof_2 (W S p)) (∑ α ∈ P.support, algebraMap AlgebraicClosureCarrier S (c α) * ∏ i, h i ^ α i)
      (∑ α ∈ P.support, algebraMap (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) _ (submoduleInProof_2 (W AlgebraicClosureCarrier p) (c α)) * ∏ i, (submoduleInProof_2 (W S p) ∘ h) i ^ α i) := by
    rw [← Finset.sum_attach, ← Finset.sum_attach P.support]
    exact Finset.sum_hom_rel (r := mvPowerSeries (comapInProof_2 (W S p))) ⟨zero_mem _, map_zero _⟩ fun α _ _ => mvPowerSeries.add
      (mvPowerSeries.mul ((residueIffSub (sizeInProof _ α.2)).imp fun _ q => q.trans (o.boundedDegreeRename_2.2 _).symm) (mvPowerSeries.inlMemInr fun i => (residueIffSub (prodEqMul i)).pow _))
  have LamAlgebraicNumbersCondition := J.mul (residueIffSub maxLeMaxRightMap)
  rw [mul_inv_cancel₀ z] at LamAlgebraicNumbersCondition
  obtain ⟨C', c', e⟩ := UniformBoundedness.ReductionModP.differentiableAtEqToP _ _ _ σ _ D pp fr C _ cc (left_ne_zero_of_mul_eq_one (LamAlgebraicNumbersCondition.2.symm.trans (map_one _)))
  have boundedDegreeRename_2 : ∀ (X : Submodule AlgebraicClosureCarrier S) a b, a ∈ X → mvPowerSeries (comapInProof_2 _) a b → b ∈ grpOver (W AlgebraicClosureCarrier p) (W S p) X := fun X a b m q => subset_span ⟨a, m, rangeInclusionGen q⟩
  have x := q4Impl C cc j _ (Finset.mem_singleton_self _) hj _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (boundedDegreeRename_2 _ _ _ a (((residueIffSub m1).mul T).pow n)) j)
    (boundedDegreeRename_2 _ _ _ b ((((((residueIffSub m1).mul T).pow r).mul Y).mul I).mul J)))
  have := Fact.mk pp
  have y := mono (k := ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (fun c => surjective_frobenius _ p c) c'.lin c'.mon pp.pos (u' := fun i => submoduleInProof_2 (W S p) (h i)⁻¹) (fun i => by
      have := (residueIffSub (prodEqMul i)).mul (residueIffSub (modelInProof i))
      rw [mul_inv_cancel₀ (h0 i)] at this
      exact this.2.symm.trans (map_one _)) (fun α => submoduleInProof_2 (W AlgebraicClosureCarrier p) (c α)) hγ ((congrArg _ c1).trans (rangeInclusionGen mvPowerSeries.ackMembership))
    fun α hα i => ((MvPolynomial.monomial_le_degreeOf i hα).trans (MvPolynomial.degreeOf_le_totalDegree _ _)).trans_lt l'
  rw [show ∀ a T Y I J : ValuationSubringOverCondition (W S p), ((a * T) ^ n) ^ j * ((a * T) ^ r * Y * I * J) = a ^ (n * j + r) * (T ^ (n * j + r) * Y * I) * J from fun _ _ _ _ _ => by ring,
    ← hj, e, c'.lin, y, mul_one, ← rangeInclusionGen ((residueIffSub m1).mul J)] at x
  exact q2Impl.2.2 (q1Impl.1.trans_le (span_mono (image_singleton.trans_subset (singleton_subset_iff.2 (image_mono u x))))) (mem_span_singleton_self _)

theorem genMapSumEq {S σ σ' : Type} [Field S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {p : ℕ} {u : σ → S} {C : S →+ S}
    (c : GenLinMonPerfectFieldData p u C) : GenLinMonPerfectFieldData p (u ∘ ε) C := ⟨fun g => genEqAdjoin ε (c.gen g), c.lin, mvPolynomialIdentity_25 ε c.mon⟩
theorem valuationCondition_30 {W : Wf AlgebraicClosureCarrier} {S σ σ' : Type} [Field S] [Algebra AlgebraicClosureCarrier S] [subringPadicAlgCl AlgebraicClosureCarrier S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (ε : σ' ≃ σ) {w : σ → S}
    {n : ℕ} {G : Submodule AlgebraicClosureCarrier S} {I : Finset ℕ} {H : ℕ → Submodule AlgebraicClosureCarrier S} {U : Set S} (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W (w ∘ ε) n G I H U) : UniformBoundedness.RelativeReductionModP.ValuationCondition W w n G I H U := by
  refine Eventually.mono valuationLtOne ?_
  intro p h _ C c
  exact h C (genMapSumEq (u := submoduleInProof_2 (W S p) ∘ w) ε c)

theorem injectiveIdentityFinrankIdentity (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (lim : UniformBounds.SubringCharZeroCondition_2) (hres : UniformBounds.MvPolynomialExpCondition) : ValuationSubringSurjectiveCondition_3 := by
  intro L S σ σ' _ _ _ _ _ _ _ _ O φ i ε u E w Δ injectiveIdentity lo cs f natDegreeBound un hw f' v P A n r g η z n0 finrankIdentity_2 γ hγ hg hη
  obtain ⟨W, red⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  have := coeffIffRange f.fg
  have := coeffIffRange f'.fg
  obtain ⟨M, ptsImage, valuationLtOne, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, valuationSubringInProof_7, -⟩ := uniformBounds AlgebraicClosureCarrier L f.fg σ O u i natDegreeBound
  have overSpec_2 : ∀ a b, a * b ∈ O → ∀ b' ∈ span AlgebraicClosureCarrier {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have spanInProof_21 : ∀ m ∈ M, u i * m ∈ O := fun m q => valuationEqOne_2 uniformBounds_2 f d natDegreeBound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', aevalEqSpan ⟨u, valuationSubringInProof_7, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := evalDistinct cs ptsImage spanInProof_21
  have relativeInequalityAtValuation := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M natDegreeBound un injectiveIdentity lo cs hw ptsImage
      (fun b q => one_mul b ▸ overSpec_2 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (overSpec_2 _ _ hη.1 a p) (spanInProof_21 a' p')) valuationLtOne
  obtain ⟨m, q, e⟩ := (hN _).1 (evalMemN (A := A) (h := v) (U := integrableGtNorm φ ((u i * ·) '' M)) (G := span AlgebraicClosureCarrier (integrableGtNorm φ (span AlgebraicClosureCarrier {g} : Submodule AlgebraicClosureCarrier L)))
    (H := span AlgebraicClosureCarrier (integrableGtNorm φ ((u i * ·) '' (span AlgebraicClosureCarrier {η} : Submodule AlgebraicClosureCarrier L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, spanInProof_21 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (valuationCondition_30 ε relativeInequalityAtValuation) z n0 finrankIdentity_2 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  exact ⟨m, e, fun U logDetGt a β hValuePos_27 x y => l U logDetGt a β hValuePos_27 (.inr ⟨aevalEqSpan x logDetGt.2, aevalEqSpan y logDetGt.2⟩) m q⟩

theorem maxLeRange (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (rel : UniformBounds.MvPolynomialCardCondition) (log : UniformBounds.EncArrCondition) (lim : UniformBounds.SubringCharZeroCondition_2) (hres : UniformBounds.MvPolynomialExpCondition) : UniformBounds.RangeAlgebraMapCondition :=
  uniformBounds_111 vEqZero uniformBounds_2 rel log (injectiveIdentityFinrankIdentity uniformBounds uniformBounds_2 lim hres)
end UniformBounds.MonLinTheory
