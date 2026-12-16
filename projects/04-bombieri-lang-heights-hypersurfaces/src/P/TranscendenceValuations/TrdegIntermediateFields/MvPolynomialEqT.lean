import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.ResidueMaps.SubringEvalCondition
import P.TranscendenceValuations.ResidueMaps.MdFgSpanSingleton
import P.TranscendenceValuations.ResidueMaps.Comap
set_option autoImplicit false

namespace UniformPoints.AddModLeftLinTheory.C
open IntermediateField Set Submodule Filter UniformBounds
open UniformBounds.ValuationSurjectivePosIffTheory.MatrixTranslateIsSymmPhaseCases (mvPowerSeries valuationEqOne_2 evalDistinct aevalEqSpan)
open UniformBounds.CoeffSuccCCurryUncurryTheory (coeffIffRange finrankIdentity nz submoduleInProof_8 grpOverBound_4)
open UniformBoundedness.ReductionModP (filterInProof submoduleInProof_2 grpOver subringMvPolynomial_3)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleEqZero_10 submoduleEqZero submoduleEqW submoduleIdentity_6 submoduleIdentity_22 submoduleIff_13)
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)

theorem grpOverBound_18 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [subringMvPolynomial_3 W W'] (U U' : Submodule K K') :
    grpOver W W' U * grpOver W W' U' ≤ grpOver W W' (U * U') := mul_le.2 fun _ a _ b => by
  obtain ⟨g, m, w, rfl⟩ := submoduleIff_13.1 a
  obtain ⟨g', m', w', rfl⟩ := submoduleIff_13.1 b
  rw [← submoduleIdentity_6 w w']
  exact submoduleInProof_8 (Submodule.mul_mem_mul m m')
theorem grpOverBound_9 {K K' : Type} [Field K] [Field K'] [Algebra K K'] (W : ValuationSubring K) (W' : ValuationSubring K') [subringMvPolynomial_3 W W'] (U : Submodule K K') (n : ℕ) :
    grpOver W W' U ^ n ≤ grpOver W W' (U ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_le, ← submoduleEqW (W := W')]
    exact submoduleInProof_8 (Submodule.one_le.1 le_rfl)
  | succ n q =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' q le_rfl).trans (grpOverBound_18 W W' _ _)
theorem submoduleEqC {W : Wf AlgebraicClosureCarrier} (red : KillingFormToSubmoduleCondition W) {S : Type} [Field S] [Algebra AlgebraicClosureCarrier S] [subringPadicAlgCl AlgebraicClosureCarrier S] {N : Submodule AlgebraicClosureCarrier S} (fN : N.FG) (T : Finset S) :
    ∀ᶠ p in filterInProof, ∀ c ≠ 0, c ∈ submoduleInProof_2 (W S p) '' N → (∀ y ∈ T, submoduleInProof_2 (W S p) y * c ∈ submoduleInProof_2 (W S p) '' N) → ∃ h ∈ N, (∀ y ∈ T, y * h ∈ N) ∧ submoduleInProof_2 (W S p) h = c := by
  classical
  have : subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier := coeffIffRange (fg_top_iff.2 inferInstance)
  obtain ⟨P, hP⟩ := continuousLinearMapProj N
  induction T using Finset.induction_on with
  | empty => exact .of_forall fun p c _ ⟨h, m, e⟩ _ => ⟨h, m, fun _ n => (Finset.notMem_empty _ n).elim, e⟩
  | insert y T _ ih =>
    obtain ⟨U, fU, hU⟩ := intermediateFieldGt fN T
    filter_upwards [ih, UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv.natDegreeNeEval red fU (P ∘ₗ LinearMap.mulLeft AlgebraicClosureCarrier y), UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv.natDegreeNeEval red ((fN.map (LinearMap.mulLeft AlgebraicClosureCarrier y)).sup fN) P, red.mem S y] with p a b d my c c0 m k
    obtain ⟨h, h1, h2, rfl⟩ := a c c0 m fun y' q => k y' (Finset.mem_insert_of_mem q)
    have w : h ∈ W S p := by_contra fun n => c0 (submoduleEqZero_10 n)
    obtain ⟨n, n1, n2Impl, toNNRealSubmodule⟩ : ∃ n ∈ N, n ∈ W S p ∧ submoduleInProof_2 (W S p) n = submoduleInProof_2 (W S p) y * submoduleInProof_2 (W S p) h := by
      obtain ⟨n, n1, toNNRealSubmodule⟩ := k y (Finset.mem_insert_self _ _)
      by_cases o : n ∈ W S p
      · exact ⟨n, n1, o, toNNRealSubmodule⟩
      · exact ⟨0, zero_mem _, zero_mem _, submoduleEqZero.trans ((submoduleEqZero_10 o).symm.trans toNNRealSubmodule)⟩
    have z := (d (y * h - n) (sub_mem (mem_sup_left ⟨h, h1, rfl⟩) (mem_sup_right n1)) (sub_mem (mul_mem my w) n2Impl)).2 (by rw [submoduleIdentity_22 (mul_mem my w) n2Impl, submoduleIdentity_6 my w, toNNRealSubmodule, sub_self])
    rw [map_sub, (hP n).2 n1, sub_zero] at z
    obtain ⟨h', u, z', e⟩ := (b h ((hU h).2 ⟨h1, h2⟩) w).1.2 z
    exact ⟨h', ((hU _).1 u).1, (Finset.forall_mem_insert _ _ _).2 ⟨(hP _).1 z', ((hU _).1 u).2⟩, e⟩

theorem hMemMul {W : Wf AlgebraicClosureCarrier} (red : KillingFormToSubmoduleCondition W) {S σ ι τ : Type} [Field S] [Algebra AlgebraicClosureCarrier S] [subringPadicAlgCl AlgebraicClosureCarrier S] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    {w : σ → S} {Δ : σ → Derivation AlgebraicClosureCarrier S S} (f : subringInProof_4 w Δ) {t : ι → S} {z : τ → S} {Δ' : ι ⊕ τ → Derivation AlgebraicClosureCarrier S S} (f' : subringInProof_4 (Sum.elim t z) Δ') {s : ℕ} (s0 : 0 < s)
    {G H N : Submodule AlgebraicClosureCarrier S} {U : Set S} (fN : N.FG) (u : U ⊆ N) (valuationLtOne : UniformBoundedness.RelativeReductionModP.ValuationCondition W w s G {s + 1} (fun _ => H) U) {q y : S} (q0 : q ≠ 0) (y0Impl : y ≠ 0) (my : y ∈ H)
    (le : span AlgebraicClosureCarrier {q} * (span AlgebraicClosureCarrier (insert 1 (range t)) ^ (card ι * (2 * s)) * span AlgebraicClosureCarrier (insert 1 (range z)) ^ ((card τ + 2) * s)) ≤ G) : ∃ h ≠ 0, h ∈ N ∧ ∀ j, z j * h ∈ N := by
  classical
  have : subringPadicAlgCl AlgebraicClosureCarrier AlgebraicClosureCarrier := coeffIffRange (fg_top_iff.2 inferInstance)
  have e0 : ∃ᶠ p in filterInProof, p.Prime ∧ p ≡ 1 [MOD s] := frequently_inf_principal.2 ((Nat.frequently_atTop_modEq_one s0.ne').mono fun _ a => ⟨a.1, a⟩)
  have e1 : ∀ᶠ p in filterInProof, (card τ + 2) * (s + 1) ≤ p := mem_inf_of_left (eventually_ge_atTop _)
  obtain ⟨p, ⟨pp, p1⟩, l, ⟨⟨o⟩, _, _⟩, q1Impl, q2Impl, q3Impl, n1, n2Impl, q4Impl⟩ := (e0.and_eventually (e1.and ((evalEqPow W red AlgebraicClosureCarrier S).1.and (((indFinBasis W red S S).2 σ w Δ (finrankIdentity f)).and
    (((indFinBasis W red S S).2 _ _ Δ' (finrankIdentity f')).and (Eventually.and valuationLtOne ((nz red q0).and ((nz red y0Impl).and (submoduleEqC red fN (Finset.univ.image z)))))))))).exists
  have l' : s + 1 ≤ p := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans l
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' l').1 (Nat.ModEq.trans (Nat.add_mod_left s 1) p1.symm)
  replace hj : p = s * j + (s + 1) := by omega
  obtain ⟨D, r, -⟩ := q1Impl
  obtain ⟨D', r', -⟩ := q2Impl
  obtain ⟨C, c⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra _ _ _ σ _ D pp r
  obtain ⟨C', c'⟩ := UniformBoundedness.ReductionModP.charPOfInjectiveAlgebraMapAlgebra _ _ _ _ _ D' pp r'
  have oneMemPow : ∀ A : Set S, 1 ∈ grpOver (W AlgebraicClosureCarrier p) (W S p) (span AlgebraicClosureCarrier (insert 1 A)) := fun A => by
    rw [← submoduleEqW (W := W S p)]
    exact submoduleInProof_8 (subset_span (mem_insert _ _))
  obtain ⟨a, a0, a1, a2⟩ := aevalIff_3 C (submoduleInProof_2 (W S p) ∘ Sum.elim t z) c'.gen c.lin ((c.mon fun _ => ⟨p - 1, Nat.sub_lt pp.pos one_pos⟩).trans (if_pos fun _ => Nat.sub_add_cancel pp.one_le))
    (oneMemPow (range t)) (fun i => submoduleInProof_8 (subset_span (.inr ⟨i, rfl⟩))) (oneMemPow (range z)) (fun i => submoduleInProof_8 (subset_span (.inr ⟨i, rfl⟩))) n1 n2Impl (submoduleInProof_8 (mem_span_singleton_self q)) (submoduleInProof_8 my)
    (((mul_le_mul' le_rfl ((mul_le_mul' (grpOverBound_9 _ _ _ _) (grpOverBound_9 _ _ _ _)).trans (grpOverBound_18 _ _ _ _))).trans (grpOverBound_18 _ _ _ _)).trans (grpOverBound_4 _ _ le)) hj l (q3Impl C c j _ (Finset.mem_singleton_self _) hj)
  obtain ⟨h, h1, h2, rfl⟩ := q4Impl a a0 (image_mono u a1) fun y m => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 m
    exact image_mono u (a2 i)
  exact ⟨h, fun e => a0 (e ▸ submoduleEqZero), h1, fun j => h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩

theorem redPtsImage (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (lim : UniformBounds.SubringCharZeroCondition_2) (hres : UniformBounds.MvPolynomialExpCondition) : SubringEvalCondition_2 := by
  intro L S σ ι τ _ _ _ _ _ _ _ _ O φ i u E w t z s G η q y injectiveIdentity lo cs f natDegreeBound un hw elimInProof_5 s0 subgroupInProof_16 toSubringInProof_2 q0 y0Impl hη hG
  classical
  obtain ⟨W, red⟩ := UniformBoundedness.RelativeReductionModP.isIntegralIdeal (k := AlgebraicClosureCarrier)
  obtain ⟨d, valuationSubringInProof_7, -, -, -, k⟩ := uniformBounds AlgebraicClosureCarrier L f.fg σ O u i natDegreeBound
  obtain ⟨dualInProof_2, logMax_2⟩ := k S φ w injectiveIdentity lo cs hw
  have := coeffIffRange f.fg
  have := coeffIffRange dualInProof_2
  obtain ⟨Δ, f₁, -⟩ := (vEqZero AlgebraicClosureCarrier S dualInProof_2 _ w logMax_2).1
  obtain ⟨Δ', f₂, -⟩ := (vEqZero AlgebraicClosureCarrier S dualInProof_2 _ _ elimInProof_5).1
  obtain ⟨M, ptsImage, valuationLtOne, -, l⟩ := lim W red L σ u s (s + 1) _ _ s0 subgroupInProof_16 (fg_span_singleton η) E f
  have spanInProof_21 : ∀ m ∈ M, u i * m ∈ O := fun m q => valuationEqOne_2 uniformBounds_2 f d natDegreeBound un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) s0.ne', fun g a => mvPolynomialEqZero_2.2 ((O.valuation_le_one_iff g).2 (toSubringInProof_2 g a))⟩) m q)
  obtain ⟨N, fN, hN⟩ := evalDistinct cs ptsImage spanInProof_21
  have relativeInequalityAtValuation := hres W red L σ u s (s + 1) _ _ s0 subgroupInProof_16 (fg_span_singleton η) S O i φ w M natDegreeBound un injectiveIdentity lo cs hw ptsImage toSubringInProof_2 (fun b q => by
    obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
    rw [mul_add, mul_smul_comm, Algebra.smul_def]
    exact add_mem (mul_mem (d.2 c) hη.1) (spanInProof_21 a' p')) valuationLtOne
  obtain ⟨h, h0, h1, h2⟩ := hMemMul red f₁ f₂ s0 fN (U := integrableGtNorm φ ((u i * ·) '' M)) (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, spanInProof_21 m q, (congrArg φ (Subtype.ext e)).trans e'⟩) relativeInequalityAtValuation q0 y0Impl
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩) (mul_le.2 fun a p x m => by
      obtain ⟨c, rfl⟩ := mem_span_singleton.1 p
      obtain ⟨g, b, e⟩ := hG x m
      rw [smul_mul_assoc]
      exact smul_mem _ c (subset_span ⟨⟨g, e.1⟩, b, e.2⟩))
  refine ⟨h, h0, fun p mp => ?_⟩
  obtain ⟨m, a, e⟩ := (hN (h * p)).1 (by
    rcases mp with rfl | ⟨j, rfl⟩
    · rwa [mul_one]
    · rw [mul_comm]
      exact h2 j)
  exact ⟨m, e, fun U logDetGt n β hValuePos_27 x y => l U logDetGt n β hValuePos_27 (.inr ⟨x, aevalEqSpan y logDetGt.2⟩) m a⟩

theorem mvPolynomialEqT (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (rel : UniformBounds.MvPolynomialCardCondition) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (lim : UniformBounds.SubringCharZeroCondition_2) (hres : UniformBounds.MvPolynomialExpCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) : UniformPoints.C.CardAlgOfSizeCondition := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ injectiveIdentity lo cs f natDegreeBound un hvImpl f' μ z g c a w m m0 fkImpl valueNeZero_2 μ1 elimInProof_5 g0Impl c0 hw hc
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap AlgebraicClosureCarrier k).injective
  have e : ∀ x b, b ∈ UniformPoints.C.submoduleInProof_2 φ (u i) E μ x ↔ matrixInProof_24 φ (u i) E μ x b := fun x b =>
    ⟨fun ⟨a, ⟨g, p, q⟩, r⟩ => ⟨g, (((uniformPoints_9 k L f.fg σ u E f).1 μ x).1 g).1 p, (show u i ^ x * g = a from q).symm ▸ a.2, (congrArg φ (Subtype.ext q)).trans r⟩,
      fun ⟨g, p, q⟩ => ⟨⟨_, q.1⟩, ⟨g, (((uniformPoints_9 k L f.fg σ u E f).1 μ x).1 g).2 p, rfl⟩, q.2⟩⟩
  simp only [e] at hw hc ⊢
  exact insertMembership_2 vEqZero rel uniformBounds_4 (redPtsImage vEqZero uniformBounds uniformBounds_2 lim hres) ε injectiveIdentity lo cs f un hvImpl f'.tb m0 fkImpl valueNeZero_2 μ1 elimInProof_5 g0Impl c0 hw hc
end UniformPoints.AddModLeftLinTheory.C
