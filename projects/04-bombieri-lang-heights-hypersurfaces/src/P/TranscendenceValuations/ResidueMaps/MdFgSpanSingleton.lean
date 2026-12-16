import P.TranscendenceValuations.ResidueMaps.SubmoduleConditionUniformBounds
import P.TranscendenceValuations.ResidueMaps.TransitionMap
import P.TranscendenceValuations.ResidueMaps.Image2MulLinearIndependentOption
import P.TranscendenceValuations.ResidueMaps.IndFinBasis
import P.TranscendenceValuations.ResidueMaps.RatSec

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CoeffSuccCCurryUncurryTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (comapInProof_2 submoduleEqIsLocalRing submoduleEqResidue submoduleEqZero submoduleEqW submoduleIdentity_6 submoduleIdentity_13 submoduleIdentity_18 submoduleIdentity_14 submoduleIffToR submoduleEqAlgebraMap algebraMapIff_17)
open DynamicalSetting (AlgebraicClosureCarrier)
theorem coeffIffRange {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (h : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier K) : subringPadicAlgCl AlgebraicClosureCarrier K :=
  { zeroLocusGt AlgebraicClosureCarrier K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem finrankIdentity {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : subringInProof_4 z D) : frameInProof z D :=
  ⟨h.dual, h.tb.1, h.fin, h.totalDegreeEqAeval_2⟩
theorem leadBound {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {p : ℕ} {y : κ → R} {C : R →+ R} {Θ carrierInProof F : Submodule Ω R} (h : TotalDegreeCondition_2 p y C Θ F)
    (l : Θ ≤ carrierInProof) : TotalDegreeCondition_2 p y C carrierInProof F := fun a m => (h a m).imp fun _ q => ⟨l q.1, q.2⟩
section
variable {K K' : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'}
theorem submoduleEqMatrix {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n K) (h : ∀ i j, A i j ∈ W) : submoduleInProof_2 W A.det = (A.map (submoduleInProof_2 W)).det := by
  let B : Matrix n n W := .of fun i j => ⟨A i j, h i j⟩
  have e : A.det = (B.det : K) := (W.subtype.map_det B).symm
  rw [e, submoduleEqResidue, (comapInProof_2 W).map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => (submoduleEqIsLocalRing (h i j)).symm)
theorem submoduleEqPderivDivisibility {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → ValuationSubringOverCondition W → ValuationSubringOverCondition W} (h : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (submoduleInProof_2 W a) = submoduleInProof_2 W (D i a))
    {f : Option κ → K} (m : ∀ b, f b ∈ W) : submoduleInProof_2 W (pderivDivisibility D f) = pderivDivisibility D' (submoduleInProof_2 W ∘ f) := by
  rw [pderivDivisibility, pderivDivisibility, submoduleEqMatrix]
  · refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with _ | a
    · rfl
    · exact (h a _ (m b)).2.symm
  · rintro (_ | a) b
    · exact m b
    · exact (h a _ (m b)).1
variable [Algebra K K'] [subringMvPolynomial_3 W W'] {U U' : Submodule K K'}
theorem submoduleInProof_8 {g : K'} (h : g ∈ U) : submoduleInProof_2 W' g ∈ grpOver W W' U := subset_span (mem_image_of_mem _ h)
variable (W W') in
theorem grpOverBound_4 (h : U ≤ U') : grpOver W W' U ≤ grpOver W W' U' := span_mono (image_mono h)
theorem polynomialIdentity {σ : Type} (P : MvPolynomial σ K) (h : ∀ s, P.coeff s ∈ W) {x : σ → K'} (m : ∀ i, x i ∈ W') :
    ∃ Q : MvPolynomial σ (ValuationSubringOverCondition W), (∀ s, Q.coeff s = submoduleInProof_2 W (P.coeff s)) ∧ MvPolynomial.aeval (submoduleInProof_2 W' ∘ x) Q = submoduleInProof_2 W' (MvPolynomial.aeval x P) := by
  classical
  refine ⟨∑ s ∈ P.support, MvPolynomial.monomial s (submoduleInProof_2 W (P.coeff s)), fun s => ?_, ?_⟩
  · simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with e
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 e, submoduleEqZero]
  · conv_rhs => rw [P.as_sum]
    have q : ∀ s : σ →₀ ℕ, (s.prod fun i k => x i ^ k) ∈ W' := fun s => prod_mem fun i _ => pow_mem (m i) _
    have r : ∀ s, algebraMap K K' (P.coeff s) ∈ W' := fun s => algebraMapIff_17.2 (h s)
    simp only [map_sum, MvPolynomial.aeval_monomial]
    rw [submoduleIdentity_18 _ fun s => mul_mem (r s) (q s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [submoduleIdentity_6 (r s) (q s), submoduleEqAlgebraMap (W := W), Finsupp.prod, Finsupp.prod, submoduleIdentity_14 _ fun i => pow_mem (m i) _]
    exact congrArg _ (Finset.prod_congr rfl fun i _ => (submoduleIdentity_13 (m i) _).symm)
end
section
variable {W : Wf AlgebraicClosureCarrier} (hW : KillingFormToSubmoduleCondition W) {K K' ι : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [subringPadicAlgCl AlgebraicClosureCarrier K]
include hW
theorem nz {a : K} (h : a ≠ 0) : ∀ᶠ p in filterInProof, submoduleInProof_2 (W K p) a ≠ 0 := by
  filter_upwards [hW.mem K a, hW.mem K a⁻¹] with p m m' e
  exact ((submoduleIffToR m).1 e).elim h fun n => n m'
variable [Field K'] [Algebra AlgebraicClosureCarrier K'] [subringPadicAlgCl AlgebraicClosureCarrier K'] [Algebra K K'] [IsScalarTower AlgebraicClosureCarrier K K']
variable (K) in
theorem b2Impl (a : K') : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (span K {a}) = span _ {submoduleInProof_2 (W K' p) a} := by
  filter_upwards [(evalEqPow W hW K K').2.2.1 {a} (finite_singleton a)] with p h _
  rw [h.1, image_singleton]
variable [Finite ι]
variable (K) in
theorem b0Impl (x : ι → K') (j : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], grpOver (W K p) (W K' p) (aevalIdentity_2 K x ^ j) = aevalIdentity_2 _ (submoduleInProof_2 (W K' p) ∘ x) ^ j := by
  filter_upwards [UniformBoundedness.RelativeReductionModP.inlInr_2.grpOverEqSpan_2 evalEqPow hW K (finite_range x) j] with p a _
  rw [aevalIdentity_2, aevalIdentity_2, range_comp, a]
theorem b1Impl {U : Submodule K K'} (f : U.FG) (x : ι → K') (j : ℕ) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)],
    grpOver (W K p) (W K' p) (U * aevalIdentity_2 K x ^ j) = grpOver (W K p) (W K' p) U * aevalIdentity_2 _ (submoduleInProof_2 (W K' p) ∘ x) ^ j := by
  filter_upwards [b0Impl hW K x j, ((evalEqPow W hW K K').2.2.2 _ _ f ((aevalIdentity_58 x).pow j)).1] with p a b _
  rw [b.1, a]
theorem mNePolynomial {σ : Type} (x : ι → K') (I : σ → ι) {d d' : K'} {l n : ℕ} {P : MvPolynomial σ K} (m : d' ∈ aevalIdentity_2 K x ^ l) (P0 : P ≠ 0) (hP : P.IsHomogeneous n)
    (e : d * d' = MvPolynomial.aeval (x ∘ I) P) : ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], n < p ∧ ∃ d' ∈ aevalIdentity_2 (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) ∘ x) ^ l,
      ∃ P ≠ (0 : MvPolynomial σ (ValuationSubringOverCondition (W K p))), P.IsHomogeneous n ∧ submoduleInProof_2 (W K' p) d * d' = MvPolynomial.aeval ((submoduleInProof_2 (W K' p) ∘ x) ∘ I) P := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 P0
  filter_upwards [(eventually_gt_atTop n).filter_mono (inf_le_left : filterInProof ≤ atTop), b0Impl hW K x l, nz hW hs,
    (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s), eventually_all.2 fun i => hW.mem K' (x i), hW.mem K' d, hW.mem K' d'] with p a b c f g m1 prodEqMul _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, q1Impl, q2Impl⟩ := polynomialIdentity (W' := W K' p) P f' (x := x ∘ I) fun i => g _
  refine ⟨a, submoduleInProof_2 _ d', ?_, Q, MvPolynomial.ne_zero_iff.2 ⟨s, fun z => c ((q1Impl s).symm.trans z)⟩, fun s h => hP fun z => h (by rw [q1Impl, z, submoduleEqZero]), ?_⟩
  · rw [← b]; exact submoduleInProof_8 m
  · rw [← submoduleIdentity_6 m1 prodEqMul, e, ← q2Impl]; rfl
end
theorem uniformBounds_9 (key : UniformBounds.hImageDisjoint) (key0Impl : UniformBounds.PderivDivisibilityAevalIdentity) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (rel : UniformBounds.MvPolynomialCardCondition) : UniformBounds.SubmoduleCardCondition_12 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D mvPowerSeriesPderiv ht hD _ _ W hW M x θ e N l K minpolyIdentity m hm d hd d0 hK
  have hR : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier R := IntermediateFieldCharZeroCondition.trans mvPowerSeriesPderiv hD.fg
  haveI := coeffIffRange mvPowerSeriesPderiv
  haveI := coeffIffRange hR
  obtain ⟨D₀, h₀⟩ := (vEqZero AlgebraicClosureCarrier Ω mvPowerSeriesPderiv τ t ht).1.exists
  obtain ⟨D', h'⟩ := (vEqZero AlgebraicClosureCarrier R hR (τ ⊕ κ) _ (isTranscendenceBasisElim ht hD.tb)).1.exists
  have eD : ∀ i a, D' (.inr i) a = D i a := (rel AlgebraicClosureCarrier Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have hI : ∀ I : Option κ → Fin M, ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W Ω p) (W R p)], submoduleInProof_2 (W R p) (pderivDivisibility (D ·) (x ∘ I)) ≠ 0 → ∃ l', m * l + l' < p ∧
      ∃ d' ∈ aevalIdentity_2 (ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) ∘ x) ^ l', ∃ P ≠ (0 : MvPolynomial (Option κ) (ValuationSubringOverCondition (W Ω p))), P.IsHomogeneous (m * l + l') ∧
        submoduleInProof_2 (W R p) d * d' = MvPolynomial.aeval ((submoduleInProof_2 (W R p) ∘ x) ∘ I) P := fun I => by
    by_cases z : pderivDivisibility (D ·) (x ∘ I) = 0
    · exact .of_forall fun p _ h => absurd (by rw [z, submoduleEqZero]) h
    · obtain ⟨l', d', a, P, b, c, f⟩ := key0Impl Ω R hD.fg κ y D hD M x (m * l) I z d hd d0
      filter_upwards [mNePolynomial hW x I a b c f] with p h _ _
      exact ⟨l', h⟩
  have fWImpl : (submoduleInProof_53 Ω (D ·) x).FG := aevalIdentity_58 _
  unfold subInProof_13 subringInProof_10
  filter_upwards [eventually_all.2 hI, (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, UniformBoundedness.RelativeReductionModP.inlInr_2.filterPrime, (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity h₀), (indFinBasis W hW R R).2 _ _ D' (finrankIdentity h'),
    (eventually_gt_atTop (m * (N + e * l + l + 1) + 1)).filter_mono (inf_le_left : filterInProof ≤ atTop), eventually_all.2 fun i => hW.mem R (x i), hW.mem R θ, hW.mem R d,
    nz hW minpolyIdentity.ne, (evalEqPow W hW Ω R).2.2.1 _ (finite_range x), b1Impl hW (fg_span_singleton (R := Ω) θ) x (N + e * (Fintype.card κ + 1) + 1), b2Impl hW Ω θ, b1Impl hW (fWImpl.pow e) x N,
    b0Impl hW Ω (fun I : Option κ → Fin M => pderivDivisibility (D ·) (x ∘ I)) e,
    b1Impl hW ((fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))).mul (fWImpl.pow 1)) x (Fintype.card κ + 2 - 1 * (Fintype.card κ + 1)),
    b1Impl hW (fg_span_singleton (R := Ω) (θ ^ (Fintype.card κ + 2))) (fun I : Option κ → Fin M => pderivDivisibility (D ·) (x ∘ I)) 1, b2Impl hW Ω (θ ^ (Fintype.card κ + 2))]
    with p hI oneMemPow powBoundInProof pp k1Impl k2Impl factorialBound valuationBound hMvPolynomialIsHomogeneous explicitBounds_10 valueNeZero_6 evalEqSuccAbove c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg dvdRflMk _ C j J hC hp hJImpl
  obtain ⟨⟨_⟩, _, _⟩ := oneMemPow
  obtain ⟨⟨_⟩, -⟩ := powBoundInProof
  obtain ⟨E₀, f₀, -⟩ := k1Impl
  obtain ⟨E, f, hE⟩ := k2Impl
  haveI : IsScalarTower (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := UniformBoundedness.RelativeReductionModP.inlInr_2.surjectiveSubmodule _ c
    rw [← submoduleEqAlgebraMap, ← submoduleEqAlgebraMap, ← submoduleEqAlgebraMap, ← IsScalarTower.algebraMap_apply]
  have ez : submoduleInProof_2 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) ∘ submoduleInProof_2 (W Ω p) ∘ t) (submoduleInProof_2 (W R p) ∘ y) := funext fun i => by
    rcases i with i | i
    · exact submoduleEqAlgebraMap _
    · rfl
  rw [ez] at f hC
  have vAddRingChar : ∀ I : Option κ → Fin M, submoduleInProof_2 (W R p) (pderivDivisibility (D ·) (x ∘ I)) = pderivDivisibility (E <| .inr ·) ((submoduleInProof_2 (W R p) ∘ x) ∘ I) := fun I =>
    submoduleEqPderivDivisibility (fun i a m => by have := hE (.inr i) a m; rw [eD] at this; exact this) fun b => valuationBound _
  have eW : aevalIdentity_2 (ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) ∘ fun I : Option κ → Fin M => pderivDivisibility (D ·) (x ∘ I)) = submoduleInProof_53 (ValuationSubringOverCondition (W Ω p)) (E <| .inr ·) (submoduleInProof_2 (W R p) ∘ x) := congrArg (aevalIdentity_2 _) (funext vAddRingChar)
  have md' : AlgebraicNumbersMatrixIntermediate (ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) ∘ y) (E <| .inr ·) (submoduleInProof_2 (W R p) ∘ x) (submoduleInProof_2 (W R p) θ) e N := by
    refine ⟨?_, ?_, valueNeZero_6, minpolyIdentity.pos, ?_⟩
    · have := image_mono (f := submoduleInProof_2 (W R p)) minpolyIdentity.mem
      rwa [image_insert_eq, submoduleEqW, ← range_comp, ← range_comp] at this
    · rw [range_comp]; exact evalEqSuccAbove.2 minpolyIdentity.top
    · have := grpOverBound_4 (W Ω p) (W R p) minpolyIdentity.cert
      rwa [c1, c2, c3Impl, submoduleInProof_53, ofNatCond, eW] at this
  have cardInProof_2 : grpOver (W Ω p) (W R p) (submoduleAddSubmonoid Ω (D ·) x θ (Fintype.card κ + 2) 1) = submoduleAddSubmonoid (ValuationSubringOverCondition (W Ω p)) (E <| .inr ·) (submoduleInProof_2 (W R p) ∘ x) (submoduleInProof_2 (W R p) θ) (Fintype.card κ + 2) 1 := by
    rw [submoduleAddSubmonoid, ofNatCond_2, submoduleInProof_53, dvdRflAlg, dvdRflMk, eW, submoduleIdentity_13 hMvPolynomialIsHomogeneous, submoduleAddSubmonoid]
  have hj : N + e * l + l + 1 < j := Nat.lt_of_mul_lt_mul_left (a := m) (by omega)
  have hJ' : J + e * l = e * (Fintype.card κ + 2) * j + 1 := by rw [hJImpl, hm, Nat.add_sub_cancel]
  have h1 : j ≤ (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (by omega)
  have h2 : j ≤ e * (Fintype.card κ + 2) * j := Nat.le_mul_of_pos_left j (Nat.mul_pos minpolyIdentity.pos (by omega))
  beta_reduce
  rw [cardInProof_2]
  refine leadBound (key p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M _ _ e N _ m l j J (submoduleInProof_2 _ d) md' rfl hm hp hJ' (by omega) (by omega) (by omega)
    fun I h => hI I (by rwa [vAddRingChar])) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  rw [← submoduleIdentity_13 hMvPolynomialIsHomogeneous, ← submoduleIdentity_6 (pow_mem hMvPolynomialIsHomogeneous _) explicitBounds_10]
  exact submoduleInProof_8 hK
end UniformBounds.CoeffSuccCCurryUncurryTheory
