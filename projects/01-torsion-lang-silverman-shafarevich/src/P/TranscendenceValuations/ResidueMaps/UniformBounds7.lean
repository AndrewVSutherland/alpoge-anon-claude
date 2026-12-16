import P.TranscendenceValuations.ResidueMaps.UniformBoundsCondition
import P.TranscendenceValuations.ResidueMaps.MdFgSpanSingleton

set_option autoImplicit false
noncomputable section
namespace UniformBounds.LtOfAddLtAddRightImageInsertEqTheory
open IntermediateField GT ValuationHeightToolkit Submodule Set Filter
open UniformBoundedness.ReductionModP (frameInProof GenLinMonPerfectFieldData filterInProof ValuationSubringOverCondition submoduleInProof_2 subringMvPolynomial_3 grpOver)
open UniformBoundedness.RelativeReductionModP (subringPadicAlgCl Wf KillingFormToSubmoduleCondition evalEqPow indFinBasis)
open UniformBoundedness.RelativeReductionModP.IntermediateFieldSubgroupEquiv (submoduleEqZero submoduleEqW submoduleIdentity_6 submoduleIdentity_13 submoduleIdentity_14 submoduleEqAlgebraMap)
open UniformBounds.CoeffSuccCCurryUncurryTheory (coeffIffRange finrankIdentity leadBound submoduleEqMatrix submoduleInProof_8 grpOverBound_4 polynomialIdentity nz b2Impl b0Impl b1Impl)
open DynamicalSetting (AlgebraicClosureCarrier)
section
variable {K : Type} [Field K] {W : ValuationSubring K}
theorem matrixZModEqOne {a : K} (m : a ∈ W) (m' : a⁻¹ ∈ W) : submoduleInProof_2 W a⁻¹ = (submoduleInProof_2 W a)⁻¹ := by
  by_cases z : a = 0
  · rw [z, inv_zero, submoduleEqZero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (by rw [← submoduleIdentity_6 m m', mul_inv_cancel₀ z, submoduleEqW])
theorem submoduleIdentity_55 {a b : K} (measureInProof_2 : a ∈ W) (m : b ∈ W) (m' : b⁻¹ ∈ W) : submoduleInProof_2 W (a / b) = submoduleInProof_2 W a / submoduleInProof_2 W b := by
  rw [div_eq_mul_inv, submoduleIdentity_6 measureInProof_2 m', matrixZModEqOne m m', div_eq_mul_inv]
theorem detMembership {a b : K} (measureInProof_2 : a ∈ W) (m' : b⁻¹ ∈ W) : a / b ∈ W := by
  rw [div_eq_mul_inv]; exact mul_mem measureInProof_2 m'
theorem submoduleIdentity_206 {κ : Type} [Fintype κ] [DecidableEq κ] {D : κ → K → K} {D' : κ → ValuationSubringOverCondition W → ValuationSubringOverCondition W}
    (hD : ∀ i, ∀ a ∈ W, D i a ∈ W ∧ D' i (submoduleInProof_2 W a) = submoduleInProof_2 W (D i a)) {l : ℕ} {e : Fin l → K} {h : κ → K} (toSubmoduleInProof_2 : ∀ j, e j ∈ W)
    (heightLeExp : ∀ c, h c ∈ W) (auxTerm : (∏ c, h c)⁻¹ ∈ W) (minpolyIdentity : (Matrix.of fun a c => D a (h c)).det ∈ W) (m : ℕ) :
    submoduleInProof_2 W ((∏ j, e j) * ((Matrix.of fun a c => D a (h c)).det / ∏ c, h c) ^ m) =
      (∏ j, submoduleInProof_2 W (e j)) * ((Matrix.of fun a c => D' a (submoduleInProof_2 W (h c))).det / ∏ c, submoduleInProof_2 W (h c)) ^ m := by
  have q := detMembership minpolyIdentity auxTerm
  have e1 : (Matrix.of fun a c => D a (h c)).map (submoduleInProof_2 W) = Matrix.of fun a c => D' a (submoduleInProof_2 W (h c)) :=
    Matrix.ext fun a c => (hD a _ (heightLeExp c)).2.symm
  rw [submoduleIdentity_6 (prod_mem fun j _ => toSubmoduleInProof_2 j) (pow_mem q m), submoduleIdentity_13 q, submoduleIdentity_55 minpolyIdentity (prod_mem fun c _ => heightLeExp c) auxTerm, submoduleIdentity_14 _ toSubmoduleInProof_2, submoduleIdentity_14 _ heightLeExp,
    submoduleEqMatrix (Matrix.of fun a c => D a (h c)) fun a c => (hD a _ (heightLeExp c)).1, e1]
end
theorem mvPolynomialLtSubmodule {W : Wf AlgebraicClosureCarrier} (hW : KillingFormToSubmoduleCondition W) {K K' ι σ : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [subringPadicAlgCl AlgebraicClosureCarrier K] [Field K'] [Algebra AlgebraicClosureCarrier K'] [subringPadicAlgCl AlgebraicClosureCarrier K']
    [Algebra K K'] [IsScalarTower AlgebraicClosureCarrier K K'] [Finite ι] [Fintype σ] (x : ι → K') (u : K') {l : ℕ} (e : Fin l → K') (h : σ → K') (d : K')
    {P : MvPolynomial σ K} {γ : σ →₀ ℕ} {A B n : ℕ} (hγ : γ ∈ P.support)
    (m : u ^ A * (∏ j, e j) ^ B * (MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a)) ∈ aevalIdentity_2 K x ^ A) :
    ∀ᶠ p in filterInProof, ∀ [subringMvPolynomial_3 (W K p) (W K' p)], ∃ Q : MvPolynomial σ (ValuationSubringOverCondition (W K p)), γ ∈ Q.support ∧ Q.totalDegree < p ∧
      submoduleInProof_2 (W K' p) u ^ A * (∏ j, submoduleInProof_2 (W K' p) (e j)) ^ B * (submoduleInProof_2 (W K' p) u ^ n * MvPolynomial.aeval (submoduleInProof_2 (W K' p) ∘ h) Q /
        (submoduleInProof_2 (W K' p) d * ∏ a, submoduleInProof_2 (W K' p) (h a) ^ γ a)) ∈ aevalIdentity_2 (ValuationSubringOverCondition (W K p)) (submoduleInProof_2 (W K' p) ∘ x) ^ A := by
  have eq : MvPolynomial.aeval h P / (d / u ^ n * ∏ a, h a ^ γ a) = u ^ n * MvPolynomial.aeval h P / (d * ∏ a, h a ^ γ a) := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  rw [eq] at m
  filter_upwards [(eventually_gt_atTop P.totalDegree).filter_mono (inf_le_left : filterInProof ≤ atTop), b0Impl hW K x A,
    nz hW (MvPolynomial.mem_support_iff.1 hγ), (eventually_all_finset P.support).2 fun s _ => hW.mem K (P.coeff s),
    eventually_all.2 fun i => hW.mem K' (h i), eventually_all.2 fun i => hW.mem K' (e i), hW.mem K' d, hW.mem K' u,
    hW.mem K' (MvPolynomial.aeval h P), hW.mem K' (d * ∏ a, h a ^ γ a)⁻¹] with p a b c f g toSubmoduleInProof_2 minpolyIdentity mu endInProof_4 auxTerm _
  have f' : ∀ s, P.coeff s ∈ W K p := fun s => by
    by_cases h : s ∈ P.support
    · exact f s h
    · rw [MvPolynomial.notMem_support_iff.1 h]; exact zero_mem _
  obtain ⟨Q, q1Impl, q2Impl⟩ := polynomialIdentity (W' := W K' p) P f' (x := h) g
  have sub : Q.support ⊆ P.support := fun s hs => MvPolynomial.mem_support_iff.2 fun z =>
    MvPolynomial.mem_support_iff.1 hs (by rw [q1Impl, z, submoduleEqZero])
  have dg : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (f := fun s : σ →₀ ℕ => s.sum fun _ e => e) sub
  refine ⟨Q, MvPolynomial.mem_support_iff.2 fun z => c ((q1Impl γ).symm.trans z), dg.trans_lt a, ?_⟩
  have matrixSumApply : ∏ j, e j ∈ W K' p := prod_mem fun j _ => toSubmoduleInProof_2 j
  have logInProof_21 : ∏ a, h a ^ γ a ∈ W K' p := prod_mem fun a _ => pow_mem (g a) _
  have logInProof_5 : submoduleInProof_2 (W K' p) (∏ a, h a ^ γ a) = ∏ a, submoduleInProof_2 (W K' p) (h a) ^ γ a := by
    rw [submoduleIdentity_14 _ fun a => pow_mem (g a) (γ a)]
    exact Finset.prod_congr rfl fun a _ => submoduleIdentity_13 (g a) _
  have := submoduleInProof_8 (W := W K p) (W' := W K' p) m
  rw [b, submoduleIdentity_6 (mul_mem (pow_mem mu A) (pow_mem matrixSumApply B)) (detMembership (mul_mem (pow_mem mu n) endInProof_4) auxTerm), submoduleIdentity_6 (pow_mem mu A) (pow_mem matrixSumApply B),
    submoduleIdentity_55 (mul_mem (pow_mem mu n) endInProof_4) (mul_mem minpolyIdentity logInProof_21) auxTerm, submoduleIdentity_6 (pow_mem mu n) endInProof_4, submoduleIdentity_6 minpolyIdentity logInProof_21, logInProof_5, ← q2Impl, submoduleIdentity_13 matrixSumApply B, submoduleIdentity_14 _ toSubmoduleInProof_2] at this
  simp only [submoduleIdentity_13 mu] at this
  exact this
theorem uniformBounds_48 (uniformBounds_80 : UniformBounds.InrAevalIdentityCondition) (uniformBounds_73 : UniformBounds.RangeAdjoinCondition_4) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (rel : UniformBounds.MvPolynomialCardCondition) : UniformBounds.RangeInsertCondition_2 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ mvPowerSeriesPderiv ht hD _ _ W hW m hm n s hs hk hg
  have hR : IntermediateFieldCharZeroCondition AlgebraicClosureCarrier R := IntermediateFieldCharZeroCondition.trans mvPowerSeriesPderiv hD.fg
  haveI := coeffIffRange mvPowerSeriesPderiv
  haveI := coeffIffRange hR
  obtain ⟨M, b, l, N, c, x, X, e, h, θ, ⟨a1, a2, a3⟩, top, valueNeZero_6, c0, hθ, hl⟩ := uniformBounds_73 Ω R hD.fg κ y D hD m hm n s hs hk hg
  obtain ⟨a, ha⟩ : ∃ a, a = l + 2 + N := ⟨_, rfl⟩
  refine ⟨M, a, c, x, θ, a1, top, valueNeZero_6, by omega, c0, hθ, fun q d d0 K hK => ?_⟩
  choose xNeZeroIsHomogeneousXNotMem topIdentity_95 hInterOfIsOpenLeft o s0 mvPolynomialBound_2 topIdentity_2 using a2
  choose P γ A B hγ hP using fun i => hl i (d / X i ^ (m * (c * a + 1) * q)) (div_ne_zero d0 (pow_ne_zero _ (xNeZeroIsHomogeneousXNotMem i)))
  obtain ⟨D₀, h₀⟩ := (vEqZero AlgebraicClosureCarrier Ω mvPowerSeriesPderiv τ t ht).1.exists
  obtain ⟨D', h'⟩ := (vEqZero AlgebraicClosureCarrier R hR (τ ⊕ κ) _ (isTranscendenceBasisElim ht hD.tb)).1.exists
  have eD : ∀ i a, D' (.inr i) a = D i a := (rel AlgebraicClosureCarrier Ω R (τ ⊕ κ) κ _ D' D .inr h' hD fun i hi => by
    rcases i with i | i
    · exact ⟨t i, rfl⟩
    · exact absurd ⟨i, rfl⟩ hi).1
  have f1 : (aevalIdentity_2 Ω (X ^ (l + 2))).FG := aevalIdentity_58 _
  have f2 : (span Ω {θ ^ a} * aevalIdentity_2 Ω s).FG := (fg_span_singleton _).mul (aevalIdentity_58 _)
  have le : filterInProof ≤ atTop := inf_le_left
  unfold subInProof_13 subringInProof_10
  filter_upwards [eventually_all.2 fun i => mvPolynomialLtSubmodule hW x (X i) (e i) (h i) d (hγ i) (hP i), (evalEqPow W hW AlgebraicClosureCarrier Ω).1, (evalEqPow W hW AlgebraicClosureCarrier R).1, UniformBoundedness.RelativeReductionModP.inlInr_2.filterPrime,
    (indFinBasis W hW Ω R).2 τ t D₀ (finrankIdentity h₀), (indFinBasis W hW R R).2 _ _ D' (finrankIdentity h'),
    (eventually_gt_atTop (m * (c * a + 1) * (m * q) + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_gt_atTop (m * (c * a + 1) * B i + 1)).filter_mono le,
    eventually_all.2 fun i => (eventually_ge_atTop (A i + m * (c * a + 1) * q)).filter_mono le,
    eventually_all.2 fun i => hW.mem R (x i), eventually_all.2 fun i => hW.mem R (s i), eventually_all.2 fun i => hW.mem R (s i)⁻¹,
    eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (e i j), eventually_all.2 fun i => eventually_all.2 fun j => hW.mem R (h i j),
    eventually_all.2 fun i => hW.mem R (∏ c, h i c)⁻¹, eventually_all.2 fun i => hW.mem R (Matrix.of fun a c => D a (h i c)).det,
    hW.mem R θ, hW.mem R d, nz hW d0, eventually_all.2 fun i => nz hW (xNeZeroIsHomogeneousXNotMem i), eventually_all.2 fun i => nz hW (s0 i),
    b0Impl hW Ω x (l + 2 + N), b1Impl hW f1 x N, b0Impl hW Ω (X ^ (l + 2)) 1, b0Impl hW Ω s c, b1Impl hW f2 x a,
    b1Impl hW (fg_span_singleton (R := Ω) (θ ^ a)) s 1, b2Impl hW Ω (θ ^ a)]
    with p hI oneMemPow powBoundInProof pp k1Impl k2Impl factorialBound powBoundFactorialBound powGe valuationBound ms powBoundFactorialBound_2 toSubmoduleInProof_2 heightLeExp powBoundFactorialBound_3 matrixIdentity_476 hMvPolynomialIsHomogeneous explicitBounds_10 d1 injectiveNeSubmatrix s1 c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg dvdRflMk _ C j J hC hp hJImpl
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
  have hDE : ∀ i, ∀ g ∈ W R p, D i g ∈ W R p ∧ E (.inr i) (submoduleInProof_2 (W R p) g) = submoduleInProof_2 (W R p) (D i g) := fun i g m => by
    have := hE (.inr i) g m
    rw [eD] at this
    exact this
  have gMemIdeal : ∀ i, X i ∈ W R p := fun i => by
    obtain ⟨k, hk⟩ := topIdentity_95 i
    rw [← hk]
    exact valuationBound k
  have rr : ∀ g ∈ range x, submoduleInProof_2 (W R p) g ∈ range (submoduleInProof_2 (W R p) ∘ x) := fun g ⟨k, hk⟩ => ⟨k, congrArg (submoduleInProof_2 (W R p)) hk⟩
  have eXImpl : submoduleInProof_2 (W R p) ∘ (X ^ (l + 2)) = (submoduleInProof_2 (W R p) ∘ X) ^ (l + 2) := funext fun i => submoduleIdentity_13 (gMemIdeal i) _
  have hDistEqBy : grpOver (W Ω p) (W R p) (aevalIdentity_2 Ω (X ^ (l + 2))) = aevalIdentity_2 (ValuationSubringOverCondition (W Ω p)) ((submoduleInProof_2 (W R p) ∘ X) ^ (l + 2)) := by
    rw [← eXImpl, ← pow_one (aevalIdentity_2 Ω (X ^ (l + 2))), c3Impl, pow_one]
  have hValuationEqOne_7 : grpOver (W Ω p) (W R p) (span Ω {θ ^ a} * aevalIdentity_2 Ω s) = span (ValuationSubringOverCondition (W Ω p)) {submoduleInProof_2 (W R p) θ ^ a} * aevalIdentity_2 (ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) ∘ s) := by
    rw [← pow_one (aevalIdentity_2 Ω s), dvdRflAlg, pow_one, dvdRflMk, submoduleIdentity_13 hMvPolynomialIsHomogeneous]
  have pairTraceIdentity : InsertRangeCondition_2 (k := ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) ∘ y) (E <| .inr ·) (submoduleInProof_2 (W R p) ∘ x) m (submoduleInProof_2 (W R p) ∘ s) (submoduleInProof_2 (W R p) ∘ X)
      (fun i => submoduleInProof_2 (W R p) ∘ e i) (fun i => submoduleInProof_2 (W R p) ∘ h i) N := by
    refine ⟨?_, fun i => ⟨injectiveNeSubmatrix i, rr _ (topIdentity_95 i), fun j => ?_, o i, s1 i, fun j => ?_, ?_⟩, ?_⟩
    · have := image_mono (f := submoduleInProof_2 (W R p)) a1
      rwa [image_insert_eq, submoduleEqW, ← range_comp, ← range_comp] at this
    · have := rr _ (hInterOfIsOpenLeft i j)
      rw [submoduleIdentity_6 (gMemIdeal i) (toSubmoduleInProof_2 i j)] at this
      exact this
    · have := rr _ (mvPolynomialBound_2 i j)
      rw [submoduleIdentity_55 (mul_mem (gMemIdeal i) (ms j)) (ms _) (powBoundFactorialBound_2 _), submoduleIdentity_6 (gMemIdeal i) (ms j)] at this
      exact this
    · exact (congrArg (submoduleInProof_2 (W R p)) (topIdentity_2 i)).trans (submoduleIdentity_206 (D := (D ·)) (D' := (E <| .inr ·)) hDE (toSubmoduleInProof_2 i) (heightLeExp i) (powBoundFactorialBound_3 i) (matrixIdentity_476 i) m)
    · have := grpOverBound_4 (W Ω p) (W R p) a3
      rwa [c1, c2, hDistEqBy] at this
  have hIcoMembership : ∀ i, submoduleInProof_2 (W R p) θ * (submoduleInProof_2 (W R p) ∘ x) i ∈ aevalIdentity_2 (ValuationSubringOverCondition (W Ω p)) (submoduleInProof_2 (W R p) ∘ s) ^ c := fun i => by
    have := submoduleInProof_8 (W := W Ω p) (W' := W R p) (hθ i)
    rw [ofNatCond, submoduleIdentity_6 hMvPolynomialIsHomogeneous (valuationBound i)] at this
    exact this
  have hj : m * q < j := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (factorialBound.trans_eq hp))
  have hq : m * q ≤ a * j := hj.le.trans (Nat.le_mul_of_pos_left j (by omega))
  have hB : ∀ i, B i ≤ j := fun i => (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right ((powBoundFactorialBound i).trans_eq hp))).le
  beta_reduce
  rw [ofNatCond_2, hValuationEqOne_7]
  refine leadBound (uniformBounds_80 p (ValuationSubringOverCondition (W AlgebraicClosureCarrier p)) (ValuationSubringOverCondition (W Ω p)) (ValuationSubringOverCondition (W R p)) τ κ _ _ E₀ E C pp f₀ f hC M n b l N _ _ _ _ _ (submoduleInProof_2 _ θ) (submoduleInProof_2 _ d) m c a q j J
    pairTraceIdentity hIcoMembership d1 hm ha hp hJImpl hq fun i => ?_) (mul_le_mul' le_rfl ((span_singleton_le_iff_mem _ _).2 ?_))
  · obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := hI i
    exact ⟨Q, γ i, A i, B i, q1Impl, q2Impl, hB i, powGe i, q3Impl⟩
  · rw [← submoduleIdentity_13 hMvPolynomialIsHomogeneous, ← submoduleIdentity_6 (pow_mem hMvPolynomialIsHomogeneous _) explicitBounds_10]
    exact submoduleInProof_8 hK
end UniformBounds.LtOfAddLtAddRightImageInsertEqTheory
