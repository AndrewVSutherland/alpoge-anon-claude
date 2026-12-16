import P.TranscendenceValuations.CurveOrbitPoints.Chart
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.IsRelPrimeEncardCondition
open MvPolynomial ValuationHeightToolkit FunctionFieldHeights ProjectiveDynamics.CurveOrbitUltraproduct
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem sMemEval (hV : DerivationIsAlgebraicCondition) (aevalDistinct_2 : SpanAdjoinCondition) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → addSubmonoidInProof AlgebraicClosureCarrier 1} {q : ℕ → addSubmonoidInProof AlgebraicClosureCarrier 2}
    (hp : ∀ n, PrImpl (m n) (ι n) (q n)) (hm : Tendsto m filterInProof_6 atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := natDegreeEqAlgebraMap
  obtain ⟨E, hE⟩ := σ.algebraicClosureLePow
  obtain ⟨φ, hφ⟩ := filterIdentity_26 (algebraMap AlgebraicClosureCarrier E)
  have n0 : ∀ a : Polynomial AlgebraicClosureCarrier, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have xMembership_2 : ∀ i, SubfieldWittVectorCondition (X i : addSubmonoidInProof Q 2) := fun i => (SubfieldWittVectorCondition.totalDegreeEqM (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz aevalDistinct_2 hp hm (F := F) h
  have derivationRatFunc_2 : ∀ n i, (detIsHomogeneous (ι n i)).natDegree ≤ m n := fun n i => (aevalLeTotalDegree_10 _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => detIsHomogeneous (ι n i)) = x
  simp only [show ∀ n i, detIsHomogeneous (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N derivationRatFunc_2 ⊢
  have x0 : ∀ᶠ n in filterInProof_6, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (xMembership_2 i)).and (aevalIdentityIdentity_56 (K := AlgebraicClosureCarrier) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial AlgebraicClosureCarrier, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := germIdentity w
  have ev : ∀ F : addSubmonoidInProof Q 2, ∀ᶠ n in filterInProof_6, ((residueEqZero (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (aevalIdentity_5 n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, aevalIdentityIdentity_42 (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, isAdicCompleteInProof_3 p r, addIdentity_170 (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, aevalIdentityIdentity_36 p (X i), aevalIdentityIdentity_56 (K := AlgebraicClosureCarrier) i, mulIdentity_94 (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : addSubmonoidInProof AlgebraicClosureCarrier 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← mvPolynomialIdentity_14 h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // evalInProof (f β) ≠ 0} → Fin 2 → addSubmonoidInProof Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, SubfieldWittVectorCondition (f' o i) := by rintro (_ | β) i; exacts [xMembership_2 _, hf _ _]
  have j1Impl : evalInProof (f' none) = 1 := by simp [f', evalInProof]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := arithmeticDistinct hV (k := Q) φ ξ
    (filterIff_5.2 (by
      filter_upwards [hξ, x0, germEqOne (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((filterIff_8.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (aevalIdentityIsHomogeneous_2 h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (SubfieldWittVectorCondition.totalDegreeEqM (evalIsHomogeneous (hf' o)) (by
      rcases o with _ | β
      exacts [j1Impl ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → addSubmonoidInProof Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (evalInProof (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [arithmeticIdentity_7 E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (aevalIdentityEqTotalDegree (𝓗 o)), eventually_all.2 fun o => (filterInProof_25 (eval₂Hom φ ξ (evalInProof (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (evalInProof (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((aevalIdentityIdentity_36 (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), aevalIdentityIdentity_42 (τ := Fin 3) (∏ l, t l),
    valueNeZero_130 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (aevalIdentityIdentity_42 (τ := Fin 3) (t l)).and (valueNeZero_130 (t0 l)), eventually_all.2 (aevalIdentityIdentity_56 (K := AlgebraicClosureCarrier) (τ := Fin 3)),
    aevalIdentityIdentity_36 (X 1 : addSubmonoidInProof Q 2) (X 2), aevalIdentityIdentity_42 (τ := Fin 3) (1 : Q), germEqOne (K := AlgebraicClosureCarrier)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 a4Impl ackBound_2 ackBound_3 a7 ackBound_5 valuationBoundContainsSpecialLe
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (aevalIdentity_5 n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (aevalIdentity_5 n (evalInProof (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (aevalIdentity_5 n (f' o 0 * f' o 1)) * algebraMap AlgebraicClosureCarrier σ.Q (residueEqZero (∏ l, t l) n)) := fun o => by
    obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := a2 o
    rw [b4Impl, a3, map_mul (aeval _), aeval_C] at b3Impl
    rw [← b2Impl, ← b3Impl]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val b1Impl)
  have xNeZeroIsHomogeneousXNotMem := fun i => n0 _ (x0 i)
  have finsuppStrictBound : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (xNeZeroIsHomogeneousXNotMem 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have c3Impl : σ.mvPolynomialIffHyperfilter c ≤ m n := by
    have h1 := σ.multiplicativeIff (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show aevalIdentity_5 n (𝓗 (.inl 0)) = X 0 from ackBound_3 0, aeval_X, finsuppStrictBound] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine valuationLeValueGroup_4 hO (le_trans (by rw [finsuppStrictBound, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.gamEqTor _ (inv_ne_zero (xNeZeroIsHomogeneousXNotMem 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (gamLeD g1 _ (derivationRatFunc_2 n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : AlgebraicClosureCarrier | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (aevalIdentity_5 n (evalInProof (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (aevalIdentity_5 n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have logLeFinrank := countImpl hT g1 tr ⟨c, c1, c3Impl⟩ x0 (derivationRatFunc_2 n) none a4Impl (by
      have h := v2 none
      rw [j1Impl, show aevalIdentity_5 n (f' none 0 * f' none 1) = _ from a7, ackBound_3, ackBound_3, show aevalIdentity_5 n (1 : addSubmonoidInProof Q 2) = _ from ackBound_5,
        show residueEqZero (1 : Q) n = 1 from valuationBoundContainsSpecialLe, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (xNeZeroIsHomogeneousXNotMem 1) (xNeZeroIsHomogeneousXNotMem 0))
        (div_ne_zero (xNeZeroIsHomogeneousXNotMem 2) (xNeZeroIsHomogeneousXNotMem 0))) ((map_ne_zero _).2 a4Impl))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show aevalIdentity_5 n (𝓗 (.inl i.succ)) = _ from ackBound_3 _, aeval_X, hw])⟩
      · exact .inr ⟨_, (ackBound_2 l).2, (v1 (.inr (.inl l))).trans (by
          rw [show aevalIdentity_5 n (𝓗 (.inr (.inl l))) = _ from (ackBound_2 l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap AlgebraicClosureCarrier σ.Q)).2 a4Impl
      have h6Impl := xNeZeroIsHomogeneousXNotMem 0
      rw [hh n _ _ (aevalIdentityIsHomogeneous_2 (evalIsHomogeneous (hf' o)) n), hh n _ _ (aevalIdentityIsHomogeneous_2 ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (aevalIdentity_5 n (evalInProof (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (residueEqZero (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, aevalIdentity_129]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => derivationRatFunc_2 n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, aevalIdentityEqZero_6, map_zero])⟩, h2, h3⟩

end
end ProjectiveDynamics.IsRelPrimeEncardCondition
