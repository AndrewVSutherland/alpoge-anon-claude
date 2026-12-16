import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.UncountableBaseFields.Chart
import P.TranscendenceValuations.UncountableBaseFields.Subalgebra
import P.TranscendenceValuations.DualDerivationBases.TopValuation
set_option autoImplicit false
noncomputable section
namespace UniformPoints.IntermediateFieldCardCoeTheory.C
open IntermediateField Set Filter
open UniformBounds (subringInProof_4 IntermediateFieldCharZeroCondition)
open UniformPoints.W (MvPolynomialTotalDegreeCondition subalgebraInProof Pa)
open ValuationHeightToolkit (Over)
open UniformBoundedness.ReductionModP.J (evalInProof)
open UniformBoundedness.Val (Top)
open UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.W (subalgebraInProof_46 adjoinEqTop_10 subalgebraInProof_87 overInProof_15)
open UniformPoints.ValueGroupValuationLeOneIffTheory.W (vanishingIdealIff)
open scoped Classical
section
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [CharZero k] [Fintype σ] [DecidableEq σ] {h : σ → K} {D : σ → Derivation k K K}

theorem chartImpl (varAtlas : UniformPoints.W.SubmoduleCondition_20) (isHomogeneousIdentity : subringInProof_4 h D) (T : Finset K) (t0 : 0 ∉ T) {O : ValuationSubring K} (o : Over k O) :
    ∃ (A : Finset K) (β : K) (h : σ → K), (∀ b ∈ A, b ∈ O) ∧ MvPolynomialTotalDegreeCondition k (T : Set K) A β h := by
  obtain ⟨c, -, hc⟩ := varAtlas
  obtain ⟨y, θ, tb, e⟩ := monicEqAlgebraMap isHomogeneousIdentity
  obtain ⟨s, s1, s2⟩ := ((eventually_ge_atTop (Fintype.card σ + Module.finrank (adjoin k (range y)) K + T.card)).and
    ((eventually_all_finset (insert θ T)).2 fun τ _ => zilberPinkConjectureEqToL tb τ)).exists
  obtain ⟨Ξ, -, -, comapIffValuation⟩ := hc s _ k K y θ T ⟨by omega, tb, e, by omega, by omega, t0, s2⟩
  obtain ⟨A, β, g, -, m, c⟩ := comapIffValuation O o
  exact ⟨A, β, _, m, UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W.valuationEqOne_7 c (Fintype.equivFin σ)⟩

theorem ext (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (fg : IntermediateFieldCharZeroCondition k K) (isHomogeneousIdentity : subringInProof_4 h D) {T : Set K} {A : Finset K} {β x : K} (c : MvPolynomialTotalDegreeCondition k T A β h)
    (hx : (∀ i a, subalgebraInProof k A a → subalgebraInProof k A (h i * D i a)) → ∀ i, ∃ (r : K) (e : ℕ), subalgebraInProof k A r ∧ h i * D i x = r * x ^ e) : MvPolynomialTotalDegreeCondition k T (insert x A) β h := by
  obtain ⟨D', f', de⟩ := c.aevalEqPolynomial
  obtain rfl : D = D' := (vEqZero k K fg σ h isHomogeneousIdentity.tb).1.unique isHomogeneousIdentity f'
  have up : ∀ {O : ValuationSubring K}, (∀ b ∈ insert x A, b ∈ O) → ∀ b ∈ A, b ∈ O := fun m b a => m b (Finset.mem_insert_of_mem a)
  have heightLeExp : ∀ i, h i ∈ insert x A := fun i => Finset.mem_insert_of_mem (c.mem.2.2 i)
  refine ⟨⟨Finset.mem_insert_of_mem c.mem.1, c.mem.2.1, heightLeExp⟩, fun O o m => c.unit O o (up m), D, isHomogeneousIdentity, fun i => ⟨fun O o m => (de i).1 O o (up m),
    fun a ha => ht2Impl k K fg σ h D isHomogeneousIdentity _ (vanishingIdealIff isHomogeneousIdentity.tb heightLeExp) _ fun O pa => ?_⟩⟩
  have o : Over k O := pa.2.elim fun _ a => a.elim fun _ d => overInProof_15 d.1
  refine (subgroupInProof_5 k K fg σ _ O (h i • D i) pa).1 (Algebra.adjoin k (insert x (subalgebraInProof_46 k A : Set K))) (fun b m => Algebra.subset_adjoin ((Finset.mem_insert.1 m).imp id subalgebraInProof_87))
    (top_le_iff.1 ((adjoinEqTop_10 isHomogeneousIdentity.tb c.mem.2.2).ge.trans (adjoin.mono _ _ _ fun a m => Algebra.subset_adjoin (.inr m)))) (adjoinLeSubmodule _ o fun w m => ?_) a trivial (ha O o pa.1)
  rcases m with e | m
  · obtain ⟨r, n, p, q⟩ := hx (fun i => (de i).2) i
    rw [e, show (h i • D i) x = _ from q]
    exact ⟨pa.1 _ (Finset.mem_insert_self _ _), mul_mem (Algebra.subset_adjoin (.inr p)) (pow_mem (Algebra.subset_adjoin (.inl rfl)) n)⟩
  · exact ⟨m O o (up pa.1), Algebra.subset_adjoin (.inr ((de i).2 w m))⟩
end

theorem uniformPoints_6 (varAtlas : UniformPoints.W.SubmoduleCondition_20) (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (symGt : UniformPoints.W.SubalgebraValuationCondition_3) (subringInProof_26 : UniformBounds.ValuationSubringOverCondition_4) (uniformPoints_11 : UniformPoints.OverEvalCondition_2) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (d2 : UniformBounds.UpdateSubringCondition) : UniformPoints.C.ValuationSubringOverCondition_3 := by
  intro F K _ _ _ _ fg σ _ _ z D isHomogeneousIdentity ι κ _ _ Θ b f m m0 hValueNeZero_37 H O o
  refine or_iff_not_imp_left.2 fun existsNumberFieldFinrank => ?_
  obtain ⟨_, ⟨j₁, rfl⟩, n1⟩ := not_subset.1 existsNumberFieldFinrank
  have : Nonempty κ := ⟨j₁⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (f j)
  have v1 : 1 < O.valuation (f j) := (not_le.1 fun a => n1 ((O.valuation_le_one_iff _).1 a)).trans_le (hj j₁)
  have pairIdentity : f j ≠ 0 := fun e => by simp [e] at v1
  suffices s : ∃ (ε l : K) (h : σ → K), evalInProof D h ≠ 0 ∧ Top O l ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧ f j * Θ ^ m / (ε * (evalInProof D h / ∏ a, h a)) ^ m ∈ O by
    obtain ⟨ε, l, h, j0Impl, t, e, g⟩ := s
    obtain ⟨B, hB⟩ := powMembership_44 t (elimBound_2 j0Impl)
    refine ⟨ε, l, h, B, j0Impl, t.1, (O.valuation_le_one_iff _).1 t.2.1.le, e, hB, fun a ha => algebraMapGt pairIdentity ?_ g⟩
    rcases ha with rfl | ⟨i, rfl⟩
    exacts [O.valuation.map_one.trans_le v1.le, hj i]
  obtain ⟨_, -, tb, -⟩ := monicEqAlgebraMap isHomogeneousIdentity
  obtain ⟨a, ta⟩ := UniformBoundedness.Val.coeffDistinct tb o fun e => n1 (e.ge trivial)
  obtain ⟨O₁, le, ne, evalEqSuccAbove⟩ := ta.existsTop
  have o₁ : Over F O₁ := fun c => le (o c)
  obtain ⟨y, -, y1Impl⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨T, t0, t1, t2, t3Impl⟩ : ∃ T : Finset K, 0 ∉ T ∧ y ∈ T ∧ f j ∈ T ∧ ∀ i, b i = 0 ∨ b i ∈ T :=
    ⟨(insert y (insert (f j) (finite_range b).toFinset)).erase 0, Finset.notMem_erase _ _, Finset.mem_erase.2 ⟨fun e => y1Impl (e ▸ O₁.zero_mem), Finset.mem_insert_self _ _⟩,
      Finset.mem_erase.2 ⟨pairIdentity, by simp⟩, fun i => or_iff_not_imp_left.2 fun n => Finset.mem_erase.2 ⟨n, by simp⟩⟩
  obtain ⟨A, β, h, iterateAttributeLe, c⟩ := chartImpl varAtlas isHomogeneousIdentity T t0 o
  obtain ⟨D', f', -⟩ := c.aevalEqPolynomial
  have j0Impl := ((vEqZero F K fg σ h f'.tb).2 z D isHomogeneousIdentity).1
  have C := symGt F K fg σ h D' f' T
  have P : ∀ A, MvPolynomialTotalDegreeCondition F (T : Set K) A β h → (f j)⁻¹ ∈ A → ∀ U, Pa F σ A U → f j * Θ ^ m / (evalInProof D h / ∏ a, h a) ^ m ∈ U ∧
      ((∀ i, b i ∈ U) → U.valuation β < 1 → U.valuation (f j * Θ ^ m / (evalInProof D h / ∏ a, h a) ^ m) < 1) := fun A c q U pa => by
    obtain ⟨w, i, d, -⟩ := pa.2
    have comapInProof := (d2 F K fg σ U w i d).1
    obtain ⟨h1, h2⟩ := H U comapInProof j ((factorialBound pairIdentity).1 (pa.1 _ q))
    rcases ((U.valuation_le_one_iff _).2 (pa.1 β c.mem.1)).eq_or_lt with e | l
    · exact ⟨flat j0Impl (prod_mem fun i _ => pa.1 _ (c.mem.2.2 i)) (((uniformPoints_11 F K fg σ z D isHomogeneousIdentity U h comapInProof.2 (((C A β c).2 U pa).1 e)).2.1 _ _ _).1 (h2 fun i => (t3Impl i).elim
        (fun e => e ▸ U.zero_mem) fun t => (U.valuation_le_one_iff _).1 (c.unit U comapInProof.2 pa.1 e _ (.inl t)).le)), fun _ l => (l.ne e).elim⟩
    · obtain ⟨π, un, p⟩ := isPrimeIffEval fg isHomogeneousIdentity uniformBounds_2 vEqZero d2 f' d (((C A β c).2 U pa).2 l)
      exact ⟨aevalEqRange un.1 (p m _ (h1 π un)), fun r _ => (p m _ (h2 r)).trans_lt (pow_lt_one₀ zero_le un.2.1 m0.ne')⟩
  have G : ∀ A, MvPolynomialTotalDegreeCondition F (T : Set K) A β h → (f j)⁻¹ ∈ A → subalgebraInProof F A (f j * Θ ^ m / (evalInProof D h / ∏ a, h a) ^ m) := fun A c q =>
    ht2Impl F K fg σ z D isHomogeneousIdentity A (vanishingIdealIff f'.tb c.mem.2.2) _ fun U pa => (P A c q U pa).1
  have c1 := ext ht2Impl subgroupInProof_5 vEqZero fg f' c (x := (f j)⁻¹) fun _ i => ⟨_, 1, (subalgebraInProof_46 F A).neg_mem ((C A β c).1 i _ t2), (fderivIdentity_6 _ _ _).2⟩
  have m1 : ∀ x ∈ insert (f j)⁻¹ A, x ∈ O := Finset.forall_mem_insert _ _ _ |>.2 ⟨(factorialBound pairIdentity).2 v1.le, iterateAttributeLe⟩
  have q1Impl := Finset.mem_insert_self (f j)⁻¹ A
  generalize insert (f j)⁻¹ A = A at c1 m1 q1Impl
  by_cases r : ∀ i, b i ∈ O₁
  swap
  · obtain ⟨i, r⟩ := not_forall.1 r
    refine ⟨1, (b i)⁻¹, h, j0Impl, evalEqSuccAbove _ (inv_ne_zero fun e => r (e ▸ O₁.zero_mem)) ?_, .inr ⟨rfl, i, (inv_inv _).symm⟩, by rw [one_mul]; exact G A c1 q1Impl O o m1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 fun a => r ((O₁.valuation_le_one_iff _).1 a))
  have g0Impl := mul_ne_zero pairIdentity (pow_ne_zero m hValueNeZero_37)
  have l : O₁.valuation (f j * Θ ^ m / (evalInProof D h / ∏ a, h a) ^ m) < 1 := not_le.1 fun l => by
    have EvalEvalCondition := div_ne_zero g0Impl (pow_ne_zero m (div_ne_zero j0Impl (Finset.prod_ne_zero_iff.2 fun a (_ : a ∈ Finset.univ) => elimBound_2 j0Impl a)))
    have c2 := ext ht2Impl subgroupInProof_5 vEqZero fg f' c1 fun d i => ⟨_, 2, (subalgebraInProof_46 F A).neg_mem (d i _ (G A c1 q1Impl)), (fderivIdentity_6 _ _ _).1⟩
    have c3Impl : ∀ S : Finset K, ↑S ⊆ range b → MvPolynomialTotalDegreeCondition F (T : Set K) (S ∪ insert (f j * Θ ^ m / (evalInProof D h / ∏ a, h a) ^ m)⁻¹ A) β h := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.empty_union]; exact c2
      | insert x S _ ih =>
        intro s
        rw [Finset.coe_insert, insert_subset_iff] at s
        obtain ⟨⟨i, rfl⟩, s⟩ := s
        rw [Finset.insert_union]
        refine ext ht2Impl subgroupInProof_5 vEqZero fg f' (ih s) fun _ a => (t3Impl i).elim (fun e => ⟨0, 0, (subalgebraInProof_46 F _).zero_mem, by simp [e]⟩) fun t => ⟨_, 1, (C _ β (ih s)).1 a _ t, ?_⟩
        rw [pow_one, div_mul_cancel₀ _ (ne_of_mem_of_not_mem t t0)]
    have ofNatCond := c3Impl _ (finite_range b).coe_toFinset.le
    have modelInProof := Finset.forall_mem_union.2 ⟨fun x (a : x ∈ (finite_range b).toFinset) => ((finite_range b).mem_toFinset.1 a).elim fun i e => e ▸ r i,
      (Finset.forall_mem_insert _ _ (· ∈ O₁)).2 ⟨(factorialBound EvalEvalCondition).2 l, fun x a => le (m1 x a)⟩⟩
    have u := (factorialBound c.mem.2.1).1 (ht2Impl F K fg σ z D isHomogeneousIdentity _ (vanishingIdealIff f'.tb ofNatCond.mem.2.2) β⁻¹ (fun U pa => (factorialBound c.mem.2.1).2 (not_lt.1 fun v =>
      ((P _ ofNatCond (Finset.mem_union_right _ (Finset.mem_insert_of_mem q1Impl)) U pa).2 (fun i => pa.1 _ (Finset.mem_union_left _ ((finite_range b).mem_toFinset.2 ⟨i, rfl⟩))) v).not_ge
        ((factorialBound EvalEvalCondition).1 (pa.1 _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))))) O₁ o₁ modelInProof)
    exact y1Impl ((O₁.valuation_le_one_iff _).1 (ofNatCond.unit O₁ o₁ modelInProof (((O₁.valuation_le_one_iff _).2 (modelInProof _ ofNatCond.mem.1)).antisymm u) y (.inl t1)).le)
  obtain ⟨ε, h, j0Impl, t, e⟩ := evalNeTop fg isHomogeneousIdentity subringInProof_26 o le evalEqSuccAbove m0 g0Impl (fun comapInProof => (H O₁ comapInProof j ((factorialBound pairIdentity).1 (le (m1 _ q1Impl)))).2 r) j0Impl l
  exact ⟨ε, ε, h, j0Impl, t, .inl rfl, e⟩
end UniformPoints.IntermediateFieldCardCoeTheory.C
