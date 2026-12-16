import P.TranscendenceValuations.ValuationHeightBounds.DetLogIff
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [IrreducibleSubmoduleCondition k Φ]
  [Field E] [Algebra k E] [IrreducibleSubmoduleCondition k E] [Field L] [Algebra k L] [IrreducibleSubmoduleCondition k L]

def CoeffEvalCondition (O : PlaceImpl k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.WithTopCondition a 0
structure Lst (O : PlaceImpl k Φ) (x : Φ) : Prop where
  reg : CoeffEvalCondition O x
  neg : O.valuationIdentity x < 0
  min : ∀ a, CoeffEvalCondition O a → O.valuationIdentity a < 0 → O.valuationIdentity a ≤ O.valuationIdentity x
variable {O : PlaceImpl k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem valuationIdentityIff_5 (v : PlaceImpl k Φ) {n : ℤ} (hn : n ≤ 0) : v.WithTopCondition a n ↔ n ≤ v.valuationIdentity a :=
  v.valuationIdentityIff_4.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem CoeffEvalCondition.finsuppIdentity_4 (h : CoeffEvalCondition O a) : (asIdealEqP k a : ℤ) = max (-O.valuationIdentity a) 0 := by
  rw [← placeIdentity, finsum_eq_single _ O fun v hvImpl => max_eq_right (neg_nonpos.2 ((valuationIdentityIff_5 v le_rfl).1 (h v hvImpl)))]
theorem CoeffEvalCondition.const (h : CoeffEvalCondition O a) (h0 : 0 ≤ O.valuationIdentity a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := finrankBound_5 (transcendentalIffAlgebraMap.2 (not_exists.1 e))
  have h2 := h.finsuppIdentity_4
  omega
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem CoeffEvalCondition.existsDifferentiableOnMetric (h : CoeffEvalCondition O x) (α β : k) : CoeffEvalCondition O (α • x + algebraMap k Φ β) :=
  fun v hvImpl => ((h v hvImpl).smul α).add (v.algebraMapInProof_4 β)
theorem Lst.natDegreeNeEval (h : Lst O x) (ha : CoeffEvalCondition O a) (h1 : O.valuationIdentity x ≤ O.valuationIdentity a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.bNeMvPolynomial (u := a * x⁻¹) (by
    simpa using ((O.valuationIdentity_16 a).mono h1).mul (O.valuationIdentity_16 x⁻¹))
  have h2 := hα.mul (O.valuationIdentity_16 x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, valuationIdentityIff_5 _ (by have := h.neg; omega)] at h2
  have h3 : CoeffEvalCondition O (a - α • x) := fun v hvImpl => (ha v hvImpl).intermediateFieldGt ((h.reg v hvImpl).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem Lst.existsDifferentiableOnMetric (h : Lst O x) {α : k} (hα : α ≠ 0) (β : k) :
    Lst O (α • x + algebraMap k Φ β) ∧ O.valuationIdentity (α • x + algebraMap k Φ β) = O.valuationIdentity x := by
  have h1 := (valuationIdentityIff_5 O h.neg.le).1 (((O.valuationIdentity_16 x).smul α).add ((O.algebraMapInProof_4 β).mono h.neg.le))
  have h2 : O.valuationIdentity (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((valuationIdentityIff_5 O le_rfl).2 (not_lt.1 n)).intermediateFieldGt (O.algebraMapInProof_4 β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, valuationIdentityIff_5 O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.existsDifferentiableOnMetric α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.existsDifferentiableOnMetric α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem lstLeValuationIdentity (h : CoeffEvalCondition O a) (h0 : O.valuationIdentity a < 0) : ∃ x, Lst O x ∧ O.valuationIdentity a ≤ O.valuationIdentity x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, CoeffEvalCondition O x ∧ n < 0 ∧ O.valuationIdentity x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem Lst.lNeCard (h : Lst O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.valuationIdentity x) (S : Finset (PlaceImpl k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.WithTopCondition (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (hvImpl : v ∈ S) => v.bNeMvPolynomial (h.reg v fun e => hS (e ▸ hvImpl))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.existsDifferentiableOnMetric one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := xMemZ (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v hvImpl => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 hvImpl
    exact (t1 v).2 ((v.valuationIff_3 h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v hvImpl => (t1 v).1 hvImpl
  rw [t2, h1.reg.finsuppIdentity_4, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ] in
theorem coeffMembership_23 (W : PlaceImpl k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.WithTopCondition (ρ i) (n i)) :
    ∀ j, W.WithTopCondition ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.nonunitsIff, W.genInProof_2 _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine PlaceImpl.WithTopCondition.intermediateFieldGt ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.genInProof_2 _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem mulIdentity_1431 {M : Type} [Field M] [Algebra k M] [IrreducibleSubmoduleCondition k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    finrankLeMinpoly (ψ.comp φ) = finrankLeMinpoly ψ * finrankLeMinpoly φ := by
  obtain ⟨t, h1, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
  have h2 := divNeZeroIffLe (k := k) ![t, 1] 0 1
  have h3 := finrankBound_5 h1
  have h4 := (toAlgebraFinrankEq (ψ.comp φ) ![t, 1]).symm.trans (toAlgebraFinrankEq ψ fun i => φ (![t, 1] i))
  rw [toAlgebraFinrankEq φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem qEqFinrankBound (φ : E →ₐ[k] L) {O : PlaceImpl k L} {x : L} (h : CoeffEvalCondition O x) (h0 : O.valuationIdentity x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ finrankLeMinpoly φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, CoeffEvalCondition (finrankBound φ O) (p.coeff j) ∧ O.valuationIdentity x ≤ (finrankBound φ O).valuationIdentity (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = finrankLeMinpoly φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ valuePos_67 φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : IrreducibleSubmoduleCondition k M := by
    obtain ⟨t, h1, -⟩ := IrreducibleSubmoduleCondition.out (k := k) (Φ := E)
    have := (essFiniteTypeLeOne (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, finiteDimensionalInProof_5 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact essFiniteTypeLeOne.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have e3Impl : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, e4⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [e4] at e1 e2 e3Impl
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => e3Impl _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : PlaceImpl k M) i, W.WithTopCondition (j ((minpoly E x).coeff i))
      (∑ l, if finrankBound (ψ l) W = O then comapDistinct (ψ l) W * O.valuationIdentity x else 0) := fun W i => by
    have h1 := coeffMembership_23 W Finset.univ ρ (fun l => if finrankBound (ψ l) W = O then comapDistinct (ψ l) W * O.valuationIdentity x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (comapDistinctIffFinrankBound _ _ _ _).2 (e ▸ O.valuationIdentity_16 x)⟩
      · exact ⟨le_rfl, (finrankBoundIff_4 _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have submoduleInProof_2 : ∀ l W, finrankBound (ψ l) W = O → finrankBound j W = finrankBound φ O := fun l W e => by rw [← p2 l, finrankBoundIdentity_7, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v hvImpl => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := surjectiveFinrankBound j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => hvImpl (submoduleInProof_2 l W e), finrankBoundIff_4] at h1
  have h1 : ∑ W ∈ detLogIff j (finrankBound φ O), ∑ l, (if finrankBound (ψ l) W = O then comapDistinct (ψ l) W * O.valuationIdentity x else 0) ≤
      ∑ W ∈ detLogIff j (finrankBound φ O), comapDistinct j W * (finrankBound φ O).valuationIdentity ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← pairIff.1 hW, ← valuationIdentityEqComapDistinct]
      refine (valuationIdentityIff_5 W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ detLogIff j (finrankBound φ O), (if finrankBound (ψ l) W = O then comapDistinct (ψ l) W * O.valuationIdentity x else 0) =
      finrankLeMinpoly (ψ l) * O.valuationIdentity x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← iocEqRange_3 (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, pairIff]
    exact ⟨fun e => e.2, fun e => ⟨submoduleInProof_2 l W e, e⟩⟩
  have h3 : ∑ l, finrankLeMinpoly (ψ l) ≤ finrankLeMinpoly j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← mulIdentity_1431, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (valuePos_67 φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, iocEqRange_3] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (valuePos_67 j))

theorem polynomialIdentity_2 (φ : E →ₐ[k] L) {O : PlaceImpl k L} {x : L} {z : E} (h : Lst O x) (h' : Lst (finrankBound φ O) z) :
    O.valuationIdentity x ≤ (finrankBound φ O).valuationIdentity z ∧ ((finrankBound φ O).valuationIdentity z ≤ O.valuationIdentity x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ finrankLeMinpoly φ ∧
      (m = 1 → finrankLeMinpoly φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, p3Impl, primrecGtPair, primrecGt, mulVecAddMulVecSmul⟩ := qEqFinrankBound φ h.reg h.neg.le
  have matrixAddBoundGt := O.transcendentalInProof_10 h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.valuationIdentity x ≤ (finrankBound φ O).valuationIdentity z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((mulVecAddMulVecSmul i).1.const (by_contra fun e => n ((mulVecAddMulVecSmul i).2.trans (h'.min _ (mulVecAddMulVecSmul i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine matrixAddBoundGt ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at primrecGtPair
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.natDegreeNeEval (mulVecAddMulVecSmul i).1 (ge.trans (mulVecAddMulVecSmul i).2)
  have aevalEqZero : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (primrecGt (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.existsDifferentiableOnMetric n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at primrecGtPair
    simpa [eval₂_finset_sum, e] using primrecGtPair
  refine ⟨_, α, β, m0, p3Impl, fun e1 => ?_, rel, aevalEqZero, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.valuationIdentity rel
    obtain ⟨-, a2⟩ := h'.existsDifferentiableOnMetric a0 (β 0)
    have a3 : ∀ w, w.valuationIdentity x = comapDistinct φ w * (finrankBound φ w).valuationIdentity (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← valuationIdentityEqComapDistinct, map_add, map_smul, φ.commutes, ← rel, PlaceImpl.valuationIdentityIdentity_6]
    have a4Impl := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at a4Impl
    rw [← iocEqRange_3 φ (finrankBound φ O), Finset.sum_eq_single_of_mem O (pairIff.2 rfl) fun w hw n => ?_]
    · exact_mod_cast a4Impl
    have ackBound_2 := (valuationIdentityIff_5 w le_rfl).1 (h.reg w n)
    rw [a3, pairIff.1 hw, a2] at ackBound_2
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (comapDistinctPos φ w)) h'.neg) ackBound_2.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at primrecGtPair
    exact transcendentalIffAlgebraMap.1 matrixAddBoundGt c (by simpa [sub_eq_zero] using primrecGtPair)

end
end ProjectiveDynamics.C
