import P.MilnorWoodMethod.GoodReductionHeights.Target
import P.MilnorWoodMethod.GoodReductionHeights.SystemValuation

namespace Arithmetic.MilnorWood.Cone
open CoversAndRothBounds Arithmetic.V.SchemeSetting
open Hyperbolic (DominatesImpl)

section

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem dominatesGt {κ : Type} {g : κ → K} {f : K} (h : DominatesImpl k g f) (c : K) :
    DominatesImpl k (fun j => g j / c) (f / c) := by
  intro O hO
  obtain ⟨j, hj⟩ := h O hO
  refine ⟨j, ?_⟩
  simp only [div_eq_inv_mul, map_mul]
  exact IsOrderedMonoid.mul_le_mul_right _ _ hj _

private theorem dominatesInProof {κ : Type} [Finite κ] [Nonempty κ] {m : ℕ} {g : κ → K}
    {v : Fin m → K} (hvImpl : ∀ i, DominatesImpl k g (v i)) {f : K}
    (hf : f ∈ Submodule.span k (Set.range v)) : DominatesImpl k g f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hf
  intro O hO
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => O.valuation (g j)
  refine ⟨j, Valuation.map_sum_le _ fun i _ => ?_⟩
  obtain ⟨j', hj'⟩ := hvImpl i O hO
  rw [Algebra.smul_def, map_mul]
  have hc : O.valuation (algebraMap k K (c i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hO _)
  calc O.valuation (algebraMap k K (c i)) * O.valuation (v i) ≤ O.valuation (v i) :=
        mul_le_of_le_one_left' hc
    _ ≤ O.valuation (g j') := hj'
    _ ≤ O.valuation (g j) := hj j'

private theorem insertDistinctIdentity {m l : ℕ} (w : Fin m → K) (ζ : Fin l → K)
    (hζ : ∀ i, ζ i ∈ Submodule.span k (Set.range w)) (t : K) :
    insertDistinct_2 k (Fin.append ζ w) t = insertDistinct_2 k w t := by
  unfold insertDistinct_2
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hζ j)
      simp only [Fin.append_left, SetLike.mem_coe, ← hc, Finset.sum_div, smul_div_assoc]
      exact Subalgebra.sum_mem _ fun i _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) i)) _
    · simp only [Fin.append_right, SetLike.mem_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self (f := fun i => w i / t) j)
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    apply Algebra.subset_adjoin
    exact ⟨Fin.natAdd l i, by simp⟩

private theorem aBound_6 (A : Subalgebra k K) (s : K) : A ≤ localizationAwayMap A s :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

private theorem algebraMapMembership_7 (A : Subalgebra k K) (s : K) : s⁻¹ ∈ localizationAwayMap A s :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

private theorem mulBoundInProof_387 {A : Subalgebra k K} {s t : K} (ht : t ∈ A) (ht0Impl : t ≠ 0) :
    localizationAwayMap A s ≤ localizationAwayMap A (s * t) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | hx)
  · have hinv : s⁻¹ = t * (s * t)⁻¹ := by
      rw [mul_inv, mul_left_comm, mul_inv_cancel₀ ht0Impl, mul_one]
    rw [SetLike.mem_coe, hinv]
    exact Subalgebra.mul_mem _ (aBound_6 A _ ht) (algebraMapMembership_7 A _)
  · exact aBound_6 A _ hx

private theorem mulIdentity_1244 {A : Subalgebra k K} {s t : K} (hs : s ∈ A) (ht : t ∈ A) (hs0 : s ≠ 0)
    (ht0Impl : t ≠ 0) : localizationAwayMap (localizationAwayMap A s) t = localizationAwayMap A (s * t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [mul_comm]
      exact mulBoundInProof_387 hs hs0 (algebraMapMembership_7 A t)
    · exact mulBoundInProof_387 ht ht0Impl hx
  · refine Algebra.adjoin_le ?_
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe, mul_inv]
      exact Subalgebra.mul_mem _ (aBound_6 _ _ (algebraMapMembership_7 A s)) (algebraMapMembership_7 _ t)
    · exact aBound_6 _ _ (aBound_6 A s hx)

private theorem valueNeZero_153 {A : Subalgebra k K} (q : PrimeSpectrum A) {t : A}
    (ht : t ∉ q.asIdeal) : (t : K) ≠ 0 := fun h =>
  ht (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private theorem tNotMemAsIdeal {A : Subalgebra k K} (q : PrimeSpectrum A) {ι : Type}
    [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ asIdealInProof A q) :
    ∃ t : A, t ∉ q.asIdeal ∧ ∀ i, f i ∈ localizationAwayMap A t := by
  classical
  choose s hs hsfImpl using hf
  have hprodImpl : ∏ i, s i ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hs i hi
  refine ⟨∏ i, s i, hprodImpl, fun i => ?_⟩
  have hA : ((∏ j, s j : A) : K) * f i ∈ A := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), MulMemClass.coe_mul,
      mul_comm ((s i : A) : K), mul_assoc]
    exact Subalgebra.mul_mem _ (Subtype.mem _) (hsfImpl i)
  have hNeInProof := valueNeZero_153 q hprodImpl
  have hfi : f i = ((∏ j, s j : A) : K) * f i * ((∏ j, s j : A) : K)⁻¹ := by
    field_simp
  rw [hfi]
  exact Subalgebra.mul_mem _ (aBound_6 A _ hA) (algebraMapMembership_7 A _)

private theorem FilterCondition_2.FilterConditionCondition_15.mono {P : FilterCondition_2 K} {S T : Set K} (hST : S ⊆ T) {n : ℕ}
    {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len} (h : P.FilterConditionCondition_15 S z a l) :
    P.FilterConditionCondition_15 T z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨fun i => ⟨(h1 i).1, fun j => hST ((h1 i).2 j)⟩, h2.imp (fun h => hST h) (fun h => hST h),
    hST h3, hST h4⟩

private theorem FilterCondition_2.FilterConditionCondition_15.specEqQ {A : Subalgebra k K} (q : PrimeSpectrum A)
    {P : FilterCondition_2 K} {n : ℕ} {z : Fin n → K} {a : Fin n → ℕ} {l : Fin 5 → Fin P.len}
    (h : P.FilterConditionCondition_15 (asIdealInProof A q) z a l) : ∃ t : A, t ∉ q.asIdeal ∧ P.FilterConditionCondition_15 (localizationAwayMap A t) z a l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨v, hvImpl, hvSImpl⟩ : ∃ v, (v = P.w 4 (l 4) ∨ v = (P.w 4 (l 4))⁻¹) ∧ v ∈ asIdealInProof A q := by
    rcases h2 with h2 | h2
    · exact ⟨_, Or.inl rfl, h2⟩
    · exact ⟨_, Or.inr rfl, h2⟩
  obtain ⟨t, ht, hmem⟩ := tNotMemAsIdeal q
    (Sum.elim (fun p : Fin 5 × Fin P.len => P.w p.1 p.2 / P.w p.1 (l p.1))
      ![v, P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i, (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2))])
    (by
      rintro (⟨i, j⟩ | m)
      · exact (h1 i).2 j
      · fin_cases m
        · exact hvSImpl
        · exact h3
        · exact h4)
  refine ⟨t, ht, fun i => ⟨(h1 i).1, fun j => hmem (Sum.inl (i, j))⟩, ?_, hmem (Sum.inr 1),
    hmem (Sum.inr 2)⟩
  rcases hvImpl with rfl | rfl
  · exact Or.inl (hmem (Sum.inr 0))
  · exact Or.inr (hmem (Sum.inr 0))

end

theorem lenInProof_6 : ArithmeticConeCondition_2 := by
  intro h hloc k K _ _ _ _ n P hY hn hP hdom
  obtain ⟨Y, hAppendInProof_2⟩ := hloc k K n P hY hn hP hdom
  obtain ⟨M, N, w, s, hw0, htop, hCocycles, hch⟩ := h.cocyclesInProof_3 k K Y
    (fun R => ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len),
      CommGroupTopologicalSpaceOpenData (![0, 1] : Fin (0 + 2) → K) R z 0 ∧ P.FilterConditionCondition_15 R z a l) fun b q hq => by
      obtain ⟨hsmImpl, hlocal⟩ := hAppendInProof_2 b
      obtain ⟨z, a, l, hz, elimSym_2⟩ := hlocal q hq
      obtain ⟨u, hu, hzu⟩ := h.cardBound k K n (0 + 2) ![0, 1] (Y.chartImpl b) q z 0
        (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩) hz
      obtain ⟨t, ht, hft⟩ := elimSym_2.specEqQ q
      have hu0 := valueNeZero_153 q hu
      have ht0Impl := valueNeZero_153 q ht
      have hut : ((u * t : Y.chartImpl b) : K) = u * t := rfl
      refine ⟨u * t, fun hmul => (q.isPrime.mem_or_mem hmul).elim hu ht, z, a, l, ⟨?_, ?_⟩, ?_⟩
      · exact (h.away k K (Y.chartImpl b) _ (u * t).2 (hut ▸ mul_ne_zero hu0 ht0Impl)).2.1 hsmImpl
      · rw [hut, ← mulIdentity_1244 u.2 t.2 hu0 ht0Impl]
        exact (h.away k K (localizationAwayMap (Y.chartImpl b) u) t (aBound_6 _ _ t.2) ht0Impl).2.2 n (0 + 2) ![0, 1] z 0 hzu
      · rw [hut, mul_comm]
        exact hft.mono fun x hx => mulBoundInProof_387 u.2 hu0 hx
  obtain ⟨ζ, hSpanBound_3, hValueNonneg_2, hSpanBound_4, hAnalyticOrderNatAt_3⟩ := h.spanBound_3 k K (Fin (M + 1)) n w 0 hn (by simp [hw0])
    (by simpa [hw0] using htop)
  obtain ⟨D, hD⟩ := (h.aevalEqPolynomial k K n).1 _ hSpanBound_4
  choose z a l hza using fun b => (hch b).2
  have : Nonempty (Fin N) := by
    obtain ⟨j, -⟩ := hCocycles 0 ⊤ fun _ => ValuationSubring.mem_top _
    exact ⟨j⟩
  have hIntermediateFieldIdentity_6 : ∀ i, DominatesImpl k ζ (Fin.append ζ w i) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact fun O _ => ⟨j, le_rfl⟩
    · simpa only [Fin.append_right] using hAnalyticOrderNatAt_3 j
  have hMulMemAdjoin : ∀ i, DominatesImpl k (w ∘ s) (Fin.append ζ w i) := by
    intro i
    refine dominatesInProof hCocycles ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hSpanBound_3 j
    · rw [Fin.append_right]
      exact Submodule.subset_span (Set.mem_range_self (f := w) j)
  have hr : ∀ b, insertDistinct_2 k (fun i => Fin.append ζ w i / ζ 0)
      (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) = insertDistinct_2 k w (w (s b)) := by
    intro b
    rw [← insertDistinctIdentity w ζ hSpanBound_3 (w (s b))]
    unfold insertDistinct_2
    congr 2
    funext i
    simp only [Fin.append_right, div_div_div_cancel_right₀ hValueNonneg_2]
  refine ⟨{
    M := n + 1 + (M + 1)
    N := N
    w := fun i => Fin.append ζ w i / ζ 0
    o := Fin.castAdd (M + 1)
    s := fun b => Fin.natAdd (n + 1) (s b)
    z := z
    a := fun _ => 0
    D := D
    one := by simp only [Fin.append_left]; exact div_self hValueNonneg_2
    basis := by simpa only [Fin.append_left] using hSpanBound_4
    dual := fun i j => by simpa only [Fin.append_left] using hD i j
    ne := fun b => div_ne_zero (by simpa only [Fin.append_right] using (hch b).1) hValueNonneg_2
    top := by
      rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h1 : w i / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) i, by simp⟩
      have h2 : 1 / ζ 0 ∈ IntermediateField.adjoin k (Set.range fun i => Fin.append ζ w i / ζ 0) :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.natAdd (n + 1) 0, by simp [hw0]⟩
      have h3 := IntermediateField.div_mem _ h1 h2
      rwa [div_div_div_cancel_right₀ hValueNonneg_2, div_one] at h3
    dom := fun i => ⟨by
        convert dominatesGt (hIntermediateFieldIdentity_6 i) (ζ 0) using 1
        funext j
        simp,
      by
        convert dominatesGt (hMulMemAdjoin i) (ζ 0) using 1
        funext j
        simp⟩
    chartImpl := fun b => by
      obtain ⟨hc, -⟩ := hza b
      rw [hr b]
      exact hc }, a, l, fun b => ?_⟩
  change P.FilterConditionCondition_15 (insertDistinct_2 k (fun i => Fin.append ζ w i / ζ 0)
    (Fin.append ζ w (Fin.natAdd (n + 1) (s b)) / ζ 0) : Set K) (z b) (a b) (l b)
  rw [hr b]
  exact (hza b).2

end Arithmetic.MilnorWood.Cone
