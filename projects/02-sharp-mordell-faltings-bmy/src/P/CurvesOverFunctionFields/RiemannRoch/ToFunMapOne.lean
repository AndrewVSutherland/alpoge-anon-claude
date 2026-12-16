import P.CurvesOverFunctionFields.RepartitionDuality.GenusConditionCondition

namespace Arithmetic.FunctionFieldCurves

open scoped Classical

namespace LaurentCsSupOfNotBddAboveTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def submonoidGtSum {ι : Type} (z : F) (s : Finset ι) (e : ι → ℤ) (d : ι → k) : F :=
  ∑ j ∈ s, algebraMap k F (d j) * z ^ e j

private noncomputable def laurentSeries_8 {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    LaurentSeries k :=
  ∑ j ∈ s, HahnSeries.single (e j) (d j)

private def DegreeCoeffCondition_3 (n : ℤ) (x : LaurentSeries k) : Prop := ∀ i < n, x.coeff i = 0

section Laurent

private lemma laurentSeriesEqSum {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) (i : ℤ) :
    (laurentSeries_8 s e d).coeff i = ∑ j ∈ s with e j = i, d j := by
  rw [laurentSeries_8, HahnSeries.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single]
  by_cases h : e j = i
  · simp [h]
  · simp [h, Ne.symm h]

private lemma laurentSeries_7 {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ}
    (h : ∀ j ∈ s, m ≤ e j) : DegreeCoeffCondition_3 m (laurentSeries_8 s e d) := by
  intro i hi
  rw [laurentSeriesEqSum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  have := h j hj.1
  omega

private lemma ltOfLtOfLe_7 {m n : ℤ} {x : LaurentSeries k} (hmn : m ≤ n) (h : DegreeCoeffCondition_3 n x) :
    DegreeCoeffCondition_3 m x := fun i hi => h i (lt_of_lt_of_le hi hmn)

private lemma hahnSeriesCoeffAdd_2 {n : ℤ} {x y : LaurentSeries k} (hx : DegreeCoeffCondition_3 n x)
    (hy : DegreeCoeffCondition_3 n y) : DegreeCoeffCondition_3 n (x + y) := fun i hi => by
  rw [HahnSeries.coeff_add, hx i hi, hy i hi, add_zero]

private lemma hahnSeriesCoeffSub_3 {n : ℤ} {x y : LaurentSeries k} (hx : DegreeCoeffCondition_3 n x)
    (hy : DegreeCoeffCondition_3 n y) : DegreeCoeffCondition_3 n (x - y) := fun i hi => by
  rw [HahnSeries.coeff_sub, hx i hi, hy i hi, sub_zero]

private lemma hahnSeriesCoeffMul_3 {m n : ℤ} {x y : LaurentSeries k} (hx : DegreeCoeffCondition_3 m x)
    (hy : DegreeCoeffCondition_3 n y) : DegreeCoeffCondition_3 (m + n) (x * y) := by
  intro i hi
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  rw [HahnSeries.mem_support] at hp1 hp2
  have h1 : m ≤ p.1 := not_lt.1 fun h => hp1 (hx _ h)
  have h2 : n ≤ p.2 := not_lt.1 fun h => hp2 (hy _ h)
  omega

private lemma xEqY_80 {x y : LaurentSeries k} (h : ∀ N, DegreeCoeffCondition_3 N (x - y)) : x = y := by
  ext i
  have := h (i + 1) i (lt_add_one i)
  rwa [HahnSeries.coeff_sub, sub_eq_zero] at this

private lemma laurentSeriesIdentity_13 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentSeries_8 s e d * laurentSeries_8 t e' d' =
      laurentSeries_8 (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [laurentSeries_8, Finset.sum_mul_sum, Finset.sum_product, HahnSeries.single_mul_single]

private lemma laurentSeriesIdentity_9 {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    laurentSeries_8 s e d + laurentSeries_8 t e' d' =
      laurentSeries_8 (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [laurentSeries_8, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

end Laurent

variable (P : PlaceImpl k F)

section FiniteDimensionalSubalgebraCondition

private lemma valuationEqWithZero : P.valuationIdentity 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.sSupIsLocalRing 0 = 0 := by
    unfold PlaceImpl.sSupIsLocalRing
    rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
    rfl
  simp [PlaceImpl.valuationIdentity, h0]

private lemma zNeZero_2 {z : F} (hz : P.valuationIdentity z = 1) : z ≠ 0 := by
  rintro rfl
  rw [valuationEqWithZero] at hz
  exact zero_ne_one hz

private lemma leTransInProof {m n : ℤ} {a : F} (hmn : m ≤ n) (h : P.oneLeFinrank n a) : P.oneLeFinrank m a := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hmn h)

variable [IrreducibleSubmoduleCondition k F]

private lemma valuationIdentityIffExp (hC : PlaceValuationIdentityCondition_3) : P.valuationIdentity 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuationIdentityIdentity (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) {z : F} (hz : P.valuationIdentity z = 1) (n : ℤ) :
    P.valuationIdentity (z ^ n) = n := by
  have hz0Impl := zNeZero_2 P hz
  have hnatImpl : ∀ m : ℕ, P.valuationIdentity (z ^ m) = m := by
    intro m
    induction m with
    | zero => simpa using valuationIdentityIffExp P hC
    | succ m ih =>
      rw [pow_succ, hM k F P _ _ (pow_ne_zero _ hz0Impl) hz0Impl, ih, hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using hnatImpl m
  · have h1 : z ^ (-(m : ℤ)) * z ^ m = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hz0Impl)]
    have h2 := hM k F P (z ^ (-(m : ℤ))) (z ^ m) (zpow_ne_zero _ hz0Impl) (pow_ne_zero _ hz0Impl)
    rw [h1, valuationIdentityIffExp P hC, hnatImpl] at h2
    omega

private lemma algebraMapInProof_3 (hM : PlaceValuationIdentityCondition_2) {m n : ℤ} {a b : F} (ha : P.oneLeFinrank m a) (hb : P.oneLeFinrank n b) :
    P.oneLeFinrank (m + n) (a * b) := by
  by_cases a0 : a = 0
  · exact Or.inl (by simp [a0])
  by_cases b0Impl : b = 0
  · exact Or.inl (by simp [b0Impl])
  right
  rw [hM k F P a b a0 b0Impl]
  have h1 := ha.resolve_left a0
  have h2 := hb.resolve_left b0Impl
  omega

private lemma algebraMapInProof_143 (hC : PlaceValuationIdentityCondition_3) (c : k) : P.oneLeFinrank 0 (algebraMap k F c) := by
  by_cases c0 : c = 0
  · exact Or.inl (by simp [c0])
  · exact Or.inr (hC k F P c c0).ge

private lemma valuationIdentity_120 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) {z : F} (hz : P.valuationIdentity z = 1) (n : ℤ) :
    P.oneLeFinrank n (z ^ n) := by
  exact Or.inr (valuationIdentityIdentity P hM hC hz n).ge

private lemma sumMembership (hA : PlaceCondition) {ι : Type} {n : ℤ} (s : Finset ι) (x : ι → F)
    (h : ∀ j ∈ s, P.oneLeFinrank n (x j)) : P.oneLeFinrank n (∑ j ∈ s, x j) := by
  exact Finset.sum_induction x (P.oneLeFinrank n) (fun a b ha hb => hA k F P n a b ha hb) (Or.inl rfl) h

private lemma sumMembershipAlgebraMap_2 (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {z : F} (hz : P.valuationIdentity z = 1)
    {ι : Type} {s : Finset ι} {e : ι → ℤ} (d : ι → k) {m : ℤ} (h : ∀ j ∈ s, m ≤ e j) :
    P.oneLeFinrank m (submonoidGtSum z s e d) := by
  refine sumMembership P hA s _ fun j hj => ?_
  have := algebraMapInProof_3 P hM (algebraMapInProof_143 P hC (d j)) (valuationIdentity_120 P hM hC hz (e j))
  rw [zero_add] at this
  exact leTransInProof P (h j hj) this

private lemma powIdentity_357 (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) {z : F} (hz : P.valuationIdentity z = 1) {N : ℤ}
    {a : F} (ha : P.oneLeFinrank N a) : ∃ g, P.oneLeFinrank 0 g ∧ a = z ^ N * g := by
  have hz0Impl := zNeZero_2 P hz
  refine ⟨z ^ (-N) * a, ?_, ?_⟩
  · have := algebraMapInProof_3 P hM (valuationIdentity_120 P hM hC hz (-N)) ha
    rwa [neg_add_cancel] at this
  · rw [← mul_assoc, ← zpow_add₀ hz0Impl, add_neg_cancel, zpow_zero, one_mul]

end FiniteDimensionalSubalgebraCondition

private lemma mulEqAdd_80 {z : F} (hz : z ≠ 0) {ι κ : Type} (s : Finset ι) (t : Finset κ)
    (e : ι → ℤ) (e' : κ → ℤ) (d : ι → k) (d' : κ → k) :
    submonoidGtSum z s e d * submonoidGtSum z t e' d' =
      submonoidGtSum z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2) := by
  simp only [submonoidGtSum, Finset.sum_mul_sum, Finset.sum_product, map_mul, zpow_add₀ hz]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma addEqDisjSum (z : F) {ι κ : Type} (s : Finset ι) (t : Finset κ) (e : ι → ℤ) (e' : κ → ℤ)
    (d : ι → k) (d' : κ → k) :
    submonoidGtSum z s e d + submonoidGtSum z t e' d' =
      submonoidGtSum z (s.disjSum t) (Sum.elim e e') (Sum.elim d d') := by
  simp only [submonoidGtSum, Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr]

private lemma coeffEqAeval_6 (z f : F) (i : ℤ) : (P.powerSeriesExpand z f).coeff i = P.aevalEqZero_4 z i f := by
  have h : (Function.support fun i => P.aevalEqZero_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.valuationIdentity f, fun i hi => ?_⟩).isPWO
    by_contra hlt
    exact hi (by simp [PlaceImpl.aevalEqZero_4, not_le.1 hlt])
  unfold PlaceImpl.powerSeriesExpand
  simp only [h, ↓reduceDIte]

private lemma valuationIdentity_167 (z f : F) : DegreeCoeffCondition_3 (P.valuationIdentity f) (P.powerSeriesExpand z f) := by
  intro i hi
  rw [coeffEqAeval_6]
  simp [PlaceImpl.aevalEqZero_4, hi]

variable [IrreducibleSubmoduleCondition k F]

private lemma sumIdentity_747 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {z : F}
    (hz : P.valuationIdentity z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F} {N : ℤ}
    (h : P.oneLeFinrank N (f - submonoidGtSum z s e d)) (i : ℤ) (hi : i < N) :
    P.aevalEqZero_4 z i f = ∑ j ∈ s with e j = i, d j := by
  obtain ⟨m0, hm0⟩ := (s.image e).bddBelow
  have hCastNeZeroDistinct : ∀ j ∈ s, m0 ≤ e j := fun j hj =>
    hm0 (Finset.mem_coe.2 (Finset.mem_image_of_mem e hj))
  obtain ⟨c, hc⟩ : ∃ c : ℤ → k, ∀ i, c i = ∑ j ∈ s with e j = i, d j := ⟨_, fun _ => rfl⟩
  have hsplit : submonoidGtSum z s e d = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) +
      ∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j := by
    rw [submonoidGtSum, ← Finset.sum_filter_add_sum_filter_not s (fun j => e j < N)]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun j => e j < N))
      (t := Finset.Ico (min N m0) N) (g := e) ?_]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      rw [hc, map_sum, Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun j _ => ?_) fun j hj => ?_
      · exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      · rw [(Finset.mem_filter.1 hj).2]
    · intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Ico]
      exact ⟨le_trans (min_le_right _ _) (hCastNeZeroDistinct j hj.1), hj.2⟩
  have hrestImpl : P.oneLeFinrank N (∑ j ∈ s with ¬ e j < N, algebraMap k F (d j) * z ^ e j) := by
    refine sumMembership P hA _ _ fun j hj => ?_
    have := algebraMapInProof_3 P hM (algebraMapInProof_143 P hC (d j)) (valuationIdentity_120 P hM hC hz (e j))
    rw [zero_add] at this
    exact leTransInProof P (not_lt.1 (Finset.mem_filter.1 hj).2) this
  obtain ⟨g, hg, hgeqImpl⟩ := powIdentity_357 P hM hC hz (hA k F P N _ _ h hrestImpl)
  have hfeq : f = (∑ i ∈ Finset.Ico (min N m0) N, algebraMap k F (c i) * z ^ i) + z ^ N * g := by
    rw [← hgeqImpl, hsplit]
    ring
  obtain ⟨hlowImpl, hmid⟩ := hU k F P z f g (min N m0) N c hz hg (min_le_left _ _) hfeq
  rw [← hc]
  by_cases himImpl : i < min N m0
  · rw [hlowImpl i himImpl, hc]
    symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := hCastNeZeroDistinct j (Finset.mem_filter.1 hj).1
    have h2 := (Finset.mem_filter.1 hj).2
    have h3 : min N m0 ≤ m0 := min_le_right _ _
    omega
  · exact hmid i (Finset.mem_Ico.2 ⟨not_lt.1 himImpl, hi⟩)

private lemma laurentSeries_9 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {z : F} (hz : P.valuationIdentity z = 1) {ι : Type} {s : Finset ι} {e : ι → ℤ} {d : ι → k} {f : F}
    {N : ℤ} (h : P.oneLeFinrank N (f - submonoidGtSum z s e d)) :
    DegreeCoeffCondition_3 N (P.powerSeriesExpand z f - laurentSeries_8 s e d) := by
  intro i hi
  rw [HahnSeries.coeff_sub, coeffEqAeval_6, laurentSeriesEqSum, sumIdentity_747 P hU hM hA hC hz h i hi,
    sub_self]

private lemma laurentSeriesIdentity_10 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3) {z : F}
    (hz : P.valuationIdentity z = 1) {ι : Type} (s : Finset ι) (e : ι → ℤ) (d : ι → k) :
    P.powerSeriesExpand z (submonoidGtSum z s e d) = laurentSeries_8 s e d := by
  refine xEqY_80 fun N => laurentSeries_9 P hU hM hA hC hz ?_
  rw [sub_self]
  exact Or.inl rfl

private lemma valuationIdentityLeSub (hM : PlaceValuationIdentityCondition_2) (hC : PlaceValuationIdentityCondition_3) (hV : PlaceAlgebraMapCondition) {z : F} (hz : P.valuationIdentity z = 1)
    (f : F) (N : ℤ) : ∃ (s : Finset ℕ) (e : ℕ → ℤ) (d : ℕ → k),
      (∀ j ∈ s, P.valuationIdentity f ≤ e j) ∧ P.oneLeFinrank N (f - submonoidGtSum z s e d) := by
  have hz0Impl := zNeZero_2 P hz
  have key : ∀ n : ℕ, P.oneLeFinrank 0 (P.polynomialMvPolynomial_17 z f n) ∧
      f - submonoidGtSum z (Finset.range n) (fun j => P.valuationIdentity f + j) (fun j => P.val (P.polynomialMvPolynomial_17 z f j)) =
        z ^ (P.valuationIdentity f + n) * P.polynomialMvPolynomial_17 z f n := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · show P.oneLeFinrank 0 (f * z ^ (-P.valuationIdentity f))
        by_cases pairIdentity : f = 0
        · exact Or.inl (by simp [pairIdentity])
        · have := algebraMapInProof_3 P hM (Or.inr le_rfl : P.oneLeFinrank (P.valuationIdentity f) f) (valuationIdentity_120 P hM hC hz (-P.valuationIdentity f))
          rwa [add_neg_cancel] at this
      · simp only [submonoidGtSum, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, add_zero]
        show f = z ^ P.valuationIdentity f * (f * z ^ (-P.valuationIdentity f))
        rw [mul_comm, mul_assoc, ← zpow_add₀ hz0Impl, neg_add_cancel, zpow_zero, mul_one]
    | succ n ih =>
      obtain ⟨hr, heq⟩ := ih
      refine ⟨?_, ?_⟩
      · show P.oneLeFinrank 0 ((P.polynomialMvPolynomial_17 z f n - algebraMap k F (P.val (P.polynomialMvPolynomial_17 z f n))) / z)
        rw [div_eq_mul_inv, ← zpow_neg_one]
        have := algebraMapInProof_3 P hM (hV k F P _ hr) (valuationIdentity_120 P hM hC hz (-1))
        rwa [add_neg_cancel] at this
      · have hs : submonoidGtSum z (Finset.range (n + 1)) (fun j => P.valuationIdentity f + j)
            (fun j => P.val (P.polynomialMvPolynomial_17 z f j)) =
            submonoidGtSum z (Finset.range n) (fun j => P.valuationIdentity f + j) (fun j => P.val (P.polynomialMvPolynomial_17 z f j)) +
              algebraMap k F (P.val (P.polynomialMvPolynomial_17 z f n)) * z ^ (P.valuationIdentity f + n) := by
          simp only [submonoidGtSum, Finset.sum_range_succ]
        rw [hs, ← sub_sub, heq]
        show _ = z ^ (P.valuationIdentity f + ((n + 1 : ℕ) : ℤ)) *
          ((P.polynomialMvPolynomial_17 z f n - algebraMap k F (P.val (P.polynomialMvPolynomial_17 z f n))) / z)
        rw [Nat.cast_succ, ← add_assoc, zpow_add_one₀ hz0Impl]
        field_simp
  refine ⟨Finset.range (N - P.valuationIdentity f).toNat, fun j => P.valuationIdentity f + j, fun j => P.val (P.polynomialMvPolynomial_17 z f j),
    fun j _ => by dsimp only; omega, ?_⟩
  obtain ⟨hr, heq⟩ := key (N - P.valuationIdentity f).toNat
  rw [heq]
  have := algebraMapInProof_3 P hM (valuationIdentity_120 P hM hC hz (P.valuationIdentity f + (N - P.valuationIdentity f).toNat)) hr
  rw [add_zero] at this
  exact leTransInProof P (by omega) this

private lemma addIdentity_969 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hV : PlaceAlgebraMapCondition) {z : F} (hz : P.valuationIdentity z = 1) (f g : F) :
    P.powerSeriesExpand z (f + g) = P.powerSeriesExpand z f + P.powerSeriesExpand z g := by
  refine xEqY_80 fun N => ?_
  obtain ⟨s, e, d, -, hf⟩ := valuationIdentityLeSub P hM hC hV hz f N
  obtain ⟨t, e', d', -, hg⟩ := valuationIdentityLeSub P hM hC hV hz g N
  have hfg : P.oneLeFinrank N (f + g - submonoidGtSum z (s.disjSum t) (Sum.elim e e') (Sum.elim d d')) := by
    rw [← addEqDisjSum]
    have := hA k F P N _ _ hf hg
    rwa [show f - submonoidGtSum z s e d + (g - submonoidGtSum z t e' d') =
      f + g - (submonoidGtSum z s e d + submonoidGtSum z t e' d') by ring] at this
  have h3 := laurentSeries_9 P hU hM hA hC hz hfg
  rw [← laurentSeriesIdentity_9] at h3
  have key : ∀ A B C S T : LaurentSeries k,
      A - (B + C) = (A - (S + T)) - ((B - S) + (C - T)) := by
    intros
    ring
  rw [key _ _ _ (laurentSeries_8 s e d) (laurentSeries_8 t e' d')]
  exact hahnSeriesCoeffSub_3 h3 (hahnSeriesCoeffAdd_2 (laurentSeries_9 P hU hM hA hC hz hf)
    (laurentSeries_9 P hU hM hA hC hz hg))

private lemma mulIdentity_857 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    (hV : PlaceAlgebraMapCondition) {z : F} (hz : P.valuationIdentity z = 1) (f g : F) :
    P.powerSeriesExpand z (f * g) = P.powerSeriesExpand z f * P.powerSeriesExpand z g := by
  refine xEqY_80 fun N => ?_
  have hz0Impl := zNeZero_2 P hz
  obtain ⟨s, e, d, constantZeroNumberField, hf⟩ := valuationIdentityLeSub P hM hC hV hz f (N - min (P.valuationIdentity f) (P.valuationIdentity g))
  obtain ⟨t, e', d', -, hg⟩ := valuationIdentityLeSub P hM hC hV hz g (N - min (P.valuationIdentity f) (P.valuationIdentity g))
  have hfg : P.oneLeFinrank N (f * g -
      submonoidGtSum z (s ×ˢ t) (fun p => e p.1 + e' p.2) (fun p => d p.1 * d' p.2)) := by
    rw [← mulEqAdd_80 hz0Impl]
    have e1 := leTransInProof P (show N ≤ N - min (P.valuationIdentity f) (P.valuationIdentity g) + P.valuationIdentity g by omega) (algebraMapInProof_3 P hM hf (Or.inr le_rfl : P.oneLeFinrank (P.valuationIdentity g) g))
    have e2 := leTransInProof P (show N ≤ P.valuationIdentity f + (N - min (P.valuationIdentity f) (P.valuationIdentity g)) by omega) (algebraMapInProof_3 P hM (sumMembershipAlgebraMap_2 P hM hA hC hz d constantZeroNumberField) hg)
    have := hA k F P N _ _ e1 e2
    rwa [show (f - submonoidGtSum z s e d) * g + submonoidGtSum z s e d * (g - submonoidGtSum z t e' d') =
      f * g - submonoidGtSum z s e d * submonoidGtSum z t e' d' by ring] at this
  have h3 := laurentSeries_9 P hU hM hA hC hz hfg
  rw [← laurentSeriesIdentity_13] at h3
  have h1 := ltOfLtOfLe_7 (show N ≤ N - min (P.valuationIdentity f) (P.valuationIdentity g) + P.valuationIdentity g by omega)
    (hahnSeriesCoeffMul_3 (laurentSeries_9 P hU hM hA hC hz hf) (valuationIdentity_167 P z g))
  have h2 := ltOfLtOfLe_7 (show N ≤ P.valuationIdentity f + (N - min (P.valuationIdentity f) (P.valuationIdentity g)) by omega)
    (hahnSeriesCoeffMul_3 (laurentSeries_7 d constantZeroNumberField) (laurentSeries_9 P hU hM hA hC hz hg))
  have key : ∀ A B C S T : LaurentSeries k,
      A - B * C = (A - S * T) - ((B - S) * C + S * (C - T)) := by
    intros
    ring
  rw [key _ _ _ (laurentSeries_8 s e d) (laurentSeries_8 t e' d')]
  exact hahnSeriesCoeffSub_3 h3 (hahnSeriesCoeffAdd_2 h1 h2)

private lemma algebraMapIdentity_219 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {z : F} (hz : P.valuationIdentity z = 1) (c : k) :
    P.powerSeriesExpand z (algebraMap k F c) = algebraMap k (LaurentSeries k) c := by
  have h := laurentSeriesIdentity_10 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 0) (fun _ => c)
  simp only [submonoidGtSum, laurentSeries_8, Finset.sum_singleton, zpow_zero, mul_one] at h
  rw [h, LaurentSeries.algebraMap_apply, HahnSeries.C_apply]

private lemma hahnSeriesIdentity_11 (hU : PlaceValuationIdentityCondition_10) (hM : PlaceValuationIdentityCondition_2) (hA : PlaceCondition) (hC : PlaceValuationIdentityCondition_3)
    {z : F} (hz : P.valuationIdentity z = 1) : P.powerSeriesExpand z z = HahnSeries.single (1 : ℤ) (1 : k) := by
  have h := laurentSeriesIdentity_10 P hU hM hA hC hz ({()} : Finset Unit) (fun _ => 1) (fun _ => (1 : k))
  simpa [submonoidGtSum, laurentSeries_8] using h

end LaurentCsSupOfNotBddAboveTheory

open LaurentCsSupOfNotBddAboveTheory in
theorem toFunMapOne_4 : PlaceConditionCondition_39 := by
  intro _ hU hM hA hC _ hV k F _ _ _ _ P z hz
  refine ⟨{ toFun := P.powerSeriesExpand z
            map_one' := ?_
            map_mul' := mulIdentity_857 P hU hM hA hC hV hz
            map_zero' := ?_
            map_add' := addIdentity_969 P hU hM hA hC hV hz
            commutes' := algebraMapIdentity_219 P hU hM hA hC hz }, fun _ => rfl,
    hahnSeriesIdentity_11 P hU hM hA hC hz⟩
  · simpa using algebraMapIdentity_219 P hU hM hA hC hz 1
  · simpa using algebraMapIdentity_219 P hU hM hA hC hz 0

end Arithmetic.FunctionFieldCurves
