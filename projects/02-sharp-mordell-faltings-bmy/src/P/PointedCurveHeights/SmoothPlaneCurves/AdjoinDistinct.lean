import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.RegularGeneratorsTheory
open GenusImpl GenusImpl.NormalForms

section Regular

variable {R : Type} [CommRing R]

private def mvPolynomialInProof_60 (l : Fin 3 → R) : SubfieldWittVectorCondition R := ∑ i, C (l i) * MvPolynomial.X i

private lemma mvPolynomialIsHomogeneous_60 (l : Fin 3 → R) (m : ℕ) : (mvPolynomialInProof_60 l ^ m).IsHomogeneous m := by
  have h : (mvPolynomialInProof_60 l).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i
  simpa using h.pow m

private lemma mvPolynomialEqAeval_10 (l : Fin 3 → R) (X : Fin 3 → R⸨X⸩) :
    aeval X (mvPolynomialInProof_60 l) = ∑ i, l i • X i := by
  simp only [mvPolynomialInProof_60, map_sum, map_mul, aeval_C, aeval_X]
  exact Finset.sum_congr rfl fun i _ => (algebraMapIdentity_7 _ _).symm

private lemma mvPolynomialAddComm {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : RelIndexCondition X y) (hz : RelIndexCondition X z) :
    RelIndexCondition X (y + z) := by
  intro l hl
  obtain ⟨n, H, hH, fractionInProof⟩ := hy l hl
  obtain ⟨m, K, hK, hAdjoinMembership_2⟩ := hz l hl
  refine ⟨n + m, H * mvPolynomialInProof_60 l ^ m + K * mvPolynomialInProof_60 l ^ n, ?_, ?_⟩
  · refine (hH.mul (mvPolynomialIsHomogeneous_60 l m)).add ?_
    rw [add_comm]
    exact hK.mul (mvPolynomialIsHomogeneous_60 l n)
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, mvPolynomialEqAeval_10, ← fractionInProof, ← hAdjoinMembership_2]
    ring

private lemma mapMul_4 {X : Fin 3 → R⸨X⸩} {y z : R⸨X⸩} (hy : RelIndexCondition X y) (hz : RelIndexCondition X z) :
    RelIndexCondition X (y * z) := by
  intro l hl
  obtain ⟨n, H, hH, fractionInProof⟩ := hy l hl
  obtain ⟨m, K, hK, hAdjoinMembership_2⟩ := hz l hl
  refine ⟨n + m, H * K, hH.mul hK, ?_⟩
  rw [map_mul, ← fractionInProof, ← hAdjoinMembership_2]
  ring

private lemma algebraMapInProof_135 (X : Fin 3 → R⸨X⸩) (r : R) : RelIndexCondition X (algebraMap R R⸨X⸩ r) := by
  intro l _
  exact ⟨0, C r, isHomogeneous_C _ r, by simp⟩

private def subalgebraMvPowerSeries (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | RelIndexCondition X y}
  mul_mem' := mapMul_4
  add_mem' := mvPolynomialAddComm
  algebraMap_mem' := algebraMapInProof_135 X

private lemma adjoinLe {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (h : y ∈ funcGtCardIdentity X) : RelIndexCondition X y :=
  Algebra.adjoin_le (S := subalgebraMvPowerSeries X) (fun _ h => h) h

end Regular


section FiniteDimensionalSubalgebraCondition

variable {E : Type} [Field E]

private def CoeffCondition_33 (o : ℤ) (a : E) (y : E⸨X⸩) : Prop := y.coeff o = a ∧ ∀ n < o, y.coeff n = 0

private lemma CoeffCondition_33.eq {o : ℤ} {a : E} {y : E⸨X⸩} (h : CoeffCondition_33 o a y) (ha : a ≠ 0) :
    y ≠ 0 ∧ y.order = o ∧ y.leadingCoeff = a := by
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hle : y.order ≤ o := HahnSeries.order_le_of_coeff_ne_zero (h.1.symm ▸ ha)
  have hgeImpl : o ≤ y.order := by
    by_contra hlt
    exact hy (HahnSeries.coeff_order_eq_zero.1 (h.2 _ (lt_of_not_ge hlt)))
  have ho : y.order = o := le_antisymm hle hgeImpl
  exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h.1]⟩

private lemma coeffConditionOrder (y : E⸨X⸩) : CoeffCondition_33 y.order y.leadingCoeff y :=
  ⟨HahnSeries.leadingCoeff_eq.symm, fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩

private lemma CoeffCondition_33.mul {o o' : ℤ} {a b : E} {y z : E⸨X⸩} (hy : CoeffCondition_33 o a y) (hz : CoeffCondition_33 o' b z) (ha : a ≠ 0)
    (hb : b ≠ 0) : CoeffCondition_33 (o + o') (a * b) (y * z) := by
  obtain ⟨hy0, hyo, uniformPoints_2⟩ := hy.eq ha
  obtain ⟨hz0Impl, hzo, hzlImpl⟩ := hz.eq hb
  have h := coeffConditionOrder (y * z)
  rwa [HahnSeries.order_mul hy0 hz0Impl, HahnSeries.leadingCoeff_mul, hyo, hzo, uniformPoints_2, hzlImpl] at h

private lemma CoeffCondition_33.pow {k : ℕ} {y : E⸨X⸩} (hy : CoeffCondition_33 (-(k : ℤ)) 1 y) (j : ℕ) :
    CoeffCondition_33 (-((k * j : ℕ) : ℤ)) 1 (y ^ j) := by
  induction j with
  | zero => exact ⟨by simp, fun n hn => by simp only [Nat.mul_zero, Nat.cast_zero, neg_zero] at hn; simp [HahnSeries.coeff_one, hn.ne]⟩
  | succ j ih =>
    have h := ih.mul hy one_ne_zero one_ne_zero
    have e : (-((k * (j + 1) : ℕ) : ℤ)) = -((k * j : ℕ) : ℤ) + -(k : ℤ) := by push_cast; ring
    rw [mul_one] at h
    rw [pow_succ, e]
    exact h

private lemma CoeffCondition_33.elimSumSumType {o : ℤ} {a : E} {y w : E⸨X⸩} (h : CoeffCondition_33 o a y) (hw : ∀ n ≤ o, w.coeff n = 0) :
    CoeffCondition_33 o a (y + w) :=
  ⟨by rw [HahnSeries.coeff_add, h.1, hw o le_rfl, add_zero], fun n hn => by
    rw [HahnSeries.coeff_add, h.2 n hn, hw n hn.le, add_zero]⟩

private lemma coeffCondition_69 {k : ℕ} {y : E⸨X⸩} (hy : CoeffCondition_2 k y) : CoeffCondition_33 (-(k : ℤ)) 1 y := hy

private lemma coeffConditionNatDegree_2 {k : ℕ} (hk : 0 < k) {y : E⸨X⸩} (hy : CoeffCondition_2 k y) (P : Polynomial E) :
    CoeffCondition_33 (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (Polynomial.aeval y P) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, add_comm]
  simp only [← algebraMapIdentity_7]
  have htop : CoeffCondition_33 (-((k * P.natDegree : ℕ) : ℤ)) P.leadingCoeff (P.coeff P.natDegree • y ^ P.natDegree) := by
    have h := (coeffCondition_69 hy).pow P.natDegree
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_smul, h.1, smul_eq_mul, mul_one, Polynomial.coeff_natDegree]
    · rw [HahnSeries.coeff_smul, h.2 n hn, smul_zero]
  refine htop.elimSumSumType fun n hn => ?_
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : k * j < k * P.natDegree := Nat.mul_lt_mul_of_pos_left (Finset.mem_range.1 hj) hk
  have : ((k * j : ℕ) : ℤ) < ((k * P.natDegree : ℕ) : ℤ) := by exact_mod_cast hj'
  rw [HahnSeries.coeff_smul, ((coeffCondition_69 hy).pow j).2 n (by linarith), smul_zero]

private lemma iEqJ_4 {K : ℕ} (hK : 0 < K) {i j : Fin K} {d d' : ℕ}
    (h : -((K * d : ℕ) : ℤ) + -(((K + 1) * (i : ℕ) : ℕ) : ℤ) = -((K * d' : ℕ) : ℤ) + -(((K + 1) * (j : ℕ) : ℕ) : ℤ)) :
    i = j := by
  push_cast at h
  have hij : ((i : ℕ) : ℤ) - (j : ℕ) = K * ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) := by linear_combination (-1 : ℤ) * h
  have hi : ((i : ℕ) : ℤ) < K := by exact_mod_cast i.2
  have hj : ((j : ℕ) : ℤ) < K := by exact_mod_cast j.2
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  have hm : (d' : ℤ) - d - (i : ℕ) + (j : ℕ) = 0 := by
    rcases lt_trichotomy ((d' : ℤ) - d - (i : ℕ) + (j : ℕ)) 0 with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  rw [hm, mul_zero] at hij
  exact Fin.ext (by omega)

private lemma polynomialNeZero_22 {g : ℕ} (hg : 0 < g) {y z : E⸨X⸩} (hy : CoeffCondition_2 (2 * g) y)
    (hz : CoeffCondition_2 (2 * g + 1) z) (P : Fin (2 * g) → Polynomial E) (hP : ∃ i, P i ≠ 0) :
    ∑ i, Polynomial.aeval y (P i) * z ^ (i : ℕ) ≠ 0 := by
  classical
  set o : Fin (2 * g) → ℤ := fun i =>
    -((2 * g * (P i).natDegree : ℕ) : ℤ) + -(((2 * g + 1) * (i : ℕ) : ℕ) : ℤ) with ho
  have hlead : ∀ i, P i ≠ 0 → CoeffCondition_33 (o i) ((P i).leadingCoeff * 1) (Polynomial.aeval y (P i) * z ^ (i : ℕ)) :=
    fun i hi => (coeffConditionNatDegree_2 (by omega) hy (P i)).mul ((coeffCondition_69 hz).pow i)
      (Polynomial.leadingCoeff_ne_zero.2 hi) one_ne_zero
  set s := Finset.univ.filter fun i => P i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hP
    exact ⟨i, by simp [s, hi]⟩
  obtain ⟨i₀, hByIdentity_280, hminImpl⟩ := s.exists_min_image o hs
  have hi₀ : P i₀ ≠ 0 := (Finset.mem_filter.1 hByIdentity_280).2
  intro hsum
  have hc := congrArg (fun w : E⸨X⸩ => w.coeff (o i₀)) hsum
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single i₀] at hc
  · rw [(hlead i₀ hi₀).1, mul_one] at hc
    exact Polynomial.leadingCoeff_ne_zero.2 hi₀ hc
  · intro i _ hNeInProof
    by_cases hi : P i = 0
    · simp [hi]
    · refine (hlead i hi).2 _ (lt_of_le_of_ne (hminImpl i (by simp [s, hi])) fun heq => hNeInProof ?_)
      exact (iEqJ_4 (by omega) heq).symm
  · intro h
    exact absurd (Finset.mem_univ i₀) h

end FiniteDimensionalSubalgebraCondition

section Generators

variable {E : Type} [Field E]

private lemma rNeAdjoin (cells : TopIntSmulSubData) {g : ℕ} (hg : 0 < g) (C : MvPolynomialPolynomialConstBallData E g) (hC : C.IsAdmissibleImpl)
    {A : Subalgebra E E⸨X⸩} (hCr : C.ring = A) {y z : E⸨X⸩} (hy : y ∈ A) (hz : z ∈ A) (hymImpl : CoeffCondition_2 (2 * g) y)
    (hzmImpl : CoeffCondition_2 (2 * g + 1) z) {a : E⸨X⸩} (ha : a ∈ A) :
    ∃ r ∈ Algebra.adjoin E {y}, r ≠ 0 ∧ r * a ∈ Algebra.adjoin E {y, z} := by
  classical
  set y' : A := ⟨y, hy⟩
  set z' : A := ⟨z, hz⟩
  obtain ⟨hfin, hrank⟩ := ((cells.rootIff.extensionsInProof E g A).2 C hC hCr).2.2 (2 * g) y' hymImpl (by omega)
  set S := Algebra.adjoin E {y'}
  let v : Fin (2 * g + 1) → A := Fin.cons ⟨a, ha⟩ (fun i : Fin (2 * g) => z' ^ (i : ℕ))
  have hvImpl : ¬ LinearIndependent S v := by
    intro h
    have := h.fintype_card_le_finrank
    rw [hrank, Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hvImpl
  rw [Fin.sum_univ_succ] at hc
  have hvalImpl : ∀ (s : S) (w : A), ((s • w : A) : E⸨X⸩) = ((s : A) : E⸨X⸩) * w := fun s w => rfl
  have hc' := congrArg (fun w : A => (w : E⸨X⸩)) hc
  simp only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_zero, hvalImpl] at hc'
  have hmem : ∀ s : S, ((s : A) : E⸨X⸩) ∈ Algebra.adjoin E {y} := by
    intro s
    have hmapImpl : S.map A.val = Algebra.adjoin E {y} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← hmapImpl]
    exact ⟨s, s.2, rfl⟩
  have hNeInProof : ∀ s : S, s ≠ 0 → ((s : A) : E⸨X⸩) ≠ 0 := fun s hs h =>
    hs (Subtype.ext (Subtype.ext h))
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  have hz' : z ∈ Algebra.adjoin E {y, z} := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have h0 : c 0 ≠ 0 := by
    intro h0
    rw [h0] at hc'
    simp only [ZeroMemClass.coe_zero, zero_mul, zero_add] at hc'
    have hP : ∀ j : Fin (2 * g), ∃ P : Polynomial E, Polynomial.aeval y P = ((c j.succ : A) : E⸨X⸩) := by
      intro j
      have := hmem (c j.succ)
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      exact this
    choose P hP using hP
    refine polynomialNeZero_22 hg hymImpl hzmImpl P ?_ ?_
    · induction i using Fin.cases with
      | zero => exact absurd h0 hi
      | succ j =>
        refine ⟨j, fun hPj => hNeInProof _ hi ?_⟩
        rw [← hP j, hPj, map_zero]
    · rw [← hc']
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hP j]
      simp [v, z']
  refine ⟨((c 0 : A) : E⸨X⸩), hmem _, hNeInProof _ h0, ?_⟩
  have hra : ((c 0 : A) : E⸨X⸩) * a = -∑ j : Fin (2 * g), ((c j.succ : A) : E⸨X⸩) * z ^ (j : ℕ) := by
    rw [eq_neg_iff_add_eq_zero, ← hc']
    simp [v, z']
  rw [hra]
  exact neg_mem (Subalgebra.sum_mem _ fun j _ => mul_mem (hsub (hmem _)) (pow_mem hz' _))

theorem adjoinDistinct_2 (cells : TopIntSmulSubData) {g : ℕ} (hg : 0 < g) {G : SubfieldWittVectorCondition E} {x : Fin 3 → E}
    {X : Fin 3 → E⸨X⸩} {ρ : E⸨X⸩} (hX : AevalCoeffCondition G x X ρ) (C : MvPolynomialPolynomialConstBallData E g) (hC : C.IsAdmissibleImpl) (hCr : C.ring = funcGtCardIdentity X)
    (l : Fin 3 → E) (hl : ∑ i, l i * x i = 0) (hSumNeZero : ∑ i, l i • X i ≠ 0) (c : E⸨X⸩) (hc : c ≠ 0)
    (hcXImpl : ∀ j, c * X j ∈ funcGtCardIdentity X) (y z : E⸨X⸩) (hy : y ∈ funcGtCardIdentity X) (hz : z ∈ funcGtCardIdentity X)
    (hymImpl : CoeffCondition_2 (2 * g) y) (hzmImpl : CoeffCondition_2 (2 * g + 1) z) :
    ∃ (c' : E⸨X⸩) (n : ℕ) (H H' : SubfieldWittVectorCondition E), c' ≠ 0 ∧ (∀ j, c' * X j ∈ Algebra.adjoin E {y, z}) ∧
      H.IsHomogeneous n ∧ H'.IsHomogeneous n ∧ aeval X H' ≠ 0 ∧ y * aeval X H' = z * aeval X H := by
  classical
  have hz0Impl : z ≠ 0 := fun h => by simp [h, CoeffCondition_2] at hzmImpl
  have hl' : ∑ i, l i * (X i).coeff 0 = 0 := by simpa [fun i => (hX.2.1 i).1] using hl
  obtain ⟨n, filterInProof_5, polynomialEval_20, fractionInProof⟩ := adjoinLe hy l hl'
  obtain ⟨m, PowLePowRightOneLeTwoCondition, cardFinset, hHsizeIdentity_2⟩ := adjoinLe hz l hl'
  choose r hr hr0 hra using fun j => rNeAdjoin cells hg C hC hCr hy hz hymImpl hzmImpl (hcXImpl j)
  have hsub : Algebra.adjoin E {y} ≤ Algebra.adjoin E {y, z} :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  refine ⟨(∏ k, r k) * c, n + m, filterInProof_5 * mvPolynomialInProof_60 l ^ m, PowLePowRightOneLeTwoCondition * mvPolynomialInProof_60 l ^ n,
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hr0 k) hc, fun j => ?_,
    polynomialEval_20.mul (mvPolynomialIsHomogeneous_60 l m), ?_, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have e : r j * (∏ k ∈ Finset.univ.erase j, r k) * c * X j =
        (∏ k ∈ Finset.univ.erase j, r k) * (r j * (c * X j)) := by ring
    rw [e]
    exact mul_mem (Subalgebra.prod_mem _ fun k _ => hsub (hr k)) (hra j)
  · rw [add_comm]
    exact cardFinset.mul (mvPolynomialIsHomogeneous_60 l n)
  · rw [map_mul, map_pow, mvPolynomialEqAeval_10, ← hHsizeIdentity_2]
    exact mul_ne_zero (mul_ne_zero hz0Impl (pow_ne_zero _ hSumNeZero)) (pow_ne_zero _ hSumNeZero)
  · rw [map_mul, map_pow, map_mul, map_pow, mvPolynomialEqAeval_10, ← fractionInProof, ← hHsizeIdentity_2]
    ring

end Generators

end Arithmetic.MilnorWood.PlaneCurves.RegularGeneratorsTheory
