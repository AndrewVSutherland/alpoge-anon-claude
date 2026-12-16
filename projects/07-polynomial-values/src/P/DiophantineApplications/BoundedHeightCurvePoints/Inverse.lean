module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount
public import P.ArithmeticVariants.ParameterDependence.SupportSubsetUnionLeft
public import P.ArithmeticVariants.ParameterDependence.SupportMonomial

public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
open NumberField Height Real Module Polynomial Arithmetic.V.EffectiveForm Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl

namespace SmallMulEqZeroIffRightTheory

abbrev PlaceCarrier (d n : ℕ) : Type :=
  (Fin d × Fin (n + 1)) ⊕ (Fin d × Fin (n + 1)) ⊕ Fin (n + 1) ⊕ Fin 3 ⊕ Unit

variable {d n : ℕ}

def logHeightLeFinrank_3 (c : Fin d × Fin (n + 1) → PlaceCarrier d n) (z : Fin 2 → ℤ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  ∑ p : Fin d × Fin (n + 1), MvPolynomial.C (z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) * MvPolynomial.X (c p)

def mvPolynomialPlaceCarrier_7 (j : Fin (n + 1)) : MvPolynomial (PlaceCarrier d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))

def finitePlaceLeInfinitePlace (x : ℤ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (x ^ (j : ℕ)) * mvPolynomialPlaceCarrier_7 j

def pNeNatDegree (a : Fin 3) : MvPolynomial (PlaceCarrier d n) ℤ := MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))

def hNeBoundedDegree (z : Fin 2 → ℤ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  logHeightLeFinrank_3 (fun p => Sum.inr (Sum.inl p)) z ^ 2 * finitePlaceLeInfinitePlace (z 0) - ∏ a : Fin 3, (logHeightLeFinrank_3 Sum.inl z - pNeNatDegree a * finitePlaceLeInfinitePlace (z 0))

def adjugateEqPerm (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (PlaceCarrier d n) ℤ :=
  MvPolynomial.X (Sum.inl (i, j)) * mvPolynomialPlaceCarrier_7 l - if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * mvPolynomialPlaceCarrier_7 j else 0

def inverse (i : Fin d) (j l : Fin (n + 1)) : MvPolynomial (PlaceCarrier d n) ℤ :=
  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
    (mvPolynomialPlaceCarrier_7 l * adjugateEqPerm i j l * ((pNeNatDegree 0 - pNeNatDegree 1) * (pNeNatDegree 0 - pNeNatDegree 2) * (pNeNatDegree 1 - pNeNatDegree 2))) - 1

def matrixCard (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i : Fin d) (j l : Fin (n + 1)) :
    Set (MvPolynomial (PlaceCarrier d n) ℤ) :=
  {f | (∃ z ∈ T, z 0 ∉ E ∧ f = hNeBoundedDegree z) ∨ f = inverse i j l}

theorem mvPolynomialEqSum_19 {Ω : Type} [CommRing Ω] (u : PlaceCarrier d n → Ω) (c : Fin d × Fin (n + 1) → PlaceCarrier d n)
    (z : Fin 2 → ℤ) : MvPolynomial.aeval u (logHeightLeFinrank_3 c z) =
      ∑ p : Fin d × Fin (n + 1), u (c p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ)) := by
  simp only [logHeightLeFinrank_3, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem mvPolynomialEqInr_7 {Ω : Type} [CommRing Ω] (u : PlaceCarrier d n → Ω) (x : ℤ) : MvPolynomial.aeval u (finitePlaceLeInfinitePlace x) =
    ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (x : Ω) ^ (j : ℕ) := by
  simp only [finitePlaceLeInfinitePlace, mvPolynomialPlaceCarrier_7, map_sum, map_mul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  simp

theorem aevalEqInr {Ω : Type} [CommRing Ω] (u : PlaceCarrier d n → Ω) (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (hNeBoundedDegree z) =
      (∑ p : Fin d × Fin (n + 1), u (Sum.inr (Sum.inl p)) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) ^ 2 *
          (∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) -
        ∏ a : Fin 3, ((∑ p : Fin d × Fin (n + 1), u (Sum.inl p) * ((z 1 : Ω) ^ (p.1 : ℕ) * (z 0 : Ω) ^ (p.2 : ℕ))) -
          u (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))) *
            ∑ j : Fin (n + 1), u (Sum.inr (Sum.inr (Sum.inl j))) * (z 0 : Ω) ^ (j : ℕ)) := by
  simp only [hNeBoundedDegree, map_sub, map_mul, map_pow, map_prod, mvPolynomialEqSum_19, mvPolynomialEqInr_7, pNeNatDegree, MvPolynomial.aeval_X]

theorem mvPolynomialEqInr_3 {Ω : Type} [CommRing Ω] (u : PlaceCarrier d n → Ω) (i : Fin d) (j l : Fin (n + 1)) :
    MvPolynomial.aeval u (inverse i j l) = u (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) *
      (u (Sum.inr (Sum.inr (Sum.inl l))) * (u (Sum.inl (i, j)) * u (Sum.inr (Sum.inr (Sum.inl l))) -
        if (i : ℕ) = 0 then u (Sum.inl (i, l)) * u (Sum.inr (Sum.inr (Sum.inl j))) else 0) *
        ((u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 0)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))) *
          (u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 1)))) - u (Sum.inr (Sum.inr (Sum.inr (Sum.inl 2))))))) - 1 := by
  by_cases hi : (i : ℕ) = 0 <;> simp [inverse, adjugateEqPerm, mvPolynomialPlaceCarrier_7, pNeNatDegree, hi]


section CharZeroIsAlgClosedCondition_9
variable {k : Type} [Field k]

def addBound_34 (a : Fin d × Fin (n + 1) → k) : k[X][X] :=
  ∑ p : Fin d × Fin (n + 1), C (C (a p) * X ^ (p.2 : ℕ)) * X ^ (p.1 : ℕ)

def iteEqRight_4 (b : Fin (n + 1) → k) : k[X] := ∑ j : Fin (n + 1), C (b j) * X ^ (j : ℕ)

theorem addBoundEqSum_2 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((addBound_34 a).coeff i).coeff j = ∑ p : Fin d × Fin (n + 1), if (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j then a p else 0 := by
  rw [addBound_34, finsetSum_coeff, finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h1 : i = (p.1 : ℕ)
  · rw [ite_eq_left h1, coeff_C_mul_X_pow]
    by_cases h2 : j = (p.2 : ℕ)
    · rw [ite_eq_left h2, ite_eq_left ⟨h1.symm, h2.symm⟩]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2.symm]
  · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1.symm, coeff_zero]

theorem coeffEqSum_7 (b : Fin (n + 1) → k) (j : ℕ) :
    (iteEqRight_4 b).coeff j = ∑ q : Fin (n + 1), if (q : ℕ) = j then b q else 0 := by
  rw [iteEqRight_4, finsetSum_coeff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : j = (q : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

theorem addBoundIdentity_4 (a : Fin d × Fin (n + 1) → k) (p : Fin d × Fin (n + 1)) :
    ((addBound_34 a).coeff p.1).coeff p.2 = a p := by
  rw [addBoundEqSum_2, Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · simp

theorem coeffIdentity_172 (b : Fin (n + 1) → k) (j : Fin (n + 1)) : (iteEqRight_4 b).coeff j = b j := by
  rw [coeffEqSum_7, Finset.sum_eq_single j]
  · simp
  · intro q _ hq
    rw [ite_eq_right]
    exact fun h => hq (Fin.ext h)
  · simp

theorem addBoundIdentity_5 (a : Fin d × Fin (n + 1) → k) (i j : ℕ) :
    ((addBound_34 a).coeff i).coeff j = 0 ∨ ∃ p, ((addBound_34 a).coeff i).coeff j = a p := by
  by_cases h : ∃ p : Fin d × Fin (n + 1), (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
  · obtain ⟨p, rfl, rfl⟩ := h
    exact Or.inr ⟨p, addBoundIdentity_4 a p⟩
  · refine Or.inl ?_
    rw [addBoundEqSum_2]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => h ⟨q, hq⟩

theorem coeffIdentity_144 (b : Fin (n + 1) → k) (j : ℕ) :
    (iteEqRight_4 b).coeff j = 0 ∨ ∃ q, (iteEqRight_4 b).coeff j = b q := by
  by_cases h : j < n + 1
  · exact Or.inr ⟨⟨j, h⟩, coeffIdentity_172 b ⟨j, h⟩⟩
  · refine Or.inl ?_
    rw [coeffEqSum_7]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q : ℕ) = j) => h (hq ▸ q.2)

theorem addBoundLtD (hd : 0 < d) (a : Fin d × Fin (n + 1) → k) : (addBound_34 a).natDegree < d := by
  have : (addBound_34 a).natDegree ≤ d - 1 := by
    refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
    ext j
    rw [addBoundEqSum_2, coeff_zero]
    exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.1.2; omega
  omega

theorem addBoundLeN (a : Fin d × Fin (n + 1) → k) (i : ℕ) : ((addBound_34 a).coeff i).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [addBoundEqSum_2]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2.2; omega

theorem natDegreeLeN_9 (b : Fin (n + 1) → k) : (iteEqRight_4 b).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
  rw [coeffEqSum_7]
  exact Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => by have := q.2; omega

theorem addBoundEqSum (a : Fin d × Fin (n + 1) → k) (x y : k) :
    (addBound_34 a).evalEval x y = ∑ p : Fin d × Fin (n + 1), a p * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  simp only [addBound_34, evalEval, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem evalEqSum_7 (b : Fin (n + 1) → k) (x : k) :
    (iteEqRight_4 b).eval x = ∑ j : Fin (n + 1), b j * x ^ (j : ℕ) := by
  simp [iteEqRight_4, eval_finsetSum]

theorem addBoundEqA {A : k[X][X]} (hA : A.natDegree < d) (hA' : ∀ i, (A.coeff i).natDegree ≤ n) :
    addBound_34 (fun p : Fin d × Fin (n + 1) => (A.coeff p.1).coeff p.2) = A := by
  ext i j
  by_cases h : i < d ∧ j < n + 1
  · exact addBoundIdentity_4 _ (⟨i, h.1⟩, ⟨j, h.2⟩)
  · rw [addBoundEqSum_2, Finset.sum_eq_zero fun q _ => ite_eq_right fun (hq : (q.1 : ℕ) = i ∧ (q.2 : ℕ) = j) =>
      h ⟨hq.1 ▸ q.1.2, hq.2 ▸ q.2.2⟩]
    by_cases hi : i < d
    · exact (coeff_eq_zero_of_natDegree_lt (by have := hA' i; omega)).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]

theorem coeffEqB_2 {B : k[X]} (hB : B.natDegree ≤ n) :
    iteEqRight_4 (fun j : Fin (n + 1) => B.coeff j) = B := by
  ext j
  by_cases h : j < n + 1
  · exact coeffIdentity_172 _ ⟨j, h⟩
  · rw [coeffEqSum_7, coeff_eq_zero_of_natDegree_lt (by omega)]
    exact Finset.sum_eq_zero fun (q : Fin (n + 1)) _ => ite_eq_right fun hq => h (by have := q.2; omega)

end CharZeroIsAlgClosedCondition_9

theorem inlInr_86 {k : Type} [Field k] [CharZero k] (S : k → Prop) {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ}
    {i : Fin d} {j l : Fin (n + 1)} (hE : E.card ≤ n) (u : PlaceCarrier d n → k) (hu : AevalCondition_5 (matrixCard T E i j l) u)
    (hCardIdentity_4 : S 0) (hS : ∀ s, S (u s)) : InjectiveCardCondition S d (2 * n) T := by
  classical
  set a : Fin d × Fin (n + 1) → k := fun p => u (Sum.inl p)
  set a' : Fin d × Fin (n + 1) → k := fun p => u (Sum.inr (Sum.inl p))
  set b : Fin (n + 1) → k := fun q => u (Sum.inr (Sum.inr (Sum.inl q)))
  set e : Fin 3 → k := fun x => u (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
  have hinv := hu _ (Or.inr rfl)
  rw [mvPolynomialEqInr_3] at hinv
  have hprodImpl : b l * (a (i, j) * b l - if (i : ℕ) = 0 then a (i, l) * b j else 0) *
      ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_sub] at hinv
    exact one_ne_zero (neg_eq_zero.1 hinv)
  simp only [mul_ne_zero_iff, sub_ne_zero] at hprodImpl
  obtain ⟨⟨hbl, hm⟩, ⟨h01Impl, hAddSubgroupBound⟩, h12⟩ := hprodImpl
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hB : iteEqRight_4 b ≠ 0 := fun h => hbl (by rw [← coeffIdentity_172 b l, h, coeff_zero])
  have hValuationIdentity : ∀ c : Fin d × Fin (n + 1) → k, (∀ p, S (c p)) → ArithmeticAbelianHeightsCondition_14 S d (2 * n) (addBound_34 c) (iteEqRight_4 b) :=
    fun c hc => ⟨addBoundLtD hd c, fun i => (addBoundLeN c i).trans (by omega), hB,
      (natDegreeLeN_9 b).trans (by omega),
      fun i j => (addBoundIdentity_5 c i j).elim (fun h => h ▸ hCardIdentity_4) fun ⟨p, h⟩ => h ▸ hc p,
      fun j => (coeffIdentity_144 b j).elim (fun h => h ▸ hCardIdentity_4) fun ⟨q, h⟩ => h ▸ hS _⟩
  set R : Finset ℤ := (T.image fun z => z 0).filter fun x => (iteEqRight_4 b).eval (x : k) = 0
  have hR : R.card ≤ n := by
    calc R.card ≤ (iteEqRight_4 b).roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun x : ℤ => (x : k)) (fun x hx => ?_) fun x _ y _ h => ?_
          · simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB, IsRoot.def]
            exact (Finset.mem_filter.1 hx).2
          · exact Int.cast_injective h
      _ ≤ (iteEqRight_4 b).roots.card := Multiset.toFinset_card_le _
      _ ≤ (iteEqRight_4 b).natDegree := card_roots' _
      _ ≤ n := natDegreeLeN_9 b
  refine ⟨addBound_34 a, addBound_34 a', iteEqRight_4 b, e, E ∪ R, hValuationIdentity a fun p => hS _, hValuationIdentity a' fun p => hS _, ?_, ?_,
    fun x => hS _, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  · intro c hc
    have key : ∀ q : Fin (n + 1), a (i, q) = if (i : ℕ) = 0 then c * b q else 0 := by
      intro q
      have := congrArg (fun P : k[X][X] => (P.coeff (i : ℕ)).coeff (q : ℕ)) hc
      simp only [addBoundIdentity_4 a (i, q), coeff_C] at this
      rw [this]
      split_ifs <;> simp [coeff_C_mul, coeffIdentity_172]
    apply hm
    rw [key j, key l]
    split_ifs <;> ring
  · intro x y hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | rfl
      | exact absurd hxy h01Impl
      | exact absurd hxy.symm h01Impl
      | exact absurd hxy hAddSubgroupBound
      | exact absurd hxy.symm hAddSubgroupBound
      | exact absurd hxy h12
      | exact absurd hxy.symm h12
  · intro z hz hEIdentity_2
    simp only [Finset.mem_union, not_or] at hEIdentity_2
    have hB0 : (iteEqRight_4 b).eval (z 0 : k) ≠ 0 := fun h =>
      hEIdentity_2.2 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨hB0, ?_⟩
    have hr := hu _ (Or.inl ⟨z, hz, hEIdentity_2.1, rfl⟩)
    rw [aevalEqInr] at hr
    simp only [valueImpl, addBoundEqSum, evalEqSum_7] at hB0 ⊢
    rw [Fin.prod_univ_three] at hr ⊢
    rw [← sub_eq_zero]
    have frameInProof_3 : (∑ q : Fin (n + 1), b q * (z 0 : k) ^ (q : ℕ)) ^ 3 ≠ 0 := pow_ne_zero _ hB0
    rw [← mul_eq_zero_iff_right frameInProof_3]
    rw [← hr]
    field_simp
    ring

theorem evalEvalEqRange {k : Type} [Field k] {A : k[X][X]} (hA : A.natDegree < d)
    (hA' : ∀ i, (A.coeff i).natDegree ≤ n) (x y : k) :
    A.evalEval x y = ∑ p : Fin d × Fin (n + 1), (A.coeff p.1).coeff p.2 * (y ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) := by
  conv_lhs => rw [← addBoundEqA hA hA']
  exact addBoundEqSum _ x y

theorem evalEqRange_2 {k : Type} [Field k] {B : k[X]} (hB : B.natDegree ≤ n) (x : k) :
    B.eval x = ∑ q : Fin (n + 1), B.coeff q * x ^ (q : ℕ) := by
  conv_lhs => rw [← coeffEqB_2 hB]
  exact evalEqSum_7 _ x

theorem existsCard_3 {k : Type} [Field k] {S : k → Prop} {T : Finset (Fin 2 → ℤ)} (h : InjectiveCardCondition S d n T) :
    ∃ E : Finset ℤ, E.card ≤ n ∧ ∃ (i : Fin d) (j l : Fin (n + 1)) (u : PlaceCarrier d n → k),
      AevalCondition_5 (matrixCard T E i j l) u := by
  classical
  obtain ⟨A, A', B, e, E, hA, hA', hc, he, -, hE, hT⟩ := h
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hA.1
  set l : Fin (n + 1) := ⟨B.natDegree, Nat.lt_succ_of_le hA.2.2.2.1⟩
  have hl : B.coeff l ≠ 0 := leadingCoeff_ne_zero.2 hA.2.2.1
  set m : Fin d → Fin (n + 1) → k := fun i j =>
    (A.coeff i).coeff j * B.coeff l - if (i : ℕ) = 0 then (A.coeff i).coeff l * B.coeff j else 0
  have hm : ∃ i j, m i j ≠ 0 := by
    by_contra hm
    simp only [not_exists, ne_eq, not_not] at hm
    apply hc ((A.coeff 0).coeff l / B.coeff l)
    ext i j
    rw [coeff_C]
    have hA1 := hA.1
    have hB1 := hA.2.2.2.1
    by_cases hij : i < d ∧ j < n + 1
    · have := hm ⟨i, hij.1⟩ ⟨j, hij.2⟩
      simp only [m] at this
      split_ifs at this ⊢ with hi
      · subst hi
        rw [coeff_C_mul]
        field_simp
        linear_combination this
      · rw [coeff_zero]
        rw [sub_zero] at this
        exact (mul_eq_zero.1 this).resolve_right hl
    · rw [not_and_or, not_lt, not_lt] at hij
      have hz : (A.coeff i).coeff j = 0 := by
        by_cases hi : i < d
        · exact coeff_eq_zero_of_natDegree_lt (by have := hA.2.1 i; omega)
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i), coeff_zero]
      rw [hz]
      split_ifs with hi
      · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (by omega), mul_zero]
      · rw [coeff_zero]
  obtain ⟨i, j, hij⟩ := hm
  have hΔ : (e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2) ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, sub_eq_zero, not_or]
    exact ⟨⟨fun h => by simpa using he h, fun h => by simpa using he h⟩, fun h => by simpa using he h⟩
  refine ⟨E, hE, i, j, l, Sum.elim (fun p => (A.coeff p.1).coeff p.2) (Sum.elim (fun p => (A'.coeff p.1).coeff p.2)
    (Sum.elim (fun q => B.coeff q) (Sum.elim e fun _ => (B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) *
      (e 1 - e 2)))⁻¹))), ?_⟩
  rintro f (⟨z, hz, hEIdentity_2, rfl⟩ | rfl)
  · rw [aevalEqInr]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← evalEvalEqRange hA.1 hA.2.1, ← evalEvalEqRange hA'.1 hA'.2.1, ← evalEqRange_2 hA.2.2.2.1]
    obtain ⟨hB0, hvImpl⟩ := hT z hz hEIdentity_2
    simp only [valueImpl] at hvImpl
    rw [Fin.prod_univ_three] at hvImpl ⊢
    set x := B.eval (z 0 : k)
    set y := A.evalEval (z 0 : k) (z 1 : k)
    set y' := A'.evalEval (z 0 : k) (z 1 : k)
    have key : y' ^ 2 * x - (y - e 0 * x) * (y - e 1 * x) * (y - e 2 * x) =
        x ^ 3 * ((y' / x) ^ 2 - (y / x - e 0) * (y / x - e 1) * (y / x - e 2)) := by
      field_simp
    rw [key, hvImpl, sub_self, mul_zero]
  · rw [mvPolynomialEqInr_3]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hNeInProof : B.coeff l * m i j * ((e 0 - e 1) * (e 0 - e 2) * (e 1 - e 2)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hl hij) hΔ
    simp only [m] at hNeInProof
    rw [inv_mul_cancel₀ hNeInProof, sub_self]

def MatrixDerivationCondition {σ : Type} (m : ℕ) (r : ℝ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ m ∧ (supportCoeff_2 P : ℝ) ≤ r

section Small
variable {σ : Type} {m m' : ℕ} {r s : ℝ} {P Q : MvPolynomial σ ℤ}

theorem MatrixDerivationCondition.mono (h : MatrixDerivationCondition m r P) (hm : m ≤ m') (hr : r ≤ s) : MatrixDerivationCondition m' s P := ⟨h.1.trans hm, h.2.trans hr⟩

theorem MatrixDerivationCondition.add (hP : MatrixDerivationCondition m r P) (hQ : MatrixDerivationCondition m s Q) : MatrixDerivationCondition m (r + s) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le hP.1 hQ.1),
    (Nat.cast_le.2 (supportSubsetUnionLeft P Q)).trans (by push_cast; linarith [hP.2, hQ.2])⟩

theorem MatrixDerivationCondition.intermediateFieldGt (hP : MatrixDerivationCondition m r P) (hQ : MatrixDerivationCondition m s Q) : MatrixDerivationCondition m (r + s) (P - Q) := by
  have hQ' : MatrixDerivationCondition m s (-Q) := ⟨by rw [MvPolynomial.totalDegree_neg]; exact hQ.1, by
    have : supportCoeff_2 (-Q) = supportCoeff_2 Q := by simp [supportCoeff_2]
    rw [this]; exact hQ.2⟩
  rw [sub_eq_add_neg]
  exact hP.add hQ'

theorem MatrixDerivationCondition.mul (hP : MatrixDerivationCondition m r P) (hQ : MatrixDerivationCondition m' s Q) : MatrixDerivationCondition (m + m') (r * s) (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (Nat.cast_le.2 (supportMonomial_29 P Q)).trans (by
      push_cast
      exact mul_le_mul hP.2 hQ.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hP.2))⟩

theorem mvPolynomialInProof_812 (c : ℤ) (v : σ) : MatrixDerivationCondition 1 |(c : ℝ)| (MvPolynomial.C c * MvPolynomial.X v) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]), ?_⟩
  rw [MvPolynomial.C_mul_X_eq_monomial]
  by_cases hc : c = 0
  · simp [supportCoeff_2, hc]
  · rw [supportCoeff_2, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton, MvPolynomial.coeff_monomial]
    simp

theorem mvPolynomialInProof_78 (v : σ) : MatrixDerivationCondition 1 1 (MvPolynomial.X v : MvPolynomial σ ℤ) := by
  simpa using mvPolynomialInProof_812 1 v

theorem MatrixDerivationCondition.mprInProof {ι : Type} (t : Finset ι) {f : ι → MvPolynomial σ ℤ} {r : ι → ℝ}
    (h : ∀ x ∈ t, MatrixDerivationCondition m (r x) (f x)) : MatrixDerivationCondition m (∑ x ∈ t, r x) (∑ x ∈ t, f x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [MatrixDerivationCondition, supportCoeff_2]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem cardMemMvPolynomial_2 {ι : Type} (t : Finset ι) (c : ι → ℤ) (v : ι → σ) {M : ℝ} (hc : ∀ x ∈ t, |(c x : ℝ)| ≤ M) :
    MatrixDerivationCondition 1 (t.card * M) (∑ x ∈ t, MvPolynomial.C (c x) * MvPolynomial.X (v x)) := by
  refine (MatrixDerivationCondition.mprInProof t fun x _ => mvPolynomialInProof_812 (c x) (v x)).mono le_rfl ?_
  simpa using Finset.sum_le_card_nsmul t _ M hc

theorem MatrixDerivationCondition.submoduleInProof_60 (h : MatrixDerivationCondition m r P) {t : ℝ} (hr : r ≤ exp t) : SizedImpl m t P := by
  refine ⟨h.1, le_trans (le_of_eq ?_) (h.2.trans hr)⟩
  simp [supportCoeff_2, Nat.cast_sum]

end Small

theorem powBoundInProof_1855 {x y : ℤ} {K : ℝ} (hK : 1 ≤ K) (hx : |(x : ℝ)| ≤ K) (hy : |(y : ℝ)| ≤ K) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) : |((x ^ i * y ^ j : ℤ) : ℝ)| ≤ K ^ (2 * n) := by
  push_cast
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x : ℝ)| ^ i * |(y : ℝ)| ^ j ≤ K ^ n * K ^ n :=
        mul_le_mul ((pow_le_pow_left₀ (abs_nonneg _) hx i).trans (pow_le_pow_right₀ hK hi))
          ((pow_le_pow_left₀ (abs_nonneg _) hy j).trans (pow_le_pow_right₀ hK hj)) (by positivity) (by positivity)
    _ = K ^ (2 * n) := by ring

theorem univPowBound (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K)
    (c : Fin d × Fin (n + 1) → PlaceCarrier d n) : MatrixDerivationCondition 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (logHeightLeFinrank_3 c z) := by
  refine (cardMemMvPolynomial_2 Finset.univ (fun p : Fin d × Fin (n + 1) => z 1 ^ (p.1 : ℕ) * z 0 ^ (p.2 : ℕ)) c
    fun p _ => powBoundInProof_1855 (n := n) hK (hz 1) (hz 0) (by have := p.1.2; omega) (by have := p.2.2; omega)).mono le_rfl ?_
  have hcard : ((Finset.univ : Finset (Fin d × Fin (n + 1))).card : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    have : (d : ℝ) ≤ n := by exact_mod_cast hdn
    nlinarith
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem univInr_3 {K : ℝ} (hK : 1 ≤ K) {x : ℤ} (hx : |(x : ℝ)| ≤ K) :
    MatrixDerivationCondition 1 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) (finitePlaceLeInfinitePlace (d := d) (n := n) x) := by
  refine (cardMemMvPolynomial_2 (M := K ^ (2 * n)) Finset.univ (fun q : Fin (n + 1) => x ^ (q : ℕ))
    (fun q => (Sum.inr (Sum.inr (Sum.inl q)) : PlaceCarrier d n)) fun q _ => ?_).mono le_rfl ?_
  · push_cast
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hx _).trans (pow_le_pow_right₀ hK (by have := q.2; omega))
  · rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem inlHA_2 (hdn : d ≤ n) {K : ℝ} (hK : 1 ≤ K) {z : Fin 2 → ℤ} (hz : ∀ i, |(z i : ℝ)| ≤ K) :
    MatrixDerivationCondition 6 (9 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)) ^ 3) (hNeBoundedDegree (d := d) (n := n) z) := by
  have hA := univPowBound hdn hK hz Sum.inl
  have hA' := univPowBound hdn hK hz fun p => Sum.inr (Sum.inl p)
  have hB := univInr_3 (d := d) (n := n) hK (hz 0)
  have h2 : ∀ a : Fin 3, MatrixDerivationCondition 2 (((n : ℝ) + 1) ^ 2 * K ^ (2 * n) + 1 * (((n : ℝ) + 1) ^ 2 * K ^ (2 * n)))
      (logHeightLeFinrank_3 Sum.inl z - pNeNatDegree a * finitePlaceLeInfinitePlace (z 0)) :=
    fun a => (hA.mono (by norm_num) le_rfl).intermediateFieldGt ((mvPolynomialInProof_78 _).mul hB)
  have h1 := (hA'.mul hA').mul hB
  have h3 := ((h2 0).mul (h2 1)).mul (h2 2)
  rw [hNeBoundedDegree, Fin.prod_univ_three, sq (logHeightLeFinrank_3 (fun p => Sum.inr (Sum.inl p)) z)]
  refine ((h1.mono (m' := 6) (by norm_num) le_rfl).intermediateFieldGt (h3.mono (m' := 6) (by norm_num) le_rfl)).mono le_rfl
    (le_of_eq ?_)
  ring

theorem inverseInProof (i : Fin d) (j l : Fin (n + 1)) : MatrixDerivationCondition 7 17 (inverse i j l) := by
  have hzeroImpl : MatrixDerivationCondition 2 1 (0 : MvPolynomial (PlaceCarrier d n) ℤ) := ⟨by simp, by simp [supportCoeff_2]⟩
  have hAevalIdentity_34 : MatrixDerivationCondition 2 1 (if (i : ℕ) = 0 then MvPolynomial.X (Sum.inl (i, l)) * mvPolynomialPlaceCarrier_7 j else 0 :
      MvPolynomial (PlaceCarrier d n) ℤ) := by
    split_ifs
    · exact ((mvPolynomialInProof_78 _).mul (mvPolynomialInProof_78 _)).mono le_rfl (by norm_num)
    · exact hzeroImpl
  have hm : MatrixDerivationCondition 2 (1 * 1 + 1) (adjugateEqPerm i j l) := ((mvPolynomialInProof_78 _).mul (mvPolynomialInProof_78 _)).intermediateFieldGt hAevalIdentity_34
  have hMatrixBound : ∀ a b : Fin 3, MatrixDerivationCondition 1 (1 + 1) (pNeNatDegree (d := d) (n := n) a - pNeNatDegree b) :=
    fun a b => (mvPolynomialInProof_78 _).intermediateFieldGt (mvPolynomialInProof_78 _)
  have honeImpl : MatrixDerivationCondition 7 1 (1 : MvPolynomial (PlaceCarrier d n) ℤ) := ⟨by simp, by simp [supportCoeff_2]⟩
  have hb : MatrixDerivationCondition 1 1 (mvPolynomialPlaceCarrier_7 (d := d) l) := mvPolynomialInProof_78 _
  have h := (mvPolynomialInProof_78 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).mul
    ((hb.mul hm).mul (((hMatrixBound 0 1).mul (hMatrixBound 0 2)).mul (hMatrixBound 1 2)))
  exact ((h.mono (by norm_num) le_rfl).intermediateFieldGt honeImpl).mono le_rfl (by norm_num)

theorem expBound_74 (n : ℕ) {J : ℝ} (hJImpl : 1 ≤ J) :
    17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp (12 * ((n : ℝ) + 1) * J) := by
  have h1 : (n : ℝ) + 1 ≤ exp n := by linarith [add_one_le_exp (n : ℝ)]
  have h2 : exp J ^ (2 * n) = exp (2 * n * J) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h6Impl : (17 : ℝ) ≤ exp 6 := by
    have := add_one_le_exp (2 : ℝ)
    have h : exp 6 = exp 2 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := pow_le_pow_left₀ (by norm_num) this 3
    norm_num at this
    linarith
  have e1 : exp (n : ℝ) ^ 2 * exp (2 * n * J) = exp (2 * n + 2 * n * J) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    ring
  have e2 : exp (2 * n + 2 * n * J) ^ 3 = exp (3 * (2 * n + 2 * n * J)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc 17 * (((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n)) ^ 3 ≤ exp 6 * (exp (n : ℝ) ^ 2 * exp (2 * n * J)) ^ 3 := by
        rw [h2]
        gcongr
    _ = exp (6 + 3 * (2 * n + 2 * n * J)) := by rw [e1, e2, ← exp_add]
    _ ≤ exp (12 * ((n : ℝ) + 1) * J) := by
        apply exp_le_exp.2
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith

end SmallMulEqZeroIffRightTheory

open SmallMulEqZeroIffRightTheory in
theorem arithmeticEffectiveForm_11 : ∀ (G G' : ℕ → ℕ), Arithmetic.V.EffectiveForm.Lift G G' → MvPolynomialCardCondition_15 G → TendstoIdealMembershipCondition G' InjectiveCardCondition := by
  intro G G' hG zero d n J T hdn hJImpl hT hdata
  obtain ⟨E, hE, i, j, l, u₀, minimalPeriodInProof⟩ := existsCard_3 hdata
  have hK : (1 : ℝ) ≤ exp J := one_le_exp (by linarith)
  have hR : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * exp J ^ (2 * n) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (one_le_pow₀ hK)
  have hAevalIdentity_14 : ∀ f ∈ matrixCard T E i j l, SizedImpl (3 * ((n + 1) * (n + 1)) + 7) (12 * ((n : ℝ) + 1) * J) f := by
    rintro f (⟨z, hz, -, rfl⟩ | rfl)
    · exact ((inlHA_2 hdn hK (hT z hz)).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).submoduleInProof_60
        (expBound_74 n hJImpl)
    · exact ((inverseInProof i j l).mono (by nlinarith) (by nlinarith [one_le_pow₀ (n := 3) hR])).submoduleInProof_60
        (expBound_74 n hJImpl)
  have hcard : Fintype.card (PlaceCarrier d n) ≤ 3 * ((n + 1) * (n + 1)) + 7 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨F, submoduleZMod_2, hLamEqLamSubmodule, u, hF, hu, hFinrankIdentity⟩ := zero _ _ (PlaceCarrier d n) _ hcard (by positivity) hAevalIdentity_14 ⟨u₀, minimalPeriodInProof⟩
  have hPolynomialDvdG : G (3 * ((n + 1) * (n + 1)) + 7) * (13 * (n + 1)) ≤ G' n := by
    have g := hG.1
    have h1 : n + 1 ≤ G^[2] n := g.up (g.addLeMax 1 n) (by norm_num)
    have hk : ∀ c ≤ 1000, c ≤ G^[2] n := fun c hc => hc.trans (g.powBoundInProof_7 n)
    have hsq : (n + 1) * (n + 1) ≤ G^[3] n := g.mulLeMax h1 h1
    have h3 : 3 * ((n + 1) * (n + 1)) ≤ G^[4] n := g.mulLeMax (g.up (hk 3 (by norm_num)) (by norm_num)) hsq
    have hg : 3 * ((n + 1) * (n + 1)) + 7 ≤ G^[5] n := g.add_memInProof h3 (g.up (hk 7 (by norm_num)) (by norm_num))
    have hc : 13 * (n + 1) ≤ G^[6] n := g.up (g.mulLeMax (hk 13 (by norm_num)) h1) (by norm_num)
    exact hG.le (g.mulLeMax (g.powBoundInProof_4 hg) hc) (by norm_num)
  have hGLeJ : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J) ≤ G' n * J := by
    have hcast : (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) ≤ G' n := by exact_mod_cast hPolynomialDvdG
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (1 + 12 * ((n : ℝ) + 1) * J)
        ≤ (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1) * J) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (3 * ((n + 1) * (n + 1)) + 7) : ℝ) * (13 * ((n : ℝ) + 1)) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hcast (by linarith)
  refine ⟨F, submoduleZMod_2, hLamEqLamSubmodule, ⟨hF.1.trans (le_trans (Nat.le_mul_of_pos_right _ (by omega)) hPolynomialDvdG), hF.2.trans hGLeJ⟩,
    inlInr_86 _ hE u hu ?_ fun s => (hFinrankIdentity s).trans hGLeJ⟩
  rw [logHeight₁_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

end Corollaries.IntegralPointsOnCurves
