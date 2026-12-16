module
public import P.DiophantineApplications.BoundedHeightCurvePoints.EvalEvalLineCount
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Corollaries.IntegralPointsOnCurves
namespace VecHeadVecTailTheory
open Polynomial Arithmetic.V.EffectiveForm NumberField Height Real

abbrev PlaceCarrier (d n : ℕ) : Type := (Fin d × Fin (n + 1)) ⊕ (Fin 3 × Fin (n + 1)) ⊕ Fin 3

variable {d n : ℕ}

section Field
variable {k : Type} [Field k]

def aevalDistinct_3 (u : PlaceCarrier d n → k) : k[X][X] :=
  ∑ i : Fin d, monomial i (∑ j : Fin (n + 1), monomial j (u (.inl (i, j))))

def mvPolynomialInProof_130 (u : PlaceCarrier d n → k) (c : Fin 3) : k[X] :=
  ∑ j : Fin (n + 1), monomial j (u (.inr (.inl (c, j))))

private theorem sumEqMul_11 {R : Type} [AddCommMonoid R] {m : ℕ} (f : Fin m → R) (i : ℕ) :
    ∑ t : Fin m, (if (t : ℕ) = i then f t else 0) = if h : i < m then f ⟨i, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right fun h' => hb (Fin.ext h')
    · simp
  · exact Finset.sum_eq_zero fun t _ => ite_eq_right fun (h' : (t : ℕ) = i) => h (by have := t.isLt; omega)

theorem mvPolynomialEqInr_6 (u : PlaceCarrier d n → k) (c : Fin 3) (j : ℕ) :
    (mvPolynomialInProof_130 u c).coeff j = if h : j < n + 1 then u (.inr (.inl (c, ⟨j, h⟩))) else 0 := by
  simp only [mvPolynomialInProof_130, finsetSum_coeff, coeff_monomial]
  exact sumEqMul_11 (fun t : Fin (n + 1) => u (.inr (.inl (c, t)))) j

theorem aevalDistinctEqInl (u : PlaceCarrier d n → k) (i j : ℕ) : ((aevalDistinct_3 u).coeff i).coeff j =
    if h : i < d then (if h' : j < n + 1 then u (.inl (⟨i, h⟩, ⟨j, h'⟩)) else 0) else 0 := by
  have hi : (aevalDistinct_3 u).coeff i = if h : i < d then
      ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (⟨i, h⟩, j))) else 0 := by
    simp only [aevalDistinct_3, finsetSum_coeff, coeff_monomial]
    exact sumEqMul_11 (fun t : Fin d => ∑ j : Fin (n + 1), monomial (j : ℕ) (u (.inl (t, j)))) i
  rw [hi]
  by_cases h : i < d
  · simp only [dite_eq_left h, finsetSum_coeff, coeff_monomial]
    exact sumEqMul_11 (fun t : Fin (n + 1) => u (.inl (⟨i, h⟩, t))) j
  · simp [dite_eq_right h]

theorem mvPolynomialLeAdd_3 (u : PlaceCarrier d n → k) (c : Fin 3) : (mvPolynomialInProof_130 u c).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [mvPolynomialEqInr_6, dite_eq_right (by omega)]

theorem aevalDistinctLtD (u : PlaceCarrier d n → k) (hd : 0 < d) : (aevalDistinct_3 u).natDegree < d := by
  have : (aevalDistinct_3 u).natDegree ≤ d - 1 := natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    ext j
    rw [aevalDistinctEqInl, dite_eq_right (by omega)]
    simp
  omega

theorem aevalDistinctLeN (u : PlaceCarrier d n → k) (i : ℕ) : ((aevalDistinct_3 u).coeff i).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [aevalDistinctEqInl]
    split_ifs <;> first | omega | rfl

theorem mvPolynomialEqInr_9 (u : PlaceCarrier d n → k) (c : Fin 3) (v : k) :
    (mvPolynomialInProof_130 u c).eval v = ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * v ^ (j : ℕ) := by
  simp [mvPolynomialInProof_130, eval_finsetSum]

theorem aevalDistinctEqInl_2 (u : PlaceCarrier d n → k) (x y : k) : (aevalDistinct_3 u).evalEval x y =
    ∑ i : Fin d, ∑ j : Fin (n + 1), u (.inl (i, j)) * (x ^ (j : ℕ) * y ^ (i : ℕ)) := by
  simp [aevalDistinct_3, Polynomial.evalEval, eval_finsetSum, mul_assoc]

end Field

section System

abbrev mvPolynomialPlaceCarrier_2 (x : PlaceCarrier d n) : MvPolynomial (PlaceCarrier d n) ℤ := MvPolynomial.X x

def mvPolynomialPlaceCarrier_5 (z : Fin 2 → ℤ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  ∑ i : Fin d, ∑ j : Fin (n + 1), MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mvPolynomialPlaceCarrier_2 (.inl (i, j))

def mvPolynomialPlaceCarrier_8 (c : Fin 3) (a b : MvPolynomial (PlaceCarrier d n) ℤ) (e : ℕ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  ∑ j : Fin (n + 1), mvPolynomialPlaceCarrier_2 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)

def mvPolynomialPlaceCarrier_3 (t : ℤ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  ∑ j : Fin (n + 1), MvPolynomial.C (t ^ (j : ℕ)) * mvPolynomialPlaceCarrier_2 (.inr (.inl (0, j)))

def hNeBoundedDegree (z : Fin 2 → ℤ) : MvPolynomial (PlaceCarrier d n) ℤ :=
  MvPolynomial.C (z 0) * (mvPolynomialPlaceCarrier_5 z - mvPolynomialPlaceCarrier_2 (.inr (.inr 0)) * mvPolynomialPlaceCarrier_3 (z 0)) *
    (mvPolynomialPlaceCarrier_5 z - mvPolynomialPlaceCarrier_2 (.inr (.inr 1)) * mvPolynomialPlaceCarrier_3 (z 0)) *
      mvPolynomialPlaceCarrier_8 2 (mvPolynomialPlaceCarrier_5 z) (mvPolynomialPlaceCarrier_3 (z 0)) n - mvPolynomialPlaceCarrier_8 1 (mvPolynomialPlaceCarrier_5 z) (mvPolynomialPlaceCarrier_3 (z 0)) (n + 2)

def adjugateEqPerm (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (PlaceCarrier d n) ℤ :=
  mvPolynomialPlaceCarrier_2 (.inl (i₀, j₀)) * mvPolynomialPlaceCarrier_2 (.inr (.inl (0, e))) -
    mvPolynomialPlaceCarrier_2 (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then mvPolynomialPlaceCarrier_2 (.inr (.inl (0, j₀))) else 0)

def mvPolynomialPlaceCarrier_9 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial (PlaceCarrier d n) ℤ :=
  mvPolynomialPlaceCarrier_2 (.inr (.inr 2)) * (mvPolynomialPlaceCarrier_2 (.inr (.inr 0)) - mvPolynomialPlaceCarrier_2 (.inr (.inr 1))) *
    mvPolynomialPlaceCarrier_8 1 (mvPolynomialPlaceCarrier_2 (.inr (.inr 0))) 1 n * mvPolynomialPlaceCarrier_8 1 (mvPolynomialPlaceCarrier_2 (.inr (.inr 1))) 1 n *
      mvPolynomialPlaceCarrier_2 (.inr (.inl (0, e))) * adjugateEqPerm i₀ i₁ j₀ e - 1

def matrixCard (T : Finset (Fin 2 → ℤ)) (E : Finset ℤ) (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    Set (MvPolynomial (PlaceCarrier d n) ℤ) :=
  insert (mvPolynomialPlaceCarrier_9 i₀ i₁ j₀ e) (hNeBoundedDegree '' {z | z ∈ T ∧ z 0 ∉ E})

end System

section Values
variable {k : Type} [Field k] (u : PlaceCarrier d n → k)

theorem mvPolynomialEqInr_10 (c : Fin 3) (a b : MvPolynomial (PlaceCarrier d n) ℤ) (e : ℕ) :
    MvPolynomial.aeval u (mvPolynomialPlaceCarrier_8 c a b e) =
      ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * MvPolynomial.aeval u a ^ (j : ℕ) * MvPolynomial.aeval u b ^ (e - j) := by
  simp [mvPolynomialPlaceCarrier_8]

theorem inrEqMvPolynomial_3 (c : Fin 3) {a b : k} (hb : b ≠ 0) {e : ℕ} (he : n ≤ e) :
    ∑ j : Fin (n + 1), u (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j) = b ^ e * (mvPolynomialInProof_130 u c).eval (a / b) := by
  rw [mvPolynomialEqInr_9, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  rw [hm, Nat.add_sub_cancel_left, pow_add, div_pow]
  field_simp

theorem mvPolynomialIdentity_512 (t : ℤ) : MvPolynomial.aeval u (mvPolynomialPlaceCarrier_3 t) = (mvPolynomialInProof_130 u 0).eval (t : k) := by
  rw [mvPolynomialEqInr_9]
  simp [mvPolynomialPlaceCarrier_3, mul_comm]

theorem mvPolynomialEqAevalDistinct (z : Fin 2 → ℤ) :
    MvPolynomial.aeval u (mvPolynomialPlaceCarrier_5 z) = (aevalDistinct_3 u).evalEval (z 0 : k) (z 1 : k) := by
  rw [aevalDistinctEqInl_2]
  simp [mvPolynomialPlaceCarrier_5, mul_comm]

theorem aevalEqInr (z : Fin 2 → ℤ) (hb : (mvPolynomialInProof_130 u 0).eval (z 0 : k) ≠ 0) :
    MvPolynomial.aeval u (hNeBoundedDegree z) = (mvPolynomialInProof_130 u 0).eval (z 0 : k) ^ (n + 2) *
      (z 0 * (valueImpl (aevalDistinct_3 u) (mvPolynomialInProof_130 u 0) z - u (.inr (.inr 0))) *
        (valueImpl (aevalDistinct_3 u) (mvPolynomialInProof_130 u 0) z - u (.inr (.inr 1))) *
          (mvPolynomialInProof_130 u 2).eval (valueImpl (aevalDistinct_3 u) (mvPolynomialInProof_130 u 0) z) -
        (mvPolynomialInProof_130 u 1).eval (valueImpl (aevalDistinct_3 u) (mvPolynomialInProof_130 u 0) z)) := by
  simp only [hNeBoundedDegree, map_sub, map_mul, mvPolynomialEqInr_10, mvPolynomialIdentity_512, mvPolynomialEqAevalDistinct,
    MvPolynomial.aeval_X, eq_intCast, map_intCast]
  rw [inrEqMvPolynomial_3 u 2 hb le_rfl, inrEqMvPolynomial_3 u 1 hb (by omega)]
  have hvImpl : (aevalDistinct_3 u).evalEval (z 0 : k) (z 1 : k) =
      valueImpl (aevalDistinct_3 u) (mvPolynomialInProof_130 u 0) z * (mvPolynomialInProof_130 u 0).eval (z 0 : k) := by
    rw [valueImpl, div_mul_cancel₀ _ hb]
  rw [show (aevalDistinct_3 u).evalEval (z 0 : k) (z 1 : k) / (mvPolynomialInProof_130 u 0).eval (z 0 : k) =
    valueImpl (aevalDistinct_3 u) (mvPolynomialInProof_130 u 0) z from rfl, hvImpl]
  ring

theorem mvPolynomialEqInl_2 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) : MvPolynomial.aeval u (adjugateEqPerm i₀ i₁ j₀ e) =
    u (.inl (i₀, j₀)) * u (.inr (.inl (0, e))) -
      u (.inl (i₁, e)) * (if (i₀ : ℕ) = 0 then u (.inr (.inl (0, j₀))) else 0) := by
  simp only [adjugateEqPerm, map_sub, map_mul, MvPolynomial.aeval_X]
  split_ifs <;> simp

theorem mvPolynomialEqInr_8 (i₀ i₁ : Fin d) (j₀ e : Fin (n + 1)) :
    MvPolynomial.aeval u (mvPolynomialPlaceCarrier_9 i₀ i₁ j₀ e) = u (.inr (.inr 2)) * (u (.inr (.inr 0)) - u (.inr (.inr 1))) *
      (mvPolynomialInProof_130 u 1).eval (u (.inr (.inr 0))) * (mvPolynomialInProof_130 u 1).eval (u (.inr (.inr 1))) *
        u (.inr (.inl (0, e))) * MvPolynomial.aeval u (adjugateEqPerm i₀ i₁ j₀ e) - 1 := by
  simp only [mvPolynomialPlaceCarrier_9, map_sub, map_mul, map_one, mvPolynomialEqInr_10, MvPolynomial.aeval_X]
  rw [inrEqMvPolynomial_3 u 1 one_ne_zero le_rfl, inrEqMvPolynomial_3 u 1 one_ne_zero le_rfl]
  simp

end Values

section Data

theorem memInsertSubEqZero {F : Type} [Field F] [CharZero F] (S : F → Prop) (hCardIdentity_4 : S 0) {T : Finset (Fin 2 → ℤ)}
    {E : Finset ℤ} (hE : E.card ≤ n) {i₀ i₁ : Fin d} (hi₁ : (i₁ : ℕ) = 0) {j₀ e : Fin (n + 1)}
    (u : PlaceCarrier d n → F) (hS : ∀ x, S (u x)) (hu : AevalCondition_5 (matrixCard T E i₀ i₁ j₀ e) u) :
    EvalNatDegreeCondition S d (2 * n) T := by
  classical
  have hinv := hu _ (Set.mem_insert _ _)
  rw [mvPolynomialEqInr_8, sub_eq_zero] at hinv
  have hNeInProof := one_ne_zero (α := F)
  rw [← hinv] at hNeInProof
  simp only [mul_ne_zero_iff] at hNeInProof
  obtain ⟨⟨⟨⟨⟨-, hαβ⟩, hpα⟩, valuationEval_2⟩, hbe⟩, hm⟩ := hNeInProof
  have hcoeff : ∀ c : Fin 3, ∀ j, S ((mvPolynomialInProof_130 u c).coeff j) := fun c j => by
    rw [mvPolynomialEqInr_6]
    split_ifs
    exacts [hS _, hCardIdentity_4]
  have hB : mvPolynomialInProof_130 u 0 ≠ 0 := fun h => hbe (by
    have := congrArg (fun q : F[X] => q.coeff e) h
    simp only [mvPolynomialEqInr_6, dite_eq_left e.isLt, coeff_zero] at this
    exact this)
  refine ⟨aevalDistinct_3 u, mvPolynomialInProof_130 u 0, mvPolynomialInProof_130 u 1, mvPolynomialInProof_130 u 2, u (.inr (.inr 0)), u (.inr (.inr 1)),
    E ∪ ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (mvPolynomialInProof_130 u 0).eval (t : F) = 0),
    ⟨aevalDistinctLtD u (Nat.zero_lt_of_lt i₀.isLt), fun i => (aevalDistinctLeN u i).trans
      (by omega), hB, (mvPolynomialLeAdd_3 u 0).trans (by omega), fun i j => ?_, hcoeff 0⟩, ?_, sub_ne_zero.1 hαβ,
    hpα, valuationEval_2, (mvPolynomialLeAdd_3 u 1).trans (by omega), (mvPolynomialLeAdd_3 u 2).trans (by omega), hS _, hS _,
    fun j => ⟨hcoeff 1 j, hcoeff 2 j⟩, ?_, ?_⟩
  · rw [aevalDistinctEqInl]
    split_ifs
    exacts [hS _, hCardIdentity_4, hCardIdentity_4]
  · intro c hc
    have key : ∀ (i : Fin d) (j : Fin (n + 1)),
        u (.inl (i, j)) = if (i : ℕ) = 0 then c * u (.inr (.inl (0, j))) else 0 := by
      intro i j
      have h := congrArg (fun A : F[X][X] => (A.coeff i).coeff j) hc
      simp only [aevalDistinctEqInl, coeff_C] at h
      rw [dite_eq_left i.isLt, dite_eq_left j.isLt] at h
      rw [h]
      split_ifs <;> simp [mvPolynomialEqInr_6, not_lt.2 (Fin.is_le j)]
    refine hm ?_
    rw [mvPolynomialEqInl_2, key i₀ j₀, key i₁ e, hi₁]
    split_ifs <;> simp_all
    ring
  · refine (Finset.card_union_le _ _).trans ?_
    have : ((T.image fun z : Fin 2 → ℤ => z 0).filter fun t : ℤ => (mvPolynomialInProof_130 u 0).eval (t : F) = 0).card ≤ n := by
      refine (Finset.card_le_card_of_injOn (fun t : ℤ => (t : F)) (t := (mvPolynomialInProof_130 u 0).roots.toFinset) ?_
        (Int.cast_injective.injOn)).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans
          (mvPolynomialLeAdd_3 u 0)))
      intro t ht
      rw [Finset.mem_coe, Finset.mem_filter] at ht
      simp [Multiset.mem_toFinset, mem_roots hB, ht.2]
    omega
  · intro z hz hEIdentity_2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, not_or, not_and] at hEIdentity_2
    have hb : (mvPolynomialInProof_130 u 0).eval (z 0 : F) ≠ 0 := hEIdentity_2.2 ⟨z, hz, rfl⟩
    refine ⟨hb, ?_⟩
    have h := hu _ (Set.mem_insert_of_mem _ ⟨z, ⟨hz, hEIdentity_2.1⟩, rfl⟩)
    rw [aevalEqInr u z hb, mul_eq_zero] at h
    exact sub_eq_zero.1 (h.resolve_left (pow_ne_zero _ hb))

end Data

section Zero
variable {k : Type} [Field k]

theorem existsPlaceCarrierAevalCondition {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {A : k[X][X]} {B p r : k[X]} {α β : k}
    (hA : A.natDegree < d) (coeffInProof_62 : ∀ i, (A.coeff i).natDegree ≤ n) (hB : B.natDegree ≤ n) (hp : p.natDegree ≤ n)
    (hr : r.natDegree ≤ n) (hαβ : α ≠ β) (hpα : p.eval α ≠ 0) (valuationEval_2 : p.eval β ≠ 0)
    (hT : ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧
      z 0 * (valueImpl A B z - α) * (valueImpl A B z - β) * r.eval (valueImpl A B z) = p.eval (valueImpl A B z))
    {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hbe : B.coeff e ≠ 0)
    (hm : (A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0) ≠ 0) :
    ∃ u : PlaceCarrier d n → k, AevalCondition_5 (matrixCard T E i₀ i₁ j₀ e) u := by
  have hNeInProof : (α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 hαβ) hpα) valuationEval_2) hbe) hm
  obtain ⟨w, hw⟩ : ∃ w : k, 1 = w * ((α - β) * p.eval α * p.eval β * B.coeff e *
      ((A.coeff i₀).coeff j₀ * B.coeff e - (A.coeff i₁).coeff e * (if (i₀ : ℕ) = 0 then B.coeff j₀ else 0))) :=
    ⟨_, (inv_mul_cancel₀ hNeInProof).symm⟩
  set u : PlaceCarrier d n → k := Sum.elim (fun x => (A.coeff x.1).coeff x.2)
    (Sum.elim (fun x => (![B, p, r] x.1).coeff x.2) ![α, β, w])
  have aevalEqEvalEval : ∀ c : Fin 3, mvPolynomialInProof_130 u c = ![B, p, r] c := by
    intro c
    ext j
    rw [mvPolynomialEqInr_6]
    split_ifs with h
    · rfl
    · refine (coeff_eq_zero_of_natDegree_lt ?_).symm
      fin_cases c <;> simp <;> omega
  have hnum : aevalDistinct_3 u = A := by
    ext i j
    rw [aevalDistinctEqInl]
    split_ifs with h h'
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt ((coeffInProof_62 i).trans_lt (by omega))).symm
    · rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega)]
      simp
  have h0 : mvPolynomialInProof_130 u 0 = B := aevalEqEvalEval 0
  have h1 : mvPolynomialInProof_130 u 1 = p := aevalEqEvalEval 1
  have h2 : mvPolynomialInProof_130 u 2 = r := aevalEqEvalEval 2
  refine ⟨u, fun f hf => ?_⟩
  rcases hf with rfl | ⟨z, ⟨hz, hEIdentity_2⟩, rfl⟩
  · rw [mvPolynomialEqInr_8, mvPolynomialEqInl_2, h1]
    simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
    rw [sub_eq_zero, hw]
    split_ifs <;> simp <;> ring
  · obtain ⟨hb, hz'⟩ := hT z hz hEIdentity_2
    rw [← h0] at hb
    rw [aevalEqInr u z hb, hnum, h0, h1, h2]
    simp [u, hz']
end Zero

section PairFilterLogUpdateCommData
variable {σ : Type}

def SignIdentityWittVectorCondition (e s : ℕ) (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ e ∧ Bounded s P

theorem SignIdentityWittVectorCondition.mono {e e' s s' : ℕ} {P : MvPolynomial σ ℤ} (h : SignIdentityWittVectorCondition e s P) (he : e ≤ e') (hs : s ≤ s') :
    SignIdentityWittVectorCondition e' s' P :=
  ⟨h.1.trans he, (boundedDegree_2 σ σ s s' P 0).1 hs h.2⟩

theorem mvPolynomialInProof_815 (x : σ) : SignIdentityWittVectorCondition 1 1 (MvPolynomial.X x : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_X x).le, (boundedDegree_2 σ σ 0 0 0 0).2.2.1 x⟩

theorem mvPolynomialInProof_377 (e s : ℕ) : SignIdentityWittVectorCondition e s (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, (boundedDegree_2 σ σ s 0 0 0).2.1⟩

theorem mvPolynomialInProof_1003 {s : ℕ} {m : ℤ} (h : m.natAbs ≤ 2 ^ s) : SignIdentityWittVectorCondition 0 s (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  ⟨(MvPolynomial.totalDegree_C m).le, (boundedDegree_2 σ σ s 0 0 0).2.2.2.1 m h⟩

theorem mvPolynomialInProof_927 (e s : ℕ) : SignIdentityWittVectorCondition e s (1 : MvPolynomial σ ℤ) := by
  simpa using (mvPolynomialInProof_1003 (σ := σ) (s := s) (m := 1) (by simp [Nat.one_le_two_pow])).mono (Nat.zero_le e) le_rfl

theorem SignIdentityWittVectorCondition.intermediateFieldGt {e s : ℕ} {P Q : MvPolynomial σ ℤ} (hP : SignIdentityWittVectorCondition e s P) (hQ : SignIdentityWittVectorCondition e s Q) : SignIdentityWittVectorCondition e (s + 1) (P - Q) := by
  refine ⟨(MvPolynomial.totalDegree_sub _ _).trans (max_le hP.1 hQ.1), ?_⟩
  rw [sub_eq_add_neg]
  exact (boundedDegree_2 σ σ s s P (-Q)).2.2.2.2.2.1 hP.2 ((boundedDegree_2 σ σ s s Q 0).2.2.2.2.1 hQ.2)

theorem SignIdentityWittVectorCondition.mul {e e' s s' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : SignIdentityWittVectorCondition e s P) (hQ : SignIdentityWittVectorCondition e' s' Q) :
    SignIdentityWittVectorCondition (e + e') (s + s') (P * Q) :=
  ⟨(MvPolynomial.totalDegree_mul _ _).trans (add_le_add hP.1 hQ.1),
    (boundedDegree_2 σ σ s s' P Q).2.2.2.2.2.2.1 hP.2 hQ.2⟩

theorem SignIdentityWittVectorCondition.pow {e s : ℕ} {P : MvPolynomial σ ℤ} (hP : SignIdentityWittVectorCondition e s P) (m : ℕ) : SignIdentityWittVectorCondition (m * e) (m * s) (P ^ m) :=
  ⟨(MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hP.1),
    (boundedDegree_2 σ σ s 0 P 0).2.2.2.2.2.2.2.1 hP.2 m⟩

theorem cardMembership_25 {ι : Type} {e s : ℕ} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ t, SignIdentityWittVectorCondition e s (f i)) :
    SignIdentityWittVectorCondition e (s + t.card) (∑ i ∈ t, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := boundedDegree_2 σ ι s 0 0 0
  exact ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => (h i hi).1),
    (hsum t f fun i hi => (h i hi).2).1⟩

theorem SignIdentityWittVectorCondition.submoduleInProof_60 {e s : ℕ} {P : MvPolynomial σ ℤ} (h : SignIdentityWittVectorCondition e s P) : SizedImpl e s P := by
  refine ⟨h.1, ?_⟩
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast h.2.2
  have hexpImpl : (2 : ℝ) ^ s ≤ exp s := by
    rw [← mul_one (s : ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) s
  refine le_trans (le_of_eq ?_) (h2.trans hexpImpl)
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rfl

end PairFilterLogUpdateCommData

section MvPolynomialBoundedDegreeCondition_12
variable {L : ℕ}

theorem htermMvPolynomial_2 (hdn : d ≤ n) {z : Fin 2 → ℤ} (hz : ∀ i, (z i).natAbs ≤ 2 ^ L) :
    SignIdentityWittVectorCondition 1 ((2 * n + 1) * L + 2 * n + 2) (mvPolynomialPlaceCarrier_5 (d := d) (n := n) z) := by
  have htermImpl : ∀ (i : Fin d) (j : Fin (n + 1)), SignIdentityWittVectorCondition 1 (2 * n * L + 1)
      (MvPolynomial.C (z 0 ^ (j : ℕ) * z 1 ^ (i : ℕ)) * mvPolynomialPlaceCarrier_2 (d := d) (n := n) (.inl (i, j))) := by
    intro i j
    refine ((mvPolynomialInProof_1003 ?_).mul (mvPolynomialInProof_815 _)).mono (by omega) le_rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
    have hi : (i : ℕ) ≤ n := (Nat.le_of_lt i.isLt).trans hdn
    calc (z 0).natAbs ^ (j : ℕ) * (z 1).natAbs ^ (i : ℕ) ≤ (2 ^ L) ^ (j : ℕ) * (2 ^ L) ^ (i : ℕ) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hz 0) _) (Nat.pow_le_pow_left (hz 1) _)
      _ = 2 ^ (L * j + L * i) := by rw [pow_add, pow_mul, pow_mul]
      _ ≤ 2 ^ (2 * n * L) := Nat.pow_le_pow_right (by norm_num) (by
          calc L * j + L * i ≤ L * n + L * n := add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hi)
            _ = 2 * n * L := by ring)
  have := cardMembership_25 Finset.univ _ fun i (_ : i ∈ Finset.univ) =>
    cardMembership_25 Finset.univ _ fun j (_ : j ∈ Finset.univ) => htermImpl i j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem htermMvPolynomial {t : ℤ} (ht : t.natAbs ≤ 2 ^ L) :
    SignIdentityWittVectorCondition 1 ((2 * n + 1) * L + 2 * n + 2) (mvPolynomialPlaceCarrier_3 (d := d) (n := n) t) := by
  have htermImpl : ∀ j : Fin (n + 1), SignIdentityWittVectorCondition 1 (n * L + 1)
      (MvPolynomial.C (t ^ (j : ℕ)) * mvPolynomialPlaceCarrier_2 (d := d) (n := n) (.inr (.inl (0, j)))) := by
    intro j
    refine ((mvPolynomialInProof_1003 ?_).mul (mvPolynomialInProof_815 _)).mono (by omega) le_rfl
    rw [Int.natAbs_pow]
    calc t.natAbs ^ (j : ℕ) ≤ (2 ^ L) ^ (j : ℕ) := Nat.pow_le_pow_left ht _
      _ = 2 ^ (L * j) := by rw [pow_mul]
      _ ≤ 2 ^ (n * L) := Nat.pow_le_pow_right (by norm_num) (by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.isLt))
  have := cardMembership_25 Finset.univ _ fun j (_ : j ∈ Finset.univ) => htermImpl j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this.mono le_rfl (by nlinarith)

theorem htermInr {s e : ℕ} {a b : MvPolynomial (PlaceCarrier d n) ℤ} (ha : SignIdentityWittVectorCondition 1 s a) (hb : SignIdentityWittVectorCondition 1 s b)
    (hs : 1 ≤ s) (he : n ≤ e) (c : Fin 3) : SignIdentityWittVectorCondition (e + 1) ((e + 1) * s + (n + 1)) (mvPolynomialPlaceCarrier_8 c a b e) := by
  have htermImpl : ∀ j : Fin (n + 1), SignIdentityWittVectorCondition (e + 1) ((e + 1) * s)
      (mvPolynomialPlaceCarrier_2 (.inr (.inl (c, j))) * a ^ (j : ℕ) * b ^ (e - j)) := by
    intro j
    have hj : (j : ℕ) ≤ e := by have := j.isLt; omega
    have h1 : 1 + (j : ℕ) * 1 + (e - j) * 1 = e + 1 := by omega
    have h2 : s + (j : ℕ) * s + (e - j) * s = (e + 1) * s := by
      rw [← h1]
      ring
    exact ((((mvPolynomialInProof_815 _).mono le_rfl hs).mul (ha.pow j)).mul (hb.pow (e - j))).mono h1.le h2.le
  have := cardMembership_25 Finset.univ _ fun j (_ : j ∈ Finset.univ) => htermImpl j
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact this

theorem matrixCard_8 {T : Finset (Fin 2 → ℤ)} {E : Finset ℤ} {i₀ i₁ : Fin d} {j₀ e : Fin (n + 1)} (hdn : d ≤ n)
    (hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ L) : ∀ f ∈ matrixCard T E i₀ i₁ j₀ e,
      SignIdentityWittVectorCondition ((n + 3) ^ 2) ((2 * n + 8) * ((2 * n + 1) * L + 2 * n + 2) + 2 * n + 4) f := by
  set S := (2 * n + 1) * L + 2 * n + 2 with hS
  have hX : ∀ x : PlaceCarrier d n, SignIdentityWittVectorCondition 1 S (mvPolynomialPlaceCarrier_2 x) := fun x => (mvPolynomialInProof_815 x).mono le_rfl (by omega)
  have h1 : SignIdentityWittVectorCondition 1 S (1 : MvPolynomial (PlaceCarrier d n) ℤ) := mvPolynomialInProof_927 1 S
  rintro f (rfl | ⟨z, ⟨hzT, -⟩, rfl⟩)
  · have hαβ := (hX (.inr (.inr 0))).intermediateFieldGt (hX (.inr (.inr 1)))
    have hpα := htermInr (hX (.inr (.inr 0))) h1 (by omega) le_rfl 1
    have valuationEval_2 := htermInr (hX (.inr (.inr 1))) h1 (by omega) le_rfl 1
    have hAevalIdentity_34 : SignIdentityWittVectorCondition 1 S (if (i₀ : ℕ) = 0 then mvPolynomialPlaceCarrier_2 (d := d) (n := n) (.inr (.inl (0, j₀))) else 0) := by
      split_ifs
      exacts [hX _, mvPolynomialInProof_377 1 S]
    have hminImpl := ((hX (.inl (i₀, j₀))).mul (hX (.inr (.inl (0, e))))).intermediateFieldGt ((hX (.inl (i₁, e))).mul hAevalIdentity_34)
    have hprodImpl := (((((hX (.inr (.inr 2))).mul hαβ).mul hpα).mul valuationEval_2).mul (hX (.inr (.inl (0, e))))).mul hminImpl
    exact (hprodImpl.mono (by nlinarith) (by nlinarith)).intermediateFieldGt (mvPolynomialInProof_927 _ _)
  · have hA := htermMvPolynomial_2 (d := d) hdn (hz z hzT)
    have hB := htermMvPolynomial (d := d) (n := n) (hz z hzT 0)
    have hC : SignIdentityWittVectorCondition 1 S (MvPolynomial.C (z 0) : MvPolynomial (PlaceCarrier d n) ℤ) :=
      (mvPolynomialInProof_1003 ((hz z hzT 0).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))).mono (by omega) le_rfl
    have hD : ∀ x, SignIdentityWittVectorCondition 2 (S + S + 1) (mvPolynomialPlaceCarrier_5 (d := d) (n := n) z - mvPolynomialPlaceCarrier_2 x * mvPolynomialPlaceCarrier_3 (z 0)) :=
      fun x => (hA.mono (by omega) (by omega)).intermediateFieldGt ((hX x).mul hB)
    have h2 := htermInr hA hB (by omega) le_rfl 2
    have h3 := htermInr hA hB (by omega) (by omega : n ≤ n + 2) 1
    have hprodImpl := ((hC.mul (hD (.inr (.inr 0)))).mul (hD (.inr (.inr 1)))).mul h2
    exact (hprodImpl.mono (by nlinarith) (by nlinarith)).intermediateFieldGt (h3.mono (by nlinarith) (by nlinarith))

end MvPolynomialBoundedDegreeCondition_12

section Bounds

theorem natAbsLeG {J : ℝ} {m : ℤ} (h : |(m : ℝ)| ≤ exp J) : m.natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := by
  have h1 : exp J ≤ exp (⌈J⌉₊ : ℝ) := exp_le_exp.2 (Nat.le_ceil J)
  have h2 : exp (⌈J⌉₊ : ℝ) ≤ (2 : ℝ) ^ (2 * ⌈J⌉₊) := by
    rw [← mul_one (⌈J⌉₊ : ℝ), Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le (by norm_num; linarith [Real.exp_one_lt_d9]) _
  have : ((m.natAbs : ℕ) : ℝ) ≤ ((2 ^ (2 * ⌈J⌉₊) : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs, Int.cast_abs]
    linarith
  exact_mod_cast this

def rootAck (n : ℕ) : ℕ := (2 * n + 8) * (6 * n + 4) + 2 * n + 5

theorem valueLePow_2 {G G' : ℕ → ℕ} (hG : Lift G G') (n : ℕ) : G ((n + 3) ^ 2) * (2 * rootAck n) ≤ G' n := by
  have g1 : n + 3 ≤ G^[3] n := hG.1.addLeMax 3 n
  have g2 : (n + 3) ^ 2 ≤ G^[4] n := by
    rw [sq]
    exact hG.1.mulLeMax g1 g1
  have continuousLinearMapInProof : G ((n + 3) ^ 2) ≤ G^[5] n := hG.1.powBoundInProof_4 g2
  have subgroupInProof_2 : n + 12 ≤ G^[12] n := hG.1.addLeMax 12 n
  have decayLog : (n + 12) * (n + 12) ≤ G^[13] n := hG.1.mulLeMax subgroupInProof_2 subgroupInProof_2
  have liftExistsNatGe : (n + 12) * (n + 12) * (n + 12) ≤ G^[14] n := hG.1.mulLeMax decayLog (hG.1.up subgroupInProof_2 (by norm_num))
  have impLieMem : 2 * rootAck n ≤ G^[14] n := le_trans (by unfold rootAck; nlinarith) liftExistsNatGe
  have subDep_3 : G ((n + 3) ^ 2) * (2 * rootAck n) ≤ G^[15] n := hG.1.mulLeMax (hG.1.up continuousLinearMapInProof (by norm_num)) impLieMem
  exact hG.le subDep_3 (by norm_num)

theorem cardLePow (n K : ℕ) (hK : 1 ≤ K) :
    1 + ((2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) + 2 * n + 4) ≤ rootAck n * K := by
  unfold rootAck
  have h1 : (2 * n + 1) * (2 * K) + 2 * n + 2 ≤ (6 * n + 4) * K := by nlinarith
  have h2 : (2 * n + 8) * ((2 * n + 1) * (2 * K) + 2 * n + 2) ≤ (2 * n + 8) * ((6 * n + 4) * K) :=
    Nat.mul_le_mul_left _ h1
  nlinarith

end Bounds

end VecHeadVecTailTheory

open Polynomial Arithmetic.V.EffectiveForm NumberField Height Real VecHeadVecTailTheory in
theorem liftInProof_13 : ∀ (G G' : ℕ → ℕ) (hG : Lift G G') (zero : MvPolynomialCardCondition_15 G), TendstoIdealMembershipCondition G' EvalNatDegreeCondition := by
  intro G G' hG zero d n J T hdn hJImpl hT hD
  obtain ⟨A, B, p, r, α, β, E, ⟨gam_3, coeffInProof_62, hB0, hNatDegreeLeN_3, -, -⟩, hasCompactSupportInProof_5, hαβ, hpα, valuationEval_2, hp, hr, -, -, -, hE, zeroRe⟩ := hD
  have hd : 0 < d := by omega
  have hbe : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hB0
  obtain ⟨i, j, hij⟩ : ∃ i j, (A.coeff i).coeff j ≠
      ((C (C ((A.coeff 0).coeff B.natDegree / B.coeff B.natDegree) * B)).coeff i).coeff j := by
    by_contra! h
    exact hasCompactSupportInProof_5 _ (Polynomial.ext fun i => Polynomial.ext fun j => h i j)
  have hi : i < d := by
    by_contra hi
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree < i by omega), coeff_C, ite_eq_right (by omega)]
  have hj : j < n + 1 := by
    by_contra hj
    refine hij ?_
    rw [coeff_eq_zero_of_natDegree_lt (p := A.coeff i) (n := j) ((coeffInProof_62 i).trans_lt (by omega)), coeff_C]
    split_ifs
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := B) (n := j) (hNatDegreeLeN_3.trans_lt (by omega)), mul_zero]
    · rfl
  have hm : (A.coeff i).coeff j * B.coeff B.natDegree -
      (A.coeff 0).coeff B.natDegree * (if i = 0 then B.coeff j else 0) ≠ 0 := by
    intro h0
    refine hij ?_
    rw [coeff_C]
    split_ifs at h0 ⊢ with hi0Impl
    · rw [coeff_C_mul]
      field_simp
      linear_combination h0
    · rw [mul_zero, sub_zero, mul_eq_zero] at h0
      rw [coeff_zero]
      exact h0.resolve_right hbe
  obtain ⟨u, hu⟩ := existsPlaceCarrierAevalCondition (E := E) (i₀ := ⟨i, hi⟩) (i₁ := ⟨0, hd⟩) (j₀ := ⟨j, hj⟩)
    (e := ⟨B.natDegree, by omega⟩) gam_3 coeffInProof_62 hNatDegreeLeN_3 hp hr hαβ hpα valuationEval_2 zeroRe hbe hm
  have hz : ∀ z ∈ T, ∀ i, (z i).natAbs ≤ 2 ^ (2 * ⌈J⌉₊) := fun z hz i => natAbsLeG (hT z hz i)
  have hcard : Fintype.card (PlaceCarrier d n) ≤ (n + 3) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith
  obtain ⟨F, _, _, v, finsuppSingle_53, hvImpl, hFinrankIdentity⟩ := zero ((n + 3) ^ 2) _ (PlaceCarrier d n) _ hcard (Nat.cast_nonneg _)
    (fun f hf => (matrixCard_8 hdn hz f hf).submoduleInProof_60) ⟨u, hu⟩
  have hK : 1 ≤ ⌈J⌉₊ := Nat.one_le_iff_ne_zero.2 (by simp; linarith)
  have hMulNonneg_4 : (⌈J⌉₊ : ℝ) ≤ 2 * J := by linarith [Nat.ceil_lt_add_one (show 0 ≤ J by linarith)]
  have hN := valueLePow_2 hG n
  have key : (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
      G' n * J := by
    have h1 : (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ)) ≤
        rootAck n * (2 * J) := by
      have := cardLePow n ⌈J⌉₊ hK
      have h' : ((1 + ((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4) : ℕ) : ℝ) ≤
          ((rootAck n * ⌈J⌉₊ : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h' ⊢
      nlinarith [(Nat.cast_nonneg (rootAck n) : (0 : ℝ) ≤ _)]
    have hN' : (G ((n + 3) ^ 2) : ℝ) * (2 * rootAck n) ≤ G' n := by exact_mod_cast hN
    calc (G ((n + 3) ^ 2) : ℝ) * (1 + (((2 * n + 8) * ((2 * n + 1) * (2 * ⌈J⌉₊) + 2 * n + 2) + 2 * n + 4 : ℕ) : ℝ))
        ≤ G ((n + 3) ^ 2) * (rootAck n * (2 * J)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = G ((n + 3) ^ 2) * (2 * rootAck n) * J := by ring
      _ ≤ G' n * J := mul_le_mul_of_nonneg_right hN' (by linarith)
  have hPolynomialDvdG : G ((n + 3) ^ 2) ≤ G' n :=
    le_trans (Nat.le_mul_of_pos_right _ (by unfold rootAck; omega)) hN
  refine ⟨F, _, _, ⟨finsuppSingle_53.1.trans hPolynomialDvdG, finsuppSingle_53.2.trans key⟩,
    memInsertSubEqZero _ ?_ (by omega) rfl v (fun x => (hFinrankIdentity x).trans key) hvImpl⟩
  simp only [logHeight₁_zero]
  positivity

end Corollaries.IntegralPointsOnCurves
