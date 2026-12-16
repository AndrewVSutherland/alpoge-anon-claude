import P.DiophantineApplications.PolynomialValueRadicals.Count

noncomputable section

namespace Arithmetic.LevelSeven.Field

open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.ExplicitInequalitiesImpl IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers

namespace totalDegreeSum

def initInProof (al x0 x1 : ℤ) : Fin 4 → Fin 3 → ℤ :=
  ![![1, -al, x0], ![0, 1, x1], ![0, 0, 1], ![-1, al - 1, -(x0 + x1 + 1)]]

def mvPolynomialInProof_810 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (fun j : Fin 3 => natDegreeNeEval (initInProof al x0 x1) 1 (X 0) (X 1) j.castSucc) G

def expLeY {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem evalIdentity_86 {σ : Type} (G : MvPolynomial σ ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (r : ℚ) (v : σ → ℚ) : aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdegImpl
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdegImpl, Finsupp.sum]

theorem aevalIdentity_733 {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (r : K) (v : σ → K) :
    aeval (fun j => r * v j) G = r ^ e * aeval v G := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := he (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdegImpl
  rw [mul_left_comm]
  congr 1
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hdegImpl, Finsupp.sum]

theorem evalEqAeval_29 {σ K : Type} [CommRing K] (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : K) = aeval (fun j => (r j : K)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem aevalIdentity_603 {σ K : Type} [Field K] [CharZero K] (G : MvPolynomial σ ℤ) (v : σ → K) :
    aeval v (map (Int.castRingHom ℚ) G) = aeval v G := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem evalLtTaylor {K : Type} [Field K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (al x0 x1 : ℤ) (s : Fin 4 → K) (hs : IsNondegenerateZeroSum s)
    (hsG : aeval (Fin.init s) G = 0) (hb : s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0) :
    (∀ j, ∑ i, initInProof al x0 x1 i j = 0) ∧
      (∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval (initInProof al x0 x1) z x y) ∧
      (∀ i, s i = (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)) * natDegreeNeEval (initInProof al x0 x1) 1
        ((s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)))
        (s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))) i) ∧
      aeval ![(s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
        s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2))] (mvPolynomialInProof_810 G al x0 x1) = 0 := by
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  obtain ⟨A, hA⟩ : ∃ A, A = s 1 - x1 * s 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s 0 - x0 * s 2 + al * A := ⟨_, rfl⟩
  rw [← hA, ← hB] at hb ⊢
  have h0 : s 0 = B - al * A + x0 * s 2 := by rw [hB]; ring
  have h1 : s 1 = A + x1 * s 2 := by rw [hA]; ring
  have h3 : s 3 = -B + (al - 1) * A - (x0 + x1 + 1) * s 2 := by
    rw [hB, hA]; linear_combination hsum
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [initInProof, Fin.sum_univ_four]
  · intro v hvImpl
    have hv' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hvImpl
    refine ⟨v 0 - x0 * v 2 + al * (v 1 - x1 * v 2), v 1 - x1 * v 2, v 2, ?_⟩
    funext i
    fin_cases i <;> simp [natDegreeNeEval, initInProof]
    linarith
  · intro i
    fin_cases i <;> simp only [natDegreeNeEval, initInProof] <;> simp <;> field_simp <;>
      simp only [h0, h1, h3] <;> ring
  · unfold mvPolynomialInProof_810
    rw [aeval_eq_bind₁, aeval_bind₁]
    have hptImpl : (fun j : Fin 3 => aeval ![A / B, s 2 / B]
        (natDegreeNeEval (initInProof al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc)) =
        fun j => B⁻¹ * Fin.init s j := by
      funext j
      fin_cases j <;> simp [natDegreeNeEval, initInProof, Fin.init] <;> field_simp <;> simp only [h0, h1] <;> ring
    rw [hptImpl, aevalIdentity_733 G e he, hsG, mul_zero]

theorem polynomialLeNatDegree {σ τ : Type} (G : MvPolynomial σ ℤ) (g : σ → MvPolynomial τ ℤ)
    (hg : ∀ i, (g i).totalDegree ≤ 1) : (aeval g G).totalDegree ≤ G.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (d i) (hg i))

theorem castRingHomEqEval {σ : Type} (G : MvPolynomial σ ℤ) (r : σ → ℤ) :
    ((eval r G : ℤ) : ℚ) = aeval (fun j => (r j : ℚ)) G := by
  rw [aeval_def, eval₂_eq, eval_eq]
  push_cast
  rfl

theorem aevalNeZero_7 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0)
    (he : G.IsHomogeneous e) : (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  intro hD0
  apply hG
  have hF : (G * X 2).IsHomogeneous (e + 1) := he.mul (isHomogeneous_X _ _)
  have h0 : G * X 2 = 0 := by
    refine hF.eq_zero_of_forall_eval_eq_zero fun r => ?_
    rw [eval_mul, eval_X]
    by_cases hr : r 2 = 0
    · simp [hr]
    apply mul_eq_zero_of_left
    have hrq : (r 2 : ℚ) ≠ 0 := by exact_mod_cast hr
    have key : ((eval r G : ℤ) : ℚ) = (r 2 : ℚ) ^ e *
        aeval ![(r 0 : ℚ) / r 2, (r 1 : ℚ) / r 2]
          (aeval ![X 0, X 1, 1] G : MvPolynomial (Fin 2) ℤ) := by
      rw [castRingHomEqEval, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁, ← evalIdentity_86 G e he]
      refine congrArg (fun f => aeval f G) ?_
      funext j
      fin_cases j <;> simp <;> field_simp
    rw [hD0, map_zero, mul_zero] at key
    exact_mod_cast key
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem valuationLtOne_4 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G ≠ 0) (he : G.IsHomogeneous e) :
    ∃ x0 x1 : ℤ, 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e ∧ eval ![x0, x1, 1] G ≠ 0 := by
  set D : MvPolynomial (Fin 2) ℤ := aeval ![X 0, X 1, 1] G with denInProof_12
  have hD : D ≠ 0 := aevalNeZero_7 G e hG he
  have hDe : D.totalDegree ≤ e := by
    refine (polynomialLeNatDegree G _ fun i => ?_).trans (by rw [he.totalDegree hG])
    fin_cases i <;> simp [totalDegree_X]
  obtain ⟨t, ht, htd⟩ := Finset.exists_mem_eq_sup D.support (support_nonempty.mpr hD)
    fun s => s.sum fun _ e => e
  have coeffInProof_52 : D.totalDegree = Finsupp.degree t := htd
  obtain ⟨p, hpS, hp⟩ := combinatorial_nullstellensatz_exists_eval_nonzero D t
    (mem_support_iff.mp ht) coeffInProof_52 (fun _ => Finset.Icc (0 : ℤ) e) fun i => by
      have h1 : t i ≤ D.totalDegree :=
        (monomial_le_degreeOf i ht).trans (degreeOf_le_totalDegree _ _)
      simp only [Int.card_Icc]
      omega
  refine ⟨p 0, p 1, (Finset.mem_Icc.mp (hpS 0)).1, (Finset.mem_Icc.mp (hpS 0)).2,
    (Finset.mem_Icc.mp (hpS 1)).1, (Finset.mem_Icc.mp (hpS 1)).2, ?_⟩
  have : eval p D = eval ![p 0, p 1, 1] G := by
    simp only [← aeval_eq_eval]
    rw [denInProof_12, aeval_eq_bind₁ ![X 0, X 1, 1], aeval_bind₁]
    refine congrArg (fun f => aeval f G) ?_
    funext j
    fin_cases j <;> simp
  rwa [← this]

theorem coeffIdentity_306 {σ : Type} (P : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : P.support ⊆ S) : expLeY P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem addBound_173 {σ : Type} (P Q : MvPolynomial σ ℤ) : expLeY (P + Q) ≤ expLeY P + expLeY Q := by
  classical
  rw [coeffIdentity_306 (P + Q) (P.support ∪ Q.support) support_add,
    coeffIdentity_306 P _ Finset.subset_union_left, coeffIdentity_306 Q _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]; exact Int.natAbs_add_le _ _

theorem monomialLeNatAbs_2 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    expLeY (∑ i ∈ s, f i) ≤ ∑ i ∈ s, expLeY (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expLeY]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addBound_173 _ _).trans (by omega)

theorem monomialLeNatAbs {σ : Type} (d : σ →₀ ℕ) (a : ℤ) : expLeY (monomial d a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [expLeY, ha]
  · simp [expLeY, support_monomial, ha]

theorem mulBoundInProof_252 {σ : Type} (P Q : MvPolynomial σ ℤ) : expLeY (P * Q) ≤ expLeY P * expLeY Q := by
  classical
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp
  rw [h, show expLeY P * expLeY Q =
      ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs by
        rw [expLeY, expLeY, Finset.sum_mul_sum]]
  refine (monomialLeNatAbs_2 _ _).trans (Finset.sum_le_sum fun a _ => (monomialLeNatAbs_2 _ _).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun b _ => by rw [monomialLeNatAbs, Int.natAbs_mul]

theorem mvPolynomialEqOne_30 {σ : Type} : expLeY (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', monomialLeNatAbs]; rfl

theorem powBoundInProof_1483 {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) : expLeY (P ^ n) ≤ expLeY P ^ n := by
  induction n with
  | zero => simp [mvPolynomialEqOne_30]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_252 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem prodBound_53 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    expLeY (∏ i ∈ s, f i) ≤ ∏ i ∈ s, expLeY (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvPolynomialEqOne_30]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mulBoundInProof_252 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem aevalLePow_5 {σ τ : Type} (G : MvPolynomial σ ℤ) (e M : ℕ) (hG : G.totalDegree ≤ e)
    (hM : 1 ≤ M) (g : σ → MvPolynomial τ ℤ) (hg : ∀ i, expLeY (g i) ≤ M) :
    expLeY (aeval g G) ≤ expLeY G * M ^ e := by
  rw [aeval_def, eval₂_eq]
  refine (monomialLeNatAbs_2 _ _).trans ?_
  rw [expLeY, Finset.sum_mul]
  refine Finset.sum_le_sum fun d hd => ?_
  refine (mulBoundInProof_252 _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [algebraMap_eq, ← monomial_zero', monomialLeNatAbs]
  · refine (prodBound_53 _ _).trans ?_
    calc ∏ i ∈ d.support, expLeY (g i ^ d i) ≤ ∏ i ∈ d.support, M ^ d i :=
          Finset.prod_le_prod fun i _ => (powBoundInProof_1483 _ _).trans (Nat.pow_le_pow_left (hg i) _)
      _ = M ^ (d.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum]
      _ ≤ M ^ e := Nat.pow_le_pow_right hM ((le_totalDegree hd).trans hG)

theorem powBoundInProof_1435 (m : ℕ) : 3 * (m + 1) ^ 2 + 2 * m + 1 ≤ 2 ^ (2 * m + 3) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2 * (m + 1) + 3 = 2 * m + 3 + 2 by ring, pow_add]
    nlinarith

theorem mvPolynomialEqZero_10 {σ : Type} (n : ℤ) : ((n : MvPolynomial σ ℤ)).totalDegree = 0 := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, totalDegree_C]

theorem mvPolynomialEqNatAbs_4 {σ : Type} (n : ℤ) : expLeY (n : MvPolynomial σ ℤ) = n.natAbs := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) n, ← monomial_zero', monomialLeNatAbs]

theorem mvPolynomialEqOne_28 {σ : Type} (i : σ) : expLeY (X i : MvPolynomial σ ℤ) = 1 := by
  rw [X, monomialLeNatAbs]; rfl

theorem mvPolynomialLeOne_37 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (natDegreeNeEval c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).totalDegree ≤ 1 := by
  unfold natDegreeNeEval
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [mul_one, mvPolynomialEqZero_10]; omega
  · refine (totalDegree_mul _ _).trans ?_
    rw [mvPolynomialEqZero_10, totalDegree_X]
  · refine (totalDegree_mul _ _).trans ?_
    rw [mvPolynomialEqZero_10, totalDegree_X]

theorem mvPolynomialLeNatAbs_4 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    expLeY (natDegreeNeEval c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i) ≤
      (c i 0).natAbs + (c i 1).natAbs + (c i 2).natAbs := by
  unfold natDegreeNeEval
  refine (addBound_173 _ _).trans (Nat.add_le_add ((addBound_173 _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
  · rw [mul_one, mvPolynomialEqNatAbs_4]
  · refine (mulBoundInProof_252 _ _).trans ?_
    rw [mvPolynomialEqNatAbs_4, mvPolynomialEqOne_28, mul_one]
  · refine (mulBoundInProof_252 _ _).trans ?_
    rw [mvPolynomialEqNatAbs_4, mvPolynomialEqOne_28, mul_one]

theorem finCasesAbsLe (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 4)
    (j : Fin 3) :
    |initInProof al x0 x1 i j| ≤ al + x0 + x1 + 1 := by
  fin_cases i <;> fin_cases j <;> simp [initInProof]
  all_goals first
    | linarith
    | (rw [abs_le]; constructor <;> linarith)

theorem mvPolynomialLeAdd_17 (al x0 x1 : ℤ) (ha : 0 ≤ al) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (i : Fin 3) :
    ((expLeY (natDegreeNeEval (initInProof al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) : ℕ) : ℤ) ≤
      al + x0 + x1 + 1 := by
  refine (Nat.cast_le.mpr (mvPolynomialLeNatAbs_4 _ _)).trans ?_
  push_cast
  fin_cases i <;> simp [initInProof, abs_of_nonneg ha, abs_of_nonneg h0, abs_of_nonneg h1] <;> linarith

theorem size (m e : ℕ) (G : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e) (hem : e ≤ m)
    (hG : expLeY G ≤ 2 ^ (m * (m + 3))) (al x0 x1 : ℤ) (halImpl : 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2)
    (hx : 0 ≤ x0 ∧ x0 ≤ e ∧ 0 ≤ x1 ∧ x1 ≤ e) :
    Bounded ((m + 3) ^ 3) (mvPolynomialInProof_810 G al x0 x1) ∧
      ∀ i j, (initInProof al x0 x1 i j).natAbs ≤ 2 ^ ((m + 3) ^ 3) := by
  obtain ⟨ha0, ha1Impl⟩ := halImpl
  obtain ⟨h0, hMulNeMulNeZero_4, h1, lamInProof_79⟩ := hx
  set M : ℕ := 3 * (m + 1) ^ 2 + 2 * m + 1 with hMdefImpl
  have hsum : al + x0 + x1 + 1 ≤ (M : ℤ) := by
    have symbolInProof_4 : (e : ℤ) ≤ m := by exact_mod_cast hem
    have hsq : ((e : ℤ) + 1) ^ 2 ≤ ((m : ℤ) + 1) ^ 2 := by nlinarith
    simp only [hMdefImpl]
    push_cast
    linarith
  have hM2 : M ≤ 2 ^ (2 * m + 3) := powBoundInProof_1435 m
  have hmono : 2 * m + 3 ≤ (m + 3) ^ 3 := by nlinarith
  have hM3 : M ≤ 2 ^ ((m + 3) ^ 3) := hM2.trans (Nat.pow_le_pow_right (by norm_num) hmono)
  have hcnImpl : ∀ i j, (initInProof al x0 x1 i j).natAbs ≤ M := fun i j => by
    have := (finCasesAbsLe al x0 x1 ha0 h0 h1 i j).trans hsum
    rw [← Int.natCast_natAbs] at this
    exact_mod_cast this
  have hRenameIdentity : G.totalDegree ≤ e := by
    by_cases hG0Impl : G = 0
    · simp [hG0Impl]
    · rw [he.totalDegree hG0Impl]
  have hdegImpl : (mvPolynomialInProof_810 G al x0 x1).totalDegree ≤ e :=
    (polynomialLeNatDegree G _ fun i => mvPolynomialLeOne_37 _ _).trans hRenameIdentity
  refine ⟨⟨hdegImpl.trans (hem.trans (by nlinarith)), ?_⟩, fun i j => (hcnImpl i j).trans hM3⟩
  change expLeY (mvPolynomialInProof_810 G al x0 x1) ≤ _
  have mulLeAdd : ∀ i : Fin 3,
      expLeY (natDegreeNeEval (initInProof al x0 x1) 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (Fin.castSucc i)) ≤ M :=
    fun i => by exact_mod_cast (mvPolynomialLeAdd_17 al x0 x1 ha0 h0 h1 i).trans hsum
  refine (aevalLePow_5 G e M hRenameIdentity (by omega) _ mulLeAdd).trans ?_
  calc expLeY G * M ^ e ≤ 2 ^ (m * (m + 3)) * (2 ^ (2 * m + 3)) ^ m :=
        Nat.mul_le_mul hG ((Nat.pow_le_pow_right (by omega) hem).trans (Nat.pow_le_pow_left hM2 m))
    _ = 2 ^ (m * (m + 3) + (2 * m + 3) * m) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ ((m + 3) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def mvPolynomialPolynomial_22 (σ R : Type) [CommRing R] :
    MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X

theorem monomialEqPolynomial_4 {σ R : Type} [CommRing R] (u : σ →₀ ℕ) (a : R) :
    mvPolynomialPolynomial_22 σ R (monomial u a) = Polynomial.monomial u.degree (monomial u a) := by
  rw [mvPolynomialPolynomial_22, aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq]
  simp only [mul_pow, Finsupp.prod_mul, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finsupp.prod, Finsupp.prod, Finsupp.prod, Finset.prod_pow_eq_pow_sum, map_mul, map_prod]
  simp only [map_pow]
  rw [Finsupp.degree_apply]
  ring

theorem coeffEqHomogeneousComponent_3 {σ R : Type} [CommRing R] (F : MvPolynomial σ R) (m : ℕ) :
    (mvPolynomialPolynomial_22 σ R F).coeff m = homogeneousComponent m F := by
  induction F using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [monomialEqPolynomial_4, Polynomial.coeff_monomial]
    ext d
    rw [coeff_homogeneousComponent, coeff_monomial]
    by_cases hud : u = d
    · subst hud
      by_cases h : u.degree = m <;> simp [h]
    · by_cases h : u.degree = m <;> simp [h, hud, coeff_monomial]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add]

theorem existsIsHomogeneous_2 {σ R : Type} [CommRing R] [IsDomain R] {P H : MvPolynomial σ R}
    {n : ℕ} (hH : H ≠ 0) (hn : H.IsHomogeneous n) (hP : P ∣ H) : ∃ d, P.IsHomogeneous d := by
  obtain ⟨Q, rfl⟩ := hP
  have hfg : mvPolynomialPolynomial_22 σ R P * mvPolynomialPolynomial_22 σ R Q =
      Polynomial.monomial n (P * Q) := by
    rw [← map_mul]
    ext m : 1
    rw [coeffEqHomogeneousComponent_3, Polynomial.coeff_monomial, homogeneousComponent_of_mem hn]
    by_cases h : m = n
    · simp [h]
    · simp [h, Ne.symm h]
  have hf : mvPolynomialPolynomial_22 σ R P ≠ 0 := by
    intro h
    rw [h, zero_mul] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have hg : mvPolynomialPolynomial_22 σ R Q ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfg
    exact hH ((Polynomial.monomial_eq_zero_iff _ _).mp hfg.symm)
  have h1 := Polynomial.natDegree_mul hf hg
  rw [hfg, Polynomial.natDegree_monomial_eq _ hH] at h1
  have h2 := Polynomial.natTrailingDegree_mul hf hg
  rw [hfg, Polynomial.natTrailingDegree_monomial hH] at h2
  have h3 := Polynomial.natTrailingDegree_le_natDegree (mvPolynomialPolynomial_22 σ R P)
  have h4 := Polynomial.natTrailingDegree_le_natDegree (mvPolynomialPolynomial_22 σ R Q)
  refine ⟨(mvPolynomialPolynomial_22 σ R P).natDegree, fun u hu => ?_⟩
  have hc : (homogeneousComponent u.degree P).coeff u ≠ 0 := by
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    exact hu
  rw [← coeffEqHomogeneousComponent_3] at hc
  rw [show (Finsupp.weight 1) u = u.degree by rw [Finsupp.degree_eq_weight_one]; rfl]
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with h | h
  · exact hc (by
      rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := mvPolynomialPolynomial_22 σ R P)
        (by omega)]
      simp)
  · exact hc (by rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; simp)

theorem evalIdentity_322 {σ : Type} (v : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (v i : ℚ)) (map (Int.castRingHom ℚ) P) = (eval v P : ℚ) := by
  rw [eval_map, eval, coe_eval₂Hom]
  have := eval₂_comp_left (Int.castRingHom ℚ) (RingHom.id ℤ) v P
  simp only [eq_intCast, RingHom.comp_id] at this
  exact this.symm

theorem castRingHomEqP {σ : Type} (P : MvPolynomial σ ℚ) (hP : ∀ a, ∃ z : ℤ, P.coeff a = z) :
    ∃ G : MvPolynomial σ ℤ, map (Int.castRingHom ℚ) G = P := by
  have : P ∈ Set.range (map (Int.castRingHom ℚ)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨a, -, rfl⟩ := hc
    obtain ⟨z, hz⟩ := hP a
    exact ⟨z, by simp [hz]⟩
  exact this

theorem isUnitDvdCastRingHom {K : Type} [Field K] [CharZero K] (k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hvImpl : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ k ∧ aeval v G = 0 ∧
      (∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p) ∧
      map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H := by
  classical
  have hinj : Function.Injective (map (σ := Fin 3) (Int.castRingHom ℚ)) :=
    map_injective _ (RingHom.injective_int _)
  set TrdegGeneralTypeCondition := map (Int.castRingHom ℚ) H with mvPolynomialEval_43
  have hMapZeroDistinct_20 : TrdegGeneralTypeCondition ≠ 0 := fun h => hH (hinj (by rw [← mvPolynomialEval_43, h, map_zero]))
  have hIsHomogeneousIdentity_12 : TrdegGeneralTypeCondition.IsHomogeneous k := hk.map _
  have polynomialAeval_26 : aeval v TrdegGeneralTypeCondition = 0 := by
    rw [mvPolynomialEval_43, aevalIdentity_603, hvImpl]
  obtain ⟨F, hSubmoduleDepIdentity, hVolumeIdentity⟩ : ∃ F ∈ UniqueFactorizationMonoid.factors TrdegGeneralTypeCondition, aeval v F = 0 := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hMapZeroDistinct_20
    have h := congrArg (aeval v) hu
    rw [map_mul, polynomialAeval_26, map_multiset_prod] at h
    have hu0 : aeval v (u : MvPolynomial (Fin 3) ℚ) ≠ 0 := (u.isUnit.map (aeval v)).ne_zero
    have h' := (mul_eq_zero.mp h).resolve_right hu0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h'
    obtain ⟨F, hF, hF0⟩ := h'
    exact ⟨F, hF, hF0⟩
  have hFirrImpl := UniqueFactorizationMonoid.irreducible_of_factor F hSubmoduleDepIdentity
  have hPolynomialAeval_2 := UniqueFactorizationMonoid.dvd_of_mem_factors hSubmoduleDepIdentity
  have hF0 : F ≠ 0 := hFirrImpl.ne_zero
  obtain ⟨e, hSubIdentity_3⟩ := existsIsHomogeneous_2 hMapZeroDistinct_20 hIsHomogeneousIdentity_12 hPolynomialAeval_2
  have mvPolynomialOptionEquivPolynomial : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hPolynomialAeval_2
    have hAevalGtElim : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hMapZeroDistinct_20 hQ
    have := totalDegree_mul_of_isDomain hF0 hAevalGtElim
    rw [← hQ, hIsHomogeneousIdentity_12.totalDegree hMapZeroDistinct_20, hSubIdentity_3.totalDegree hF0] at this
    omega
  have he1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    have htd : F.totalDegree = 0 := by rw [hSubIdentity_3.totalDegree hF0, he0]
    rw [totalDegree_eq_zero_iff_eq_C] at htd
    rw [htd, aeval_C] at hVolumeIdentity
    have hc0 : F.coeff 0 = 0 := (algebraMap ℚ K).injective (hVolumeIdentity.trans (map_zero _).symm)
    rw [hc0, C_0] at htd
    exact hF0 htd
  set D : ℕ := ∏ a ∈ F.support, (F.coeff a).den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD, Nat.cast_ne_zero, Finset.prod_ne_zero_iff]
    exact fun a _ => (F.coeff a).den_nz
  obtain ⟨EvalEvalCondition, hG0Impl⟩ := castRingHomEqP (C (D : ℚ) * F) (fun a => by
    rw [coeff_C_mul]
    by_cases haF : a ∈ F.support
    · obtain ⟨t, ht⟩ : (F.coeff a).den ∣ D := Finset.dvd_prod_of_mem _ haF
      refine ⟨(F.coeff a).num * t, ?_⟩
      rw [ht]
      push_cast
      rw [← Rat.mul_den_eq_num (F.coeff a)]
      ring
    · rw [notMem_support_iff.mp haF, mul_zero]
      exact ⟨0, by simp⟩)
  have hHFirrDistinct : EvalEvalCondition ≠ 0 := by
    rintro rfl
    rw [map_zero] at hG0Impl
    exact mul_ne_zero ((isUnit_iff_ne_zero.mpr hD0).map C).ne_zero hF0 hG0Impl.symm
  set g : ℤ := EvalEvalCondition.support.gcd EvalEvalCondition.coeff with hgdef
  have hg : ∀ a, g ∣ EvalEvalCondition.coeff a := by
    intro a
    by_cases ha : a ∈ EvalEvalCondition.support
    · exact Finset.gcd_dvd ha
    · rw [notMem_support_iff.mp ha]
      exact dvd_zero _
  have hg0 : g ≠ 0 := by
    rw [hgdef, Ne, Finset.gcd_eq_zero_iff]
    intro h
    apply hHFirrDistinct
    ext a
    by_cases ha : a ∈ EvalEvalCondition.support
    · simpa using h a ha
    · simpa using notMem_support_iff.mp ha
  obtain ⟨G, hG⟩ := castRingHomEqP (C ((g : ℚ)⁻¹) * map (Int.castRingHom ℚ) EvalEvalCondition) (fun a => by
    obtain ⟨t, ht⟩ := hg a
    refine ⟨t, ?_⟩
    rw [coeff_C_mul, coeff_map, ht]
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    simp only [eq_intCast, Int.cast_mul]
    field_simp)
  have hCoeffMemSubring : ∀ a, EvalEvalCondition.coeff a = g * G.coeff a := by
    intro a
    have h := congrArg (fun P => P.coeff a) hG
    simp only [coeff_map, coeff_C_mul, eq_intCast] at h
    have : (g : ℚ) ≠ 0 := by exact_mod_cast hg0
    have h2 : ((EvalEvalCondition.coeff a : ℤ) : ℚ) = (g * G.coeff a : ℤ) := by
      push_cast
      rw [h]
      field_simp
    exact_mod_cast h2
  set c : ℚ := (g : ℚ)⁻¹ * D with hc
  have hc0 : c ≠ 0 := mul_ne_zero (inv_ne_zero (by exact_mod_cast hg0)) hD0
  have errInProof_15 : map (Int.castRingHom ℚ) G = C c * F := by
    rw [hG, hG0Impl, ← mul_assoc, ← C_mul]
  have hCuImpl : IsUnit (C c : MvPolynomial (Fin 3) ℚ) := (isUnit_iff_ne_zero.mpr hc0).map C
  refine ⟨G, e, ?_, ?_, he1, mvPolynomialOptionEquivPolynomial, ?_, ?_, ?_⟩
  · rw [errInProof_15, irreducible_isUnit_mul hCuImpl]
    exact hFirrImpl
  · apply IsHomogeneous.of_map (RingHom.injective_int (Int.castRingHom ℚ))
    rw [errInProof_15]
    exact hSubIdentity_3.C_mul c
  · rw [← aevalIdentity_603, errInProof_15, map_mul, hVolumeIdentity, mul_zero]
  · intro p hp
    have hpg : p * g ∣ g := by
      rw [hgdef]
      refine Finset.dvd_gcd fun a _ => ?_
      rw [hCoeffMemSubring a, mul_comm p g]
      exact mul_dvd_mul_left g (hp a)
    have : p ∣ 1 := by
      rw [← mul_dvd_mul_iff_right hg0, one_mul]
      exact hpg
    exact isUnit_of_dvd_one this
  · rw [errInProof_15]
    exact hCuImpl.mul_left_dvd.mpr hPolynomialAeval_2

theorem coeffEqCastRingHom_2 (p : Polynomial ℤ) (i : ℕ) :
    ((p.coeff i).natAbs : ℝ) = ‖(p.map (Int.castRingHom ℂ)).coeff i‖ := by
  rw [Polynomial.coeff_map, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

theorem castRingHomLeSupport_3 (h : Polynomial ℤ) :
    (h.map (Int.castRingHom ℂ)).mahlerMeasure ≤ ∑ i ∈ h.support, ((h.coeff i).natAbs : ℝ) := by
  refine (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans_eq ?_
  rw [Polynomial.sum_def, Polynomial.support_map_of_injective _ (RingHom.injective_int _)]
  exact Finset.sum_congr rfl fun i _ => (coeffEqCastRingHom_2 h i).symm

theorem supportLeNatDegree (g h : Polynomial ℤ) (hg : g.IsPrimitive) (hh : h ≠ 0)
    (hd : g.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ)) :
    ∑ i ∈ g.support, (g.coeff i).natAbs ≤
      2 ^ h.natDegree * ∑ i ∈ h.support, (h.coeff i).natAbs := by
  have hd' : g.map (algebraMap ℤ ℚ) ∣ h.map (algebraMap ℤ ℚ) := by
    simpa [algebraMap_int_eq] using hd
  have hgh : g ∣ h := hg.dvd_of_fraction_map_dvd_fraction_map hd'
  have hdegImpl : g.natDegree ≤ h.natDegree := Polynomial.natDegree_le_of_dvd hgh hh
  obtain ⟨q, rfl⟩ := hgh
  have hq : q ≠ 0 := by rintro rfl; exact hh (by simp)
  set M := ((g * q).map (Int.castRingHom ℂ)).mahlerMeasure with hM
  have hM0Impl : 0 ≤ M := Polynomial.mahlerMeasure_nonneg _
  have hRenameIdentity : (g.map (Int.castRingHom ℂ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have hcoefImpl : ∀ i, ((g.coeff i).natAbs : ℝ) ≤ (g.natDegree.choose i : ℝ) * M := by
    intro i
    rw [coeffEqCastRingHom_2, ← hRenameIdentity, hM, Polynomial.map_mul]
    exact Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i _ _
      (Polynomial.one_le_mahlerMeasure_of_ne_zero hq)
  have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  have key : (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ)) ≤
      (2 : ℝ) ^ (g * q).natDegree * ∑ i ∈ (g * q).support, (((g * q).coeff i).natAbs : ℝ) := by
    calc (∑ i ∈ g.support, ((g.coeff i).natAbs : ℝ))
        ≤ ∑ i ∈ Finset.range (g.natDegree + 1), ((g.coeff i).natAbs : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ i ∈ Finset.range (g.natDegree + 1), (g.natDegree.choose i : ℝ) * M :=
          Finset.sum_le_sum fun i _ => hcoefImpl i
      _ = (2 : ℝ) ^ g.natDegree * M := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose g.natDegree
      _ ≤ (2 : ℝ) ^ (g * q).natDegree * M :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdegImpl) hM0Impl
      _ ≤ _ := mul_le_mul_of_nonneg_left (castRingHomLeSupport_3 _) (by positivity)
  exact_mod_cast key

theorem aevalEqSupport_19 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P =
      ∑ a ∈ P.support, Polynomial.monomial (a 1 + (m + 1) * a 2) (P.coeff a) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  change algebraMap ℤ (Polynomial ℤ) (P.coeff a) *
    (1 ^ a 0 * Polynomial.X ^ a 1 * (Polynomial.X ^ (m + 1)) ^ a 2) = _
  rw [one_pow, one_mul, ← pow_mul, pow_add, Polynomial.algebraMap_eq]

theorem addEqD_5 (P : MvPolynomial (Fin 3) ℤ) (d : ℕ) (hP : P.IsHomogeneous d)
    (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) : a 0 + a 1 + a 2 = d := by
  have h := hP (MvPolynomial.mem_support_iff.mp ha)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h

theorem aEqB_113 (m d : ℕ) (hdm : d ≤ m) (a b : Fin 3 →₀ ℕ) (ha : a 0 + a 1 + a 2 = d)
    (hb : b 0 + b 1 + b 2 = d) (h : a 1 + (m + 1) * a 2 = b 1 + (m + 1) * b 2) : a = b := by
  have h2 : a 2 = b 2 := by
    have h' := congrArg (· / (m + 1)) h
    rw [Nat.add_mul_div_left _ _ (Nat.succ_pos m), Nat.add_mul_div_left _ _ (Nat.succ_pos m),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at h'
    simpa using h'
  rw [h2] at h
  have h1 : a 1 = b 1 := Nat.add_right_cancel h
  ext i
  fin_cases i
  · show a 0 = b 0
    omega
  · exact h1
  · exact h2

theorem aevalEqCoeff_14 (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) (a : Fin 3 →₀ ℕ) (ha : a ∈ P.support) :
    (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff
      (a 1 + (m + 1) * a 2) = P.coeff a := by
  rw [aevalEqSupport_19, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    rw [if_neg]
    intro h
    exact hba (aEqB_113 m d hdm b a (addEqD_5 P d hP b hb)
      (addEqD_5 P d hP a ha) h)
  · intro h
    exact absurd ha h

theorem aevalIdentity_843 (m d : ℕ) (hdm : d ≤ m) (P : MvPolynomial (Fin 3) ℤ)
    (hP : P.IsHomogeneous d) :
    ∑ i ∈ (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support,
      ((aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).coeff i).natAbs =
      expLeY P := by
  set f : (Fin 3 →₀ ℕ) → ℕ := fun a => a 1 + (m + 1) * a 2 with hf
  have hsub : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).support ⊆
      P.support.image f := by
    intro i hi
    by_contra hni
    apply (Polynomial.mem_support_iff.mp hi)
    rw [aevalEqSupport_19, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Polynomial.coeff_monomial, if_neg]
    intro h
    exact hni (Finset.mem_image.mpr ⟨b, hb, h⟩)
  rw [Finset.sum_subset hsub fun i _ hi => by rw [Polynomial.notMem_support_iff.mp hi]; rfl]
  rw [Finset.sum_image fun a ha b hb h => aEqB_113 m d hdm a b (addEqD_5 P d hP a ha)
    (addEqD_5 P d hP b hb) h]
  unfold expLeY
  exact Finset.sum_congr rfl fun a ha => by rw [aevalEqCoeff_14 m d hdm P hP a ha]

theorem aevalIdentity_857 (m : ℕ) (P : MvPolynomial (Fin 3) ℤ) :
    aeval ![(1 : Polynomial ℚ), Polynomial.X, Polynomial.X ^ (m + 1)]
        (map (Int.castRingHom ℚ) P) =
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] P).map
        (Int.castRingHom ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, map_X, hp, Polynomial.map_mul]
    fin_cases i <;> simp


theorem powBoundInProof_1559 (m e k : ℕ) (G H : MvPolynomial (Fin 3) ℤ) (he : G.IsHomogeneous e)
    (hk : H.IsHomogeneous k) (injRingHom : k ≤ m) (hH : H ≠ 0)
    (hG : ∀ p : ℤ, (∀ a, p ∣ G.coeff a) → IsUnit p)
    (hd : map (Int.castRingHom ℚ) G ∣ map (Int.castRingHom ℚ) H) :
    expLeY G ≤ 2 ^ (m * (m + 1)) * expLeY H := by
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    have h2 := hG 2 (by simp)
    simp [Int.isUnit_iff] at h2
  have hinj : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial (Fin 3) ℤ → _) :=
    map_injective _ Int.cast_injective
  have realInProof_59 : map (Int.castRingHom ℚ) G ≠ 0 := fun h => hG0Impl (hinj (by rw [h, map_zero]))
  have hCastRingHomNeMapZero : map (Int.castRingHom ℚ) H ≠ 0 := fun h => hH (hinj (by rw [h, map_zero]))
  have mvPolynomialOptionEquivPolynomial : e ≤ k := by
    obtain ⟨Q, hQ⟩ := hd
    have hAevalGtElim : Q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hQ
      exact hCastRingHomNeMapZero hQ
    have h := congrArg totalDegree hQ
    rw [totalDegree_mul_of_isDomain realInProof_59 hAevalGtElim, (hk.map _).totalDegree hCastRingHomNeMapZero,
      (he.map _).totalDegree realInProof_59] at h
    omega
  have hem : e ≤ m := mvPolynomialOptionEquivPolynomial.trans injRingHom
  have hprim :
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    refine hG r fun a => ?_
    by_cases ha : a ∈ G.support
    · rw [← aevalEqCoeff_14 m e hem G he a ha]
      exact hr _
    · rw [MvPolynomial.mem_support_iff, not_not] at ha
      rw [ha]
      exact dvd_zero r
  have hH0 : aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H ≠ 0 := by
    obtain ⟨a, ha0⟩ := ne_zero_iff.mp hH
    have ha : a ∈ H.support := MvPolynomial.mem_support_iff.mpr ha0
    intro h0
    have h := aevalEqCoeff_14 m k injRingHom H hk a ha
    rw [h0, Polynomial.coeff_zero] at h
    exact ha0 h.symm
  have hdvd : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] G).map
      (Int.castRingHom ℚ) ∣
      (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).map
        (Int.castRingHom ℚ) := by
    rw [← aevalIdentity_857, ← aevalIdentity_857]
    exact map_dvd _ hd
  have hdegImpl : (aeval ![(1 : Polynomial ℤ), Polynomial.X, Polynomial.X ^ (m + 1)] H).natDegree ≤
      m * (m + 1) := by
    rw [aevalEqSupport_19]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have h := addEqD_5 H k hk a ha
    nlinarith
  have hB := supportLeNatDegree _ _ hprim hH0 hdvd
  rw [aevalIdentity_843 m e hem G he, aevalIdentity_843 m k injRingHom H hk] at hB
  exact hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hdegImpl))

theorem valuationEqAlgebraMap {K : Type} [Field K] [CharZero K] (m k : ℕ) (H : MvPolynomial (Fin 3) ℤ)
    (v : Fin 3 → K) (hH : H ≠ 0) (hk : H.IsHomogeneous k) (hb : Bounded m H)
    (hvImpl : aeval v H = 0) :
    ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ), Irreducible (map (Int.castRingHom ℚ) G) ∧
      G.IsHomogeneous e ∧ 1 ≤ e ∧ e ≤ m ∧ aeval v G = 0 ∧ expLeY G ≤ 2 ^ (m * (m + 3)) := by
  obtain ⟨G, e, hirr, he, he1, mvPolynomialOptionEquivPolynomial, hFInProof_4, hprim, hdvd⟩ := isUnitDvdCastRingHom k H v hH hk hvImpl
  have injRingHom : k ≤ m := by
    have h := hb.1
    rwa [hk.totalDegree hH] at h
  refine ⟨G, e, hirr, he, he1, mvPolynomialOptionEquivPolynomial.trans injRingHom, hFInProof_4, ?_⟩
  have h1 := powBoundInProof_1559 m e k G H he hk injRingHom hH hprim hdvd
  have h2 : expLeY H ≤ 2 ^ m := hb.2
  calc expLeY G ≤ 2 ^ (m * (m + 1)) * expLeY H := h1
    _ ≤ 2 ^ (m * (m + 1)) * 2 ^ m := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (m * (m + 1) + m) := by rw [pow_add]
    _ ≤ 2 ^ (m * (m + 3)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

def finsuppEquivFunOnFinite_25 (d : ℕ) (a : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![d - (a 0 + a 1), a 0, a 1]

theorem degreeEqD_4 (d : ℕ) (a : Fin 2 →₀ ℕ) (h : a 0 + a 1 ≤ d) :
    (finsuppEquivFunOnFinite_25 d a).degree = d := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  simp only [finsuppEquivFunOnFinite_25, Finsupp.coe_equivFunOnFinite_symm]
  simp
  omega

theorem aevalEqMonomial_7 (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℚ) :
    (aeval ![1, X 0, X 1] (monomial (finsuppEquivFunOnFinite_25 d a) c) : MvPolynomial (Fin 2) ℚ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [finsuppEquivFunOnFinite_25, algebraMap_eq]

theorem isHomogeneousEqP (P : MvPolynomial (Fin 2) ℚ) :
    ∃ Q : MvPolynomial (Fin 3) ℚ, Q.IsHomogeneous P.totalDegree ∧
      (aeval ![1, X 0, X 1] Q : MvPolynomial (Fin 2) ℚ) = P := by
  refine ⟨∑ a ∈ P.support, monomial (finsuppEquivFunOnFinite_25 P.totalDegree a) (P.coeff a), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
    refine degreeEqD_4 _ _ ?_
    have h := le_totalDegree ha
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  · rw [map_sum]
    simp_rw [aevalEqMonomial_7]
    exact (as_sum P).symm

theorem aevalEqPolynomial_15 (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      Polynomial.eval 1 (finSuccEquiv ℚ 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, hp, aeval_X]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero]
    · rw [finSuccEquiv_X_succ]
      simp only [Polynomial.eval_C, Matrix.cons_val_succ]
      congr 1
      fin_cases j <;> rfl

theorem finSuccEquivLeE (P : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e) :
    (finSuccEquiv ℚ 2 P).natDegree ≤ e := by
  rw [natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree P 0).trans hP.totalDegree_le

theorem aevalEqRange_11 (P : MvPolynomial (Fin 3) ℚ) :
    (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      ∑ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
        (finSuccEquiv ℚ 2 P).coeff i := by
  rw [aevalEqPolynomial_15, Polynomial.eval_eq_sum_range]
  simp

theorem homogeneousComponentEqFinSuccEquiv (P : MvPolynomial (Fin 3) ℚ) (e k : ℕ) (hP : P.IsHomogeneous e)
    (hk : k ≤ e) :
    homogeneousComponent (e - k) (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) =
      (finSuccEquiv ℚ 2 P).coeff k := by
  have hn := finSuccEquivLeE P e hP
  rw [aevalEqRange_11, map_sum]
  have h : ∀ i ∈ Finset.range ((finSuccEquiv ℚ 2 P).natDegree + 1),
      homogeneousComponent (e - k) ((finSuccEquiv ℚ 2 P).coeff i) =
        if k = i then (finSuccEquiv ℚ 2 P).coeff i else 0 := by
    intro i hi
    have hi' : i ≤ e := by rw [Finset.mem_range] at hi; omega
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (hP.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)))]
    by_cases hki : k = i
    · subst hki
      simp
    · simp [hki, show e - k ≠ e - i by omega]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  split_ifs with hk'
  · rfl
  · rw [Finset.mem_range, not_lt] at hk'
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem pEqQ_31 (P Q : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hP : P.IsHomogeneous e)
    (hQ : Q.IsHomogeneous e)
    (h : (aeval ![1, X 0, X 1] P : MvPolynomial (Fin 2) ℚ) = aeval ![1, X 0, X 1] Q) :
    P = Q := by
  apply (finSuccEquiv ℚ 2).injective
  ext1 k
  by_cases hk : k ≤ e
  · rw [← homogeneousComponentEqFinSuccEquiv P e k hP hk, ← homogeneousComponentEqFinSuccEquiv Q e k hQ hk, h]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((finSuccEquivLeE P e hP).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((finSuccEquivLeE Q e hQ).trans_lt (by omega))]

theorem aevalEqE (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (he : G.IsHomogeneous e)
    (hX : ¬ X 0 ∣ G) :
    (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ).totalDegree = e := by
  apply le_antisymm
  · rw [aevalEqRange_11]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    have hi' : i ≤ e := by
      have := finSuccEquivLeE G e he
      rw [Finset.mem_range] at hi
      omega
    exact ((he.finSuccEquiv_coeff_isHomogeneous i (e - i) (by omega)).totalDegree_le).trans
      (Nat.sub_le e i)
  · by_contra hlt
    rw [not_le] at hlt
    have h0 := homogeneousComponentEqFinSuccEquiv G e 0 he (Nat.zero_le e)
    rw [Nat.sub_zero, homogeneousComponent_eq_zero _ _ hlt] at h0
    apply hX
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0.symm
    refine ⟨(finSuccEquiv ℚ 2).symm q, ?_⟩
    apply (finSuccEquiv ℚ 2).injective
    rw [map_mul, AlgEquiv.apply_symm_apply, finSuccEquiv_X_zero, hq]

theorem irreducibleAeval_5 (G : MvPolynomial (Fin 3) ℚ) (e : ℕ) (hirr : Irreducible G)
    (he : G.IsHomogeneous e) (hX : ¬ X 0 ∣ G) :
    Irreducible (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) := by
  have hD := aevalEqE G e he hX
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    exact hX (dvd_zero _)
  have hD0 : (aeval ![1, X 0, X 1] G : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h =>
    hG0Impl (pEqQ_31 G 0 e he (isHomogeneous_zero _ _ _) (by rw [h, map_zero]))
  refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
  · obtain ⟨r, hr, hDr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have he0 : e = 0 := by rw [← hD, hDr, totalDegree_C]
    subst he0
    have conjInProof : G = C r :=
      pEqQ_31 G (C r) 0 he (isHomogeneous_C (σ := Fin 3) r) (by rw [hDr]; simp)
    rw [conjInProof] at hirr
    exact hirr.not_isUnit (hr.map C)
  · have hA0Impl : A ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, zero_mul])
    have hB0 : B ≠ 0 := by
      rintro rfl
      exact hD0 (by rw [hAB, mul_zero])
    obtain ⟨A', hA', hAevalIdentityTotalDegree⟩ := isHomogeneousEqP A
    obtain ⟨B', hB', hMvPolynomialIdentity_70⟩ := isHomogeneousEqP B
    have hprodImpl : (A' * B').IsHomogeneous e := by
      rw [← hD, hAB, totalDegree_mul_of_isDomain hA0Impl hB0]
      exact hA'.mul hB'
    have hG' : G = A' * B' := pEqQ_31 G (A' * B') e he hprodImpl (by
      rw [map_mul, hAevalIdentityTotalDegree, hMvPolynomialIdentity_70]
      exact hAB)
    rcases hirr.isUnit_or_isUnit hG' with h | h
    · left
      rw [← hAevalIdentityTotalDegree]
      exact h.map _
    · right
      rw [← hMvPolynomialIdentity_70]
      exact h.map _

theorem castRingHomMvPolynomial_3 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    map (Int.castRingHom ℚ) (mvPolynomialInProof_810 G al x0 x1) =
      aeval ![(1 : MvPolynomial (Fin 2) ℚ), X 0, X 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) := by
  unfold mvPolynomialInProof_810
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X]
    congr 1
    fin_cases i <;> (simp [natDegreeNeEval, initInProof]; try ring)

theorem mvPolynomialEqAlgHom (al x0 x1 : ℤ) :
    (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem mvPolynomialEqAlgHom_2 (al x0 x1 : ℤ) :
    (aeval (![X 0 + C (al : ℚ) * X 1 - C ((x0 : ℚ) + al * x1) * X 2, X 1 - C (x1 : ℚ) * X 2,
          X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ)).comp
      (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ)) = AlgHom.id ℚ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> (simp; try ring)

theorem mvPolynomialIsHomogeneous_66 (al x0 x1 : ℤ) (i : Fin 3) :
    ((![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) i).IsHomogeneous 1 := by
  fin_cases i
  · exact ((isHomogeneous_X ℚ 0).sub (isHomogeneous_C_mul_X _ 1)).add (isHomogeneous_C_mul_X _ 2)
  · exact (isHomogeneous_X ℚ 1).add (isHomogeneous_C_mul_X _ 2)
  · exact isHomogeneous_X ℚ 2

theorem mvPolynomialEqEval_28 (G : MvPolynomial (Fin 3) ℤ) (al x0 x1 : ℤ) :
    eval ![(0 : ℚ), 0, 1]
        (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2, X 1 + C (x1 : ℚ) * X 2, X 2] :
          Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
      ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; push_cast; ring
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X, map_X, eval_X]
    push_cast
    congr 1
    fin_cases i <;> simp

theorem irreducibleCastRingHom (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (al x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (map (Int.castRingHom ℚ) (mvPolynomialInProof_810 G al x0 x1)) := by
  let E := AlgEquiv.ofAlgHom _ _ (mvPolynomialEqAlgHom al x0 x1) (mvPolynomialEqAlgHom_2 al x0 x1)
  have hF : Irreducible (E (map (Int.castRingHom ℚ) G)) := (MulEquiv.irreducible_iff E).mpr hirr
  have hSubIdentity_3 := (he.map (Int.castRingHom ℚ)).aeval _ (mvPolynomialIsHomogeneous_66 al x0 x1)
  rw [one_mul] at hSubIdentity_3
  rw [castRingHomMvPolynomial_3]
  refine irreducibleAeval_5 _ e hF hSubIdentity_3 ?_
  rintro ⟨Q, hQ⟩
  have h0 := congrArg (eval ![(0 : ℚ), 0, 1]) hQ
  change eval ![(0 : ℚ), 0, 1] (aeval (![X 0 - C (al : ℚ) * X 1 + C (x0 : ℚ) * X 2,
    X 1 + C (x1 : ℚ) * X 2, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (map (Int.castRingHom ℚ) G)) =
    eval ![(0 : ℚ), 0, 1] (X 0 * Q) at h0
  rw [mvPolynomialEqEval_28, map_mul, eval_X] at h0
  simp at h0
  exact hc h0

theorem degreeLtAdd_4 {σ : Type} (Q R : MvPolynomial σ ℤ) (n m : ℕ)
    (hQ : ∀ d ∈ Q.support, d.degree < n) (hR : R.totalDegree ≤ m) :
    ∀ d ∈ (Q * R).support, d.degree < n + m := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul Q R hd)
  have hb' : b.degree ≤ m := le_trans (le_of_eq rfl) ((le_totalDegree hb).trans hR)
  rw [map_add]
  exact Nat.add_lt_add_of_lt_of_le (hQ a ha) hb'

theorem degreeLtN_5 {σ : Type} (P Q : MvPolynomial σ ℤ) (n : ℕ)
    (hP : ∀ d ∈ P.support, d.degree < n) (hQ : ∀ d ∈ Q.support, d.degree < n) :
    ∀ d ∈ (P + Q).support, d.degree < n := by
  classical
  intro d hd
  rcases Finset.mem_union.mp (support_add hd) with h | h
  exacts [hP d h, hQ d h]

theorem supportLtN {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (n : ℕ)
    (hf : ∀ i ∈ s, ∀ d ∈ (f i).support, d.degree < n) :
    ∀ d ∈ (∑ i ∈ s, f i).support, d.degree < n := by
  classical
  intro d hd
  obtain ⟨i, hi, hd'⟩ := Finset.mem_biUnion.mp (support_sum hd)
  exact hf i hi d hd'

theorem supportLtSum {σ ι : Type} (s : Finset ι) (a b : ι → MvPolynomial σ ℤ)
    (k : ι → ℕ) (hab : ∀ i ∈ s, ∀ d ∈ (a i - b i).support, d.degree < k i)
    (ha : ∀ i ∈ s, (a i).totalDegree ≤ k i) (hb : ∀ i ∈ s, (b i).totalDegree ≤ k i) :
    ∀ d ∈ (∏ i ∈ s, a i - ∏ i ∈ s, b i).support, d.degree < ∑ i ∈ s, k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hs := Finset.mem_insert_self i s
    have hsub : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have e1 : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i - b i) * ∏ j ∈ s, a j + (∏ j ∈ s, a j - ∏ j ∈ s, b j) * b i := by ring
    rw [e1]
    refine degreeLtN_5 _ _ _ (degreeLtAdd_4 _ _ _ _ (hab i hs) ?_) ?_
    · exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j hj => ha j (hsub j hj))
    · rw [add_comm]
      exact degreeLtAdd_4 _ _ _ _ (ih (fun j hj => hab j (hsub j hj))
        (fun j hj => ha j (hsub j hj)) (fun j hj => hb j (hsub j hj))) (hb i hs)

theorem degreeLtN_4 {σ : Type} (a b : MvPolynomial σ ℤ) (n : ℕ)
    (hab : ∀ d ∈ (a - b).support, d.degree < 1) (ha : a.totalDegree ≤ 1)
    (hb : b.totalDegree ≤ 1) : ∀ d ∈ (a ^ n - b ^ n).support, d.degree < n := by
  have h := supportLtSum (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => 1)
    (fun _ _ => hab) (fun _ _ => ha) (fun _ _ => hb)
  simpa using h

theorem degreeLtE_6 {σ τ : Type} (G : MvPolynomial σ ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (a b : σ → MvPolynomial τ ℤ)
    (hab : ∀ i, ∀ d ∈ (a i - b i).support, d.degree < 1)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ i, (b i).totalDegree ≤ 1) :
    ∀ d ∈ (aeval a G - aeval b G).support, d.degree < e := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine supportLtN _ _ _ fun c hc => ?_
  rw [← mul_sub, mul_comm]
  have hce : c.degree = e := (he.degree_eq_sum_deg_support hc).symm
  have hpowImpl : ∀ (p : MvPolynomial τ ℤ) (n : ℕ), p.totalDegree ≤ 1 → (p ^ n).totalDegree ≤ n :=
    fun p n hp => (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left n hp)
  have h := degreeLtAdd_4 _ (algebraMap ℤ (MvPolynomial τ ℤ) (G.coeff c)) _ 0
    (supportLtSum c.support (fun i => a i ^ c i) (fun i => b i ^ c i) (fun i => c i)
      (fun i _ => degreeLtN_4 _ _ _ (hab i) (ha i) (hb i))
      (fun i _ => hpowImpl _ _ (ha i)) (fun i _ => hpowImpl _ _ (hb i)))
    (by rw [algebraMap_eq, totalDegree_C])
  rw [add_zero, ← Finsupp.degree_apply, hce] at h
  exact h

theorem mvPolynomialIsHomogeneous_44 (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    (natDegreeNeEval c 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i).IsHomogeneous 1 := by
  unfold natDegreeNeEval
  rw [mul_zero, zero_add, ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 1),
    ← eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) (c i 2)]
  exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

theorem degreeLtOne (c : Fin 4 → Fin 3 → ℤ) (i : Fin 4) :
    ∀ d ∈ (natDegreeNeEval c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i -
      natDegreeNeEval c 0 (X 0) (X 1) i).support, d.degree < 1 := by
  have h : natDegreeNeEval c 1 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) i - natDegreeNeEval c 0 (X 0) (X 1) i =
      C (c i 0) := by
    unfold natDegreeNeEval
    rw [eq_intCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ)]
    ring
  rw [h]
  intro d hd
  rw [MvPolynomial.mem_support_iff, coeff_C] at hd
  split_ifs at hd with h0
  · subst h0; simp
  · exact absurd rfl hd

theorem aevalIdentity_688 {σ τ S : Type} [CommSemiring S] [Algebra ℤ S] (f : τ → S)
    (g : σ → MvPolynomial τ ℤ) (φ : MvPolynomial σ ℤ) :
    aeval f (aeval g φ) = aeval (fun i => aeval f (g i)) φ := by
  rw [aeval_eq_bind₁ g, aeval_bind₁]

theorem dEqFinsupp_3 (e : ℕ) (d : Fin 2 →₀ ℕ) (hd : d.degree = e)
    (h : d 0 = 0 ∨ d 1 = e) : d = Finsupp.single 1 e := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
  ext i
  fin_cases i <;> simp <;> omega

theorem aevalEqEval_37 (L : MvPolynomial (Fin 2) ℤ) (e : ℕ) (hL : L.IsHomogeneous e) :
    (aeval ![1, Polynomial.X] L : Polynomial ℚ).natDegree ≤ e ∧
      (aeval ![1, Polynomial.X] L : Polynomial ℚ).coeff e = ((eval ![0, 1] L : ℤ) : ℚ) := by
  classical
  have hsum : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      ∑ d ∈ L.support, Polynomial.C ((L.coeff d : ℤ) : ℚ) * Polynomial.X ^ d 1 := by
    rw [aeval_def, eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two]
  have hdegImpl : ∀ d ∈ L.support, d.degree = e := fun d hd =>
    (hL.degree_eq_sum_deg_support hd).symm
  have logHeightLeFinrank : eval ![0, 1] L = L.coeff (Finsupp.single 1 e) := by
    rw [eval_eq']
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp [Fin.prod_univ_two]
    · intro b hb hNeInProof
      have h0 : b 0 ≠ 0 := fun h0 => hNeInProof (dEqFinsupp_3 e b (hdegImpl b hb) (Or.inl h0))
      simp [Fin.prod_univ_two, zero_pow h0]
    · intro hn
      rw [notMem_support_iff.mp hn, zero_mul]
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finsupp.le_degree 1 d
    rwa [hdegImpl d hd] at this
  · rw [hsum, Polynomial.finsetSum_coeff, logHeightLeFinrank]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (Finsupp.single 1 e)]
    · simp
    · intro b hb hNeInProof
      split_ifs with h
      · exact absurd (dEqFinsupp_3 e b (hdegImpl b hb) (Or.inr h.symm)) hNeInProof
      · rfl
    · intro hn
      simp [notMem_support_iff.mp hn]


theorem mvPolynomialEqTop_5 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e) (al x0 x1 : ℤ)
    (hc : eval ![x0, x1, 1] G ≠ 0) :
    (mvPolynomialInProof_810 G al x0 x1).totalDegree = e ∧
      top (mvPolynomialInProof_810 G al x0 x1) = aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G ∧
      (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ).natDegree =
        e := by
  have hG0Impl : G ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨L, hLdef⟩ : ∃ L, L = aeval (fun j : Fin 3 =>
      natDegreeNeEval (initInProof al x0 x1) 0 (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) j.castSucc) G := ⟨_, rfl⟩
  have hunitInProof_8 : L.IsHomogeneous e := by
    rw [hLdef]
    simpa using he.aeval _ (fun j => mvPolynomialIsHomogeneous_44 (initInProof al x0 x1) j.castSucc)
  have hlowImpl : ∀ d ∈ (mvPolynomialInProof_810 G al x0 x1 - L).support, d.degree < e := by
    rw [hLdef]
    exact degreeLtE_6 G e he _ _ (fun i => degreeLtOne _ _)
      (fun i => mvPolynomialLeOne_37 _ _) (fun i => (mvPolynomialIsHomogeneous_44 _ _).totalDegree_le)
  have hcomp : homogeneousComponent e (mvPolynomialInProof_810 G al x0 x1) = L := by
    have h : mvPolynomialInProof_810 G al x0 x1 = L + (mvPolynomialInProof_810 G al x0 x1 - L) := by ring
    rw [h, map_add, homogeneousComponent_eq_self hunitInProof_8,
      homogeneousComponent_eq_zero' e _ fun d hd => (hlowImpl d hd).ne, add_zero]
  have hvalImpl : eval ![0, 1] L = eval ![x0, x1, 1] G := by
    have hk : ∀ {σ : Type} (f : σ → ℤ) (p : MvPolynomial σ ℤ), eval f p = aeval f p :=
      fun f p => by rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]; rfl
    rw [hk, hk, hLdef, aevalIdentity_688]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [natDegreeNeEval, initInProof]
  have hL0Impl : L ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvalImpl
    exact hc hvalImpl.symm
  have coeffInProof_52 : (mvPolynomialInProof_810 G al x0 x1).totalDegree = e := by
    refine le_antisymm ?_ ?_
    · exact (polynomialLeNatDegree G _ fun i => mvPolynomialLeOne_37 _ _).trans
        (he.totalDegree hG0Impl).le
    · by_contra h
      have h0 := homogeneousComponent_eq_zero e _ (not_le.mp h)
      rw [hcomp] at h0
      exact hL0Impl h0
  have hT : (aeval ![1, Polynomial.X] L : Polynomial ℚ) =
      aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
    rw [hLdef, aevalIdentity_688]
    refine congrArg (fun f => aeval f G) (funext fun j => ?_)
    fin_cases j <;> simp [natDegreeNeEval, initInProof] <;> ring
  refine ⟨coeffInProof_52, ?_, ?_⟩
  · unfold top
    rw [coeffInProof_52, hcomp, hT]
  · rw [← hT]
    have h := aevalEqEval_37 L e hunitInProof_8
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h.1 ?_
    rw [h.2, hvalImpl]
    exact_mod_cast hc

theorem polynomialEqD_2 {R : Type} [CommRing R] (c d : R) :
    (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).natDegree ≤ 1 ∧
      (Polynomial.C c + Polynomial.C d * Polynomial.X : Polynomial R).coeff 1 = d := by
  constructor
  · rw [add_comm]; exact Polynomial.natDegree_linear_le
  · simp [Polynomial.coeff_C]

theorem polynomialEqProd_3 {R : Type} [CommRing R] (c d : Fin 3 → R) (m : Fin 3 →₀ ℕ) :
    (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree ≤
        m 0 + m 1 + m 2 ∧
      (∏ i, (Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff
        (m 0 + m 1 + m 2) = ∏ i, d i ^ m i := by
  have hd : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).natDegree
      ≤ m i := fun i =>
    (Polynomial.natDegree_pow_le_of_le (m i) (polynomialEqD_2 (c i) (d i)).1).trans (by simp)
  have hc : ∀ i, ((Polynomial.C (c i) + Polynomial.C (d i) * Polynomial.X) ^ m i).coeff (m i)
      = d i ^ m i := fun i => by
    have h := Polynomial.coeff_pow_of_natDegree_le (m := m i) (polynomialEqD_2 (c i) (d i)).1
    rwa [mul_one, (polynomialEqD_2 (c i) (d i)).2] at h
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have h01Impl := Polynomial.natDegree_mul_le.trans (add_le_add (hd 0) (hd 1))
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add h01Impl (hd 2)), ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h01Impl (hd 2),
    Polynomial.coeff_mul_add_eq_of_natDegree_le (hd 0) (hd 1), hc, hc, hc]

theorem coeffLeAdd_10 (p q : Polynomial (Polynomial ℚ)) (n k : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) (hq : ∀ i, (q.coeff i).natDegree ≤ k) :
    ∀ i, ((p * q).coeff i).natDegree ≤ n + k := by
  intro i
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ =>
    Polynomial.natDegree_mul_le.trans (add_le_add (hp _) (hq _))

theorem coeffLeMul_13 (p : Polynomial (Polynomial ℚ)) (n : ℕ)
    (hp : ∀ i, (p.coeff i).natDegree ≤ n) : ∀ k i, ((p ^ k).coeff i).natDegree ≤ k * n := by
  intro k
  induction k with
  | zero =>
    intro i
    rw [pow_zero, zero_mul, Nat.le_zero, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    intro i
    rw [pow_succ]
    exact (coeffLeAdd_10 _ _ _ _ ih hp i).trans (Nat.succ_mul k n).ge

theorem polynomialLeOne_12 (c d : Polynomial ℚ) (hc : c.natDegree ≤ 1) (hd : d.natDegree ≤ 1) :
    ∀ i, ((Polynomial.C c + Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
  intro i
  have h1 : ((Polynomial.C c).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C]; split_ifs <;> simp [hc]
  have h2 : ((Polynomial.C d * Polynomial.X).coeff i).natDegree ≤ 1 := by
    rw [Polynomial.coeff_C_mul_X]; split_ifs <;> simp [hd]
  rw [Polynomial.coeff_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

theorem polynomialLeAdd_2 (c d : Fin 3 → Polynomial ℚ) (hc : ∀ j, (c j).natDegree ≤ 1)
    (hd : ∀ j, (d j).natDegree ≤ 1) (m : Fin 3 →₀ ℕ) (i : ℕ) :
    ((∏ j, (Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) ^ m j).coeff i).natDegree
      ≤ m 0 + m 1 + m 2 := by
  have h := fun j => coeffLeMul_13 _ 1 (polynomialLeOne_12 (c j) (d j) (hc j) (hd j)) (m j)
  rw [Fin.prod_univ_three]
  simpa using coeffLeAdd_10 _ _ _ _ (coeffLeAdd_10 _ _ _ _ (h 0) (h 1)) (h 2) i

theorem natDegreeBound_42 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (c d : Fin 3 → Polynomial ℚ) :
    (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).natDegree ≤ e ∧
      (aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
        Polynomial (Polynomial ℚ)).coeff e = aeval d G ∧
      ((∀ j, (c j).natDegree ≤ 1) → (∀ j, (d j).natDegree ≤ 1) →
        ∀ i, ((aeval (fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X) G :
          Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) := by
  have hsum : ∀ m ∈ G.support, m 0 + m 1 + m 2 = e := fun m hm => by
    have h := he (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using h
  have hz : ∀ z : ℤ, algebraMap ℤ (Polynomial (Polynomial ℚ)) z =
      Polynomial.C (algebraMap ℤ (Polynomial ℚ) z) := fun z => by simp
  have hz0Impl : ∀ z : ℤ, (algebraMap ℤ (Polynomial ℚ) z).natDegree = 0 := fun z => by simp
  rw [aeval_def, eval₂_eq', aeval_def, eval₂_eq']
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_, fun hc hd i => ?_⟩
  · rw [hz]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (((polynomialEqProd_3 c d m).1).trans (hsum m hm).le)
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul, ← hsum m hm, (polynomialEqProd_3 c d m).2]
  · rw [Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [hz, Polynomial.coeff_C_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [hz0Impl, zero_add, ← hsum m hm]
    exact polynomialLeAdd_2 c d hc hd m i

theorem irreducibleAeval_3 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) := by
  set SubringAlgebraMapCondition := map (Int.castRingHom ℚ) G with hGLeMul_2
  set w : Fin 3 → MvPolynomial (Fin 3) ℚ :=
    ![C (x0 : ℚ) * X 2 - X 1, X 0 + C (x1 : ℚ) * X 2, X 2] with hw
  let φ : MvPolynomial (Fin 3) ℚ ≃ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
    AlgEquiv.ofAlgHom (aeval w) (aeval ![X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2 - X 0, X 2])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
      (algHom_ext fun i => by fin_cases i <;> simp [hw])
  have hF : Irreducible (aeval w SubringAlgebraMapCondition) := (MulEquiv.irreducible_iff φ).mpr hirr
  have hw1 : ∀ i, (w i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_X _ _)
    · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X _ _
  have isHomogeneousInProof_97 : (aeval w SubringAlgebraMapCondition).IsHomogeneous e := by
    simpa using (he.map (Int.castRingHom ℚ)).aeval w hw1
  have logHeightLeFinrank : (eval ![(0 : ℚ), 0, 1]).comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ))) = (Int.castRingHom ℚ).comp (eval ![x0, x1, 1]) :=
    ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [hw])
  have hX : ¬ X 0 ∣ aeval w SubringAlgebraMapCondition := by
    rintro ⟨q, hq⟩
    have h := RingHom.congr_fun logHeightLeFinrank G
    change (eval ![(0 : ℚ), 0, 1]) (aeval w SubringAlgebraMapCondition) =
      (Int.castRingHom ℚ) (eval ![x0, x1, 1] G) at h
    rw [hq, eval_mul, eval_X] at h
    simp at h
    exact hc (by exact_mod_cast h.symm)
  have hQ := irreducibleAeval_5 (aeval w SubringAlgebraMapCondition) e hF isHomogeneousInProof_97 hX
  let f : MvPolynomial (Fin 2) ℚ →+* Polynomial (Polynomial ℚ) :=
    (aeval (R := ℚ) (![Polynomial.C Polynomial.X, Polynomial.X] :
      Fin 2 → Polynomial (Polynomial ℚ))).toRingHom
  let g : Polynomial (Polynomial ℚ) →+* MvPolynomial (Fin 2) ℚ :=
    Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom (C : ℚ →+* MvPolynomial (Fin 2) ℚ) (X 0)) (X 1)
  let ψ : MvPolynomial (Fin 2) ℚ ≃+* Polynomial (Polynomial ℚ) :=
    RingEquiv.ofRingHom f g
      (Polynomial.ringHom_ext' (Polynomial.ringHom_ext (fun q => by simp [f, g]) (by simp [f, g]))
        (by simp [f, g]))
      (ringHom_ext (fun r => by simp [f, g]) (fun i => by fin_cases i <;> simp [f, g]))
  have key : f.comp ((aeval ![1, X 0, X 1]).toRingHom.comp ((aeval w).toRingHom.comp
      (map (Int.castRingHom ℚ)))) = (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
        Polynomial.X - Polynomial.C Polynomial.X,
        1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X]).toRingHom :=
    ringHom_ext (fun r => by simp [f]) (fun i => by fin_cases i <;> simp [f, hw])
  have h := (MulEquiv.irreducible_iff ψ).mpr hQ
  have h2 : ψ (aeval ![1, X 0, X 1] (aeval w SubringAlgebraMapCondition)) = aeval ![Polynomial.C (Polynomial.C
      (x0 : ℚ)) * Polynomial.X - Polynomial.C Polynomial.X,
      1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] G :=
    RingHom.congr_fun key G
  rwa [h2] at h

theorem irreducibleEqAeval (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) :
    Irreducible (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)) ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).natDegree = e ∧
      (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).leadingCoeff =
        Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) ∧
      (∀ i, ((aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).coeff i).natDegree ≤ e) ∧
      ∀ al : ℤ, (aeval ![Polynomial.C (Polynomial.C (x0 : ℚ)) * Polynomial.X -
        Polynomial.C Polynomial.X, 1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X,
        Polynomial.X] G : Polynomial (Polynomial ℚ)).map (Polynomial.evalRingHom (al : ℚ)) =
        aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
          1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G := by
  have hIrreducibleAevalIdentity := irreducibleAeval_3 G e hirr he x0 x1 hc
  set v : Fin 3 → Polynomial (Polynomial ℚ) := ![Polynomial.C (Polynomial.C (x0 : ℚ)) *
    Polynomial.X - Polynomial.C Polynomial.X,
    1 + Polynomial.C (Polynomial.C (x1 : ℚ)) * Polynomial.X, Polynomial.X] with hvdef
  set c : Fin 3 → Polynomial ℚ := ![-Polynomial.X, 1, 0] with hCEqAdd
  set d : Fin 3 → Polynomial ℚ := ![Polynomial.C (x0 : ℚ), Polynomial.C (x1 : ℚ), 1]
    with vecMulVecInProof_2
  have hvImpl : v = fun j => Polynomial.C (c j) + Polynomial.C (d j) * Polynomial.X := by
    funext j
    fin_cases j <;> simp [hvdef, hCEqAdd, vecMulVecInProof_2] <;> ring
  have hDLeCard : aeval d G = Polynomial.C ((eval ![x0, x1, 1] G : ℤ) : ℚ) := by
    have key : (aeval d).toRingHom = (Polynomial.C : ℚ →+* Polynomial ℚ).comp
        ((Int.castRingHom ℚ).comp (eval ![x0, x1, 1])) :=
      ringHom_ext (fun r => by simp) (fun i => by fin_cases i <;> simp [vecMulVecInProof_2])
    exact RingHom.congr_fun key G
  obtain ⟨h1, h2, h3⟩ := natDegreeBound_42 G e he c d
  rw [← hvImpl] at h1 h2 h3
  have hNeInProof : (aeval v G).coeff e ≠ 0 := by
    rw [h2, hDLeCard, Ne, Polynomial.C_eq_zero]
    exact_mod_cast hc
  have hdegImpl : (aeval v G).natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 hNeInProof
  refine ⟨hIrreducibleAevalIdentity, hdegImpl, ?_, h3 (fun j => by fin_cases j <;> simp [hCEqAdd])
    (fun j => by fin_cases j <;> simp [vecMulVecInProof_2]), fun al => ?_⟩
  · rw [Polynomial.leadingCoeff, hdegImpl, h2, hDLeCard]
  · have key : (Polynomial.mapRingHom (Polynomial.evalRingHom (al : ℚ))).comp
        (aeval v).toRingHom = (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X -
          Polynomial.C (al : ℚ), 1 + Polynomial.C (x1 : ℚ) * Polynomial.X,
          Polynomial.X]).toRingHom :=
      ringHom_ext (R := ℤ) (fun r => by simp) (fun i => by fin_cases i <;> simp [hvdef])
    exact RingHom.congr_fun key G

theorem detLeMul_3 {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (d : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ n * d := by
  rw [Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = n * d := by simp

theorem separableIffPolynomial {K : Type} [Field K] [CharZero K] (f : Polynomial K) (e : ℕ)
    (he : 1 ≤ e) (hf : f.natDegree = e) :
    f.Separable ↔ Polynomial.resultant f (Polynomial.derivative f) e (e - 1) ≠ 0 := by
  have h1 : (Polynomial.derivative f).natDegree = e - 1 := by
    rw [Polynomial.natDegree_derivative, hf]
  have key : Polynomial.resultant f (Polynomial.derivative f) e (e - 1) =
      Polynomial.resultant f (Polynomial.derivative f) := by
    rw [h1, hf]
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  rw [key, Ne, Polynomial.resultant_eq_zero_iff, Polynomial.separable_def]
  constructor
  · rintro hs ⟨_, hn⟩
    exact hn hs
  · intro h
    by_contra hn
    exact h ⟨Or.inl rEqZero, hn⟩

theorem cardLePolynomial_3 (P : Polynomial (Polynomial ℚ)) (e : ℕ) (c : ℚ) (hc : c ≠ 0)
    (hirr : Irreducible P) (hdegImpl : P.natDegree = e) (he : 1 ≤ e)
    (hlc : P.leadingCoeff = Polynomial.C c) (hcoImpl : ∀ i, (P.coeff i).natDegree ≤ e) :
    ∃ B : Finset ℚ, B.card ≤ 2 * e ^ 2 ∧
      ∀ a ∉ B, (P.map (Polynomial.evalRingHom a)).Separable := by
  classical
  set R := Polynomial.resultant P (Polynomial.derivative P) e (e - 1) with hR
  have hprim : P.IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have h := hr P.natDegree
    rw [Polynomial.coeff_natDegree, hlc] at h
    exact isUnit_of_dvd_unit h (Polynomial.isUnit_C.mpr hc.isUnit)
  have hIrreducibleIdentity_2 : Irreducible (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial ℚ)) hprim).mp hirr
  have hinj : Function.Injective (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))) :=
    IsFractionRing.injective _ _
  have hAlgebraMapIdentity_33 : (P.map (algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)))).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective hinj, hdegImpl]
  have hRK : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) R ≠ 0 := by
    rw [hR, ← Polynomial.resultant_map_map, ← Polynomial.derivative_map]
    exact (separableIffPolynomial _ e he hAlgebraMapIdentity_33).mp hIrreducibleIdentity_2.separable
  have hR0Impl : R ≠ 0 := fun h => hRK (by rw [h, map_zero])
  have hNormLeX : ∀ i j, ((Polynomial.sylvester P (Polynomial.derivative P) e (e - 1)) i j).natDegree
      ≤ e := by
    intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · rw [Polynomial.coeff_derivative]
        refine Polynomial.natDegree_mul_le.trans ?_
        have h2 : ((↑(↑i - ↑j₁ : ℕ) : Polynomial ℚ) + 1).natDegree = 0 := by
          rw [← Nat.cast_succ, Polynomial.natDegree_natCast]
        rw [h2, add_zero]
        exact hcoImpl _
      · simp
    · simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hcoImpl _
      · simp
  have hDegreeLeMul : R.natDegree ≤ 2 * e ^ 2 := by
    have h1 : R.natDegree ≤ (e + (e - 1)) * e := detLeMul_3 _ e hNormLeX
    have h2 : e + (e - 1) ≤ 2 * e := by omega
    calc R.natDegree ≤ (e + (e - 1)) * e := h1
      _ ≤ 2 * e * e := Nat.mul_le_mul_right _ h2
      _ = 2 * e ^ 2 := by ring
  refine ⟨R.roots.toFinset, ?_, fun a ha => ?_⟩
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hDegreeLeMul)
  · have hRLeA : R.eval a ≠ 0 := by
      intro h0
      apply ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0Impl]
      exact h0
    have hPolynomialDistinct_22 : Polynomial.evalRingHom a P.leadingCoeff ≠ 0 := by
      rw [hlc, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact hc
    have hMinpolyIdentity_14 : (P.map (Polynomial.evalRingHom a)).natDegree = e := by
      rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hPolynomialDistinct_22, hdegImpl]
    rw [separableIffPolynomial _ e he hMinpolyIdentity_14, Polynomial.derivative_map,
      Polynomial.resultant_map_map, Polynomial.coe_evalRingHom]
    exact hRLeA

theorem aevalIdentity_757 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B) (f : Fin 3 → A) (G : MvPolynomial (Fin 3) ℤ) :
    φ (aeval f G) = aeval (fun j => φ (f j)) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp only [eq_intCast, map_intCast]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, aeval_X]

theorem aevalMvPolynomial_17 (F : MvPolynomial (Fin 3) ℚ) :
    X 0 ∣ F - aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) F := by
  set z : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, X 1, X 2] with hz
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, show p * X i - aeval z p * z i =
      (p - aeval z p) * X i + aeval z p * (X i - z i) by ring]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    fin_cases i <;> simp [hz]

theorem aevalCompAevalApply {K : Type} [Field K] [CharZero K] (F : MvPolynomial (Fin 3) ℚ)
    (hF : Irreducible F) (v : Fin 3 → K) (hvImpl : aeval v F = 0)
    (f g : Fin 3 → MvPolynomial (Fin 3) ℚ) (hfg : ∀ j, aeval g (f j) = X j)
    (hz : aeval (fun j => aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j)) F = 0)
    (hl : aeval v (g 0) ≠ 0)
    (hAlgebraMapNeZero : eval 0 (g 0) = 0) : False := by
  have hidImpl : aeval g (aeval f F) = F := by
    rw [comp_aeval_apply, show (fun j => aeval g (f j)) = X from funext hfg, aeval_X_left_apply]
  have hz' : aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (aeval f F) = 0 := by
    rw [comp_aeval_apply]; exact hz
  obtain ⟨U, hU⟩ : X 0 ∣ aeval f F := by
    have := aevalMvPolynomial_17 (aeval f F)
    rwa [hz', sub_zero] at this
  have hFUImpl : F = g 0 * aeval g U := by rw [← hidImpl, hU, map_mul, aeval_X]
  rcases hF.isUnit_or_isUnit hFUImpl with h | h
  · have := h.map (eval 0)
    rw [hAlgebraMapNeZero] at this
    exact not_isUnit_zero this
  · have h2 := (h.map (aeval v)).ne_zero
    rw [hFUImpl, map_mul] at hvImpl
    exact mul_ne_zero hl h2 hvImpl

theorem mvPolynomialEqZero_70 (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G = 0) :
    aeval (fun j => C (p j) * X 1 + C (q j) * X 2 : Fin 3 → MvPolynomial (Fin 3) ℚ) G = 0 := by
  set K : MvPolynomial (Fin 3) ℚ := aeval (fun j => C (p j) * X 1 + C (q j) * X 2) G with hK
  have h0 : K * X 1 = 0 := by
    refine MvPolynomial.funext fun y => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y 1 = 0
    · rw [hy, mul_zero]
    · apply mul_eq_zero_of_left
      have h1 : eval y K = aeval (fun j => y 1 * (p j + q j * (y 2 / y 1))) G := by
        rw [hK, aevalIdentity_757]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp only [map_add, map_mul, eval_C, eval_X]
        field_simp
      have h2 : aeval (fun j => p j + q j * (y 2 / y 1)) G = 0 := by
        have := congrArg (Polynomial.evalRingHom (y 2 / y 1)) hQ
        rw [aevalIdentity_757, map_zero] at this
        rw [← this]
        refine congrArg (fun w => aeval w G) (funext fun j => ?_)
        simp
      rw [h1, evalIdentity_86 G e he, h2, mul_zero]
  exact (mul_eq_zero.mp h0).resolve_right (X_ne_zero _)

theorem aevalNeZero_76 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (v : Fin 3 → K)
    (hvImpl : aeval v G = 0) (p q : Fin 3 → ℚ) (f g : Fin 3 → MvPolynomial (Fin 3) ℚ)
    (hfg : ∀ j, aeval g (f j) = X j)
    (hpq : ∀ j, aeval (![0, X 1, X 2] : Fin 3 → MvPolynomial (Fin 3) ℚ) (f j) =
      C (p j) * X 1 + C (q j) * X 2)
    (hl : aeval v (g 0) ≠ 0) (hAlgebraMapNeZero : eval 0 (g 0) = 0) :
    aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0 := by
  intro hQ
  refine aevalCompAevalApply _ hirr v ?_ f g hfg ?_ hl hAlgebraMapNeZero
  · rw [aevalIdentity_603]; exact hvImpl
  · rw [← algebraMap_int_eq, aeval_map_algebraMap]
    simp_rw [hpq]
    exact mvPolynomialEqZero_70 G e he p q hQ

theorem aevalLeE (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (hG : G.totalDegree ≤ e)
    (f : Fin 3 → Polynomial ℚ) (hf : ∀ j, (f j).natDegree ≤ 1) : (aeval f G).natDegree ≤ e := by
  rw [aeval_def, eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [eq_intCast (algebraMap ℤ (Polynomial ℚ)), Polynomial.natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (d j) (hf j))).trans ?_)
  refine le_trans ?_ ((le_totalDegree hd).trans hG)
  rw [Finsupp.sum]

theorem evalNeZero_67 (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ B : Finset ℤ, B.card ≤ Q.natDegree ∧ ∀ al : ℤ, al ∉ B → Q.eval (al : ℚ) ≠ 0 := by
  refine ⟨Q.roots.toFinset.image Int.floor, ?_, fun al halImpl h0 => halImpl ?_⟩
  · exact Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_roots' Q))
  · refine Finset.mem_image.mpr ⟨al, ?_, Int.floor_intCast al⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact h0

theorem isCoprimePolynomial_2 (P : Polynomial ℚ) (c : ℚ) (hc : c ≠ 0) : IsCoprime P (Polynomial.C c) :=
  ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← Polynomial.C_mul, inv_mul_cancel₀ hc,
    Polynomial.C_1]⟩

theorem isCoprimePolynomial (P : Polynomial ℚ) (u w : ℚ) (hw : w ≠ 0) (h : P.eval (-u / w) ≠ 0) :
    IsCoprime P (Polynomial.C u + Polynomial.C w * Polynomial.X) := by
  have hw' : w * (-u / w) = -u := by field_simp
  have he : Polynomial.C u + Polynomial.C w * Polynomial.X =
      Polynomial.C w * (Polynomial.X - Polynomial.C (-u / w)) := by
    rw [mul_sub, ← Polynomial.C_mul, hw', Polynomial.C_neg]
    ring
  rw [he]
  refine IsCoprime.mul_right (isCoprimePolynomial_2 P w hw) ?_
  refine ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr ?_).symm
  rw [Polynomial.dvd_iff_isRoot]
  exact h

theorem qNeNatDegree (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (i : Fin 4) (p q : Fin 3 → ℚ)
    (hQ : aeval (fun j => Polynomial.C (p j) + Polynomial.C (q j) * Polynomial.X) G ≠ 0)
    (u w : ℤ → ℚ) (hw : ∀ al, w al ≠ 0)
    (hlinImpl : ∀ al : ℤ, natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X i =
      Polynomial.C (u al) + Polynomial.C (w al) * Polynomial.X)
    (hptImpl : ∀ (al : ℤ) (j : Fin 3), Polynomial.eval (-u al / w al)
      (![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] j) = p j + q j * al) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X i) := by
  refine ⟨_, hQ, aevalLeE G e he.totalDegree_le _ fun j => ?_, fun al halImpl => ?_⟩
  · rw [add_comm]
    exact Polynomial.natDegree_linear_le
  · rw [hlinImpl]
    refine isCoprimePolynomial _ _ _ (hw al) ?_
    rw [← Polynomial.coe_evalRingHom, aevalIdentity_757]
    rw [← Polynomial.coe_evalRingHom, aevalIdentity_757] at halImpl
    convert halImpl using 3
    funext j
    rw [Polynomial.coe_evalRingHom, hptImpl]
    simp

theorem qNeNatDegree_6 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (hvImpl : aeval v G = 0) (hv2Impl : v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X 2) := by
  refine qNeNatDegree G e he x0 x1 2 ![0, 1, 0] ![-1, 0, 0] ?_ (fun _ => 0) (fun _ => 1)
    (fun _ => one_ne_zero) (fun al => ?_) (fun al j => ?_)
  · refine aevalNeZero_76 G e hirr he v hvImpl _ _ ![-X 2, X 1, X 0] ![X 2, X 1, -X 0] (fun j => ?_)
      (fun j => ?_) (by simpa using hv2Impl) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [natDegreeNeEval, initInProof] <;> ring)
  · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem qNeNatDegree_2 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (hvImpl : aeval v G = 0) (hv1 : v 1 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X 1) := by
  by_cases hx : x1 = 0
  · refine ⟨1, one_ne_zero, by simp, fun al _ => ?_⟩
    have : natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X 1 = Polynomial.C (1 : ℚ) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [natDegreeNeEval, initInProof] <;> ring)
    rw [this]
    exact isCoprimePolynomial_2 _ 1 one_ne_zero
  · have hx' : (x1 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine qNeNatDegree G e he x0       x1 1 ![-(x0 : ℚ) / x1, 0, -1 / x1] ![-1, 0, 0] ?_
      (fun _ => 1) (fun _ => x1) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine aevalNeZero_76 G e hirr      he v hvImpl _ _
        ![C (-(x0 : ℚ) / x1) * X 1 - X 2, X 0, C (-1 / (x1 : ℚ)) * X 1]
        ![X 1, C (-(x1 : ℚ)) * X 2, C (x0 : ℚ) * X 2 - X 0] (fun j => ?_) (fun j => ?_)
        (by simpa using hv1) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [natDegreeNeEval, initInProof] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem qNeNatDegree_3 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (v : Fin 3 → K) (hvImpl : aeval v G = 0) (hv0Impl : v 0 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X 0) := by
  by_cases hx : x0 = 0
  · refine ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using he1, fun al halImpl => ?_⟩
    have : natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X 0 = Polynomial.C (-(al : ℚ)) := by
      subst hx; (refine Polynomial.funext fun t => ?_; simp [natDegreeNeEval, initInProof] <;> ring)
    rw [this]
    exact isCoprimePolynomial_2 _ _ (by simpa using halImpl)
  · have hx' : (x0 : ℚ) ≠ 0 := by exact_mod_cast hx
    refine qNeNatDegree G e he x0       x1 0 ![0, 1, 0] ![0, (x1 : ℚ) / x0, 1 / x0] ?_
      (fun al => -(al : ℚ)) (fun _ => x0) (fun _ => hx') (fun al => ?_) (fun al j => ?_)
    · refine aevalNeZero_76 G e hirr      he v hvImpl _ _
        ![X 0, X 1 + C ((x1 : ℚ) / x0) * X 2, C (1 / (x0 : ℚ)) * X 2]
        ![X 0, X 1 - C (x1 : ℚ) * X 2, C (x0 : ℚ) * X 2] (fun j => ?_) (fun j => ?_)
        (by simpa using hv0Impl) (by simp)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
      · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · (refine Polynomial.funext fun t => ?_; simp [natDegreeNeEval, initInProof] <;> ring)
    · fin_cases j <;> (simp <;> field_simp <;> ring)

theorem qNeNatDegree_5 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (v : Fin 3 → K) (hvImpl : aeval v G = 0)
    (hOneIdentity_14 : v 0 + v 1 + v 2 ≠ 0) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ Q.natDegree ≤ e ∧ ∀ al : ℤ, Q.eval (al : ℚ) ≠ 0 →
      IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X 3) := by
  have hm : ((x0 : ℚ) + x1 + 1) ≠ 0 := by
    have : (0 : ℚ) ≤ x0 := by exact_mod_cast h0
    have : (0 : ℚ) ≤ x1 := by exact_mod_cast h1
    linarith
  have hm' : -((x0 : ℚ) + x1 + 1) ≠ 0 := neg_ne_zero.mpr hm
  refine qNeNatDegree G e he x0 x1 3
    ![-(x0 : ℚ) / (x0 + x1 + 1), 1 - x1 / (x0 + x1 + 1), -1 / (x0 + x1 + 1)]
    ![(x0 : ℚ) / (x0 + x1 + 1) - 1, x1 / (x0 + x1 + 1), 1 / (x0 + x1 + 1)] ?_
    (fun al => (al : ℚ) - 1) (fun _ => -((x0 : ℚ) + x1 + 1)) (fun _ => hm') (fun al => ?_)
    (fun al j => ?_)
  · refine aevalNeZero_76 G e hirr he v hvImpl _ _
      ![X 0 + C (-(x0 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x0 : ℚ) / (x0 + x1 + 1) - 1) * X 2,
        C (1 - (x1 : ℚ) / (x0 + x1 + 1)) * X 1 + C ((x1 : ℚ) / (x0 + x1 + 1)) * X 2,
        C (-1 / ((x0 : ℚ) + x1 + 1)) * X 1 + C (1 / ((x0 : ℚ) + x1 + 1)) * X 2]
      ![X 0 + X 1 + X 2, X 1 - C (x1 : ℚ) * X 2, X 1 + C ((x0 : ℚ) + 1) * X 2]
      (fun j => ?_) (fun j => ?_) (by simpa using hOneIdentity_14) (by simp)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
    · fin_cases j <;> (refine MvPolynomial.funext fun y => ?_; simp <;> field_simp <;> ring)
  · (refine Polynomial.funext fun t => ?_; simp [natDegreeNeEval, initInProof] <;> ring)
  · rw [neg_div_neg_eq]
    fin_cases j <;> (simp <;> field_simp <;> ring)

theorem cardNeZero_15 {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (he : G.IsHomogeneous e) (x0 x1 : ℤ) (hc : eval ![x0, x1, 1] G ≠ 0) (s : Fin 4 → K)
    (hs : IsNondegenerateZeroSum s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 1 ∧ ∀ al : ℤ, al ∉ B →
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 := by
  set Q : Polynomial K := Polynomial.C (s 1 - x1 * s 2) * Polynomial.X +
    Polynomial.C (s 0 - x0 * s 2) with hQEqAdd
  have hQ : Q ≠ 0 := by
    intro hQ
    have ha := congrArg (Polynomial.eval 0) hQ
    have hb := congrArg (Polynomial.eval 1) hQ
    simp only [hQEqAdd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, mul_zero, zero_add, mul_one] at ha hb
    rw [ha, add_zero] at hb
    have hs0 : s 0 = x0 * s 2 := by linear_combination ha
    have hs1 : s 1 = x1 * s 2 := by linear_combination hb
    have key : aeval (Fin.init s) G = s 2 ^ e * ((eval ![x0, x1, 1] G : ℤ) : K) := by
      rw [evalEqAeval_29, ← aevalIdentity_733 G e he]
      refine congrArg (fun w => aeval w G) (funext fun j => ?_)
      fin_cases j <;> (simp [Fin.init, hs0, hs1]; try ring)
    have h2 : s 2 ≠ 0 := hs.2.1 2
    have hc' : ((eval ![x0, x1, 1] G : ℤ) : K) ≠ 0 := by exact_mod_cast hc
    rw [hsG] at key
    exact mul_ne_zero (pow_ne_zero _ h2) hc' key.symm
  refine ⟨Q.roots.toFinset.preimage (fun a : ℤ => (a : K)) Int.cast_injective.injOn, ?_,
    fun al halImpl h => halImpl ?_⟩
  · refine (Finset.card_le_card_of_injOn (fun a : ℤ => (a : K)) (fun a ha => ?_)
      Int.cast_injective.injOn).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' Q).trans ?_))
    · simpa using ha
    · rw [hQEqAdd]
      exact Polynomial.natDegree_linear_le
  · rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hQ,
      Polynomial.IsRoot.def]
    simp only [hQEqAdd, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    linear_combination h

theorem cardNeIsCoprime {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : IsNondegenerateZeroSum s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ B : Finset ℤ, B.card ≤ 4 * e + 1 ∧ ∀ al ∉ B,
      s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      ∀ i, IsCoprime (aeval ![Polynomial.C (x0 : ℚ) * Polynomial.X - Polynomial.C (al : ℚ),
        1 + Polynomial.C (x1 : ℚ) * Polynomial.X, Polynomial.X] G : Polynomial ℚ)
        (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X i) := by
  have hvImpl : aeval (Fin.init s) G = 0 := hsG
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simpa [Fin.sum_univ_four] using hs.1
  have hq : ∀ i, s i ≠ 0 := hs.2.1
  have hq3 : s 0 + s 1 + s 2 ≠ 0 := by
    rw [show s 0 + s 1 + s 2 = -s 3 by linear_combination hsum]
    exact neg_ne_zero.mpr (hq 3)
  obtain ⟨BbImpl, hBBound_6, hb⟩ := cardNeZero_15 G e he x0 x1 hc s hs hsG
  obtain ⟨LatticeSubmoduleCondition, hAevalGtElim, hd0Impl, hr0⟩ :=
    qNeNatDegree_3 G e hirr he he1 x0 x1 _ hvImpl (by simpa [Fin.init] using hq 0)
  obtain ⟨IsNoetherianRingIsAlgebraicCondition, hQ1Impl, hd1Impl, hr1⟩ :=
    qNeNatDegree_2 G e hirr he x0 x1 _ hvImpl (by simpa [Fin.init] using hq 1)
  obtain ⟨valuationSubringInProof_4, hQ2Impl, hd2Impl, hr2Impl⟩ :=
    qNeNatDegree_6 G e hirr he x0 x1 _ hvImpl (by simpa [Fin.init] using hq 2)
  obtain ⟨MatrixIntermediateFieldCondition_4, hPowBound_80, hD3EqAdd, hr3Impl⟩ :=
    qNeNatDegree_5 G e hirr he x0 x1 h0 h1 _ hvImpl (by simpa [Fin.init] using hq3)
  obtain ⟨constantZeroImpl, hB0, hB0'⟩ := evalNeZero_67 LatticeSubmoduleCondition hAevalGtElim
  obtain ⟨B1Impl, hB1, hB1'⟩ := evalNeZero_67 IsNoetherianRingIsAlgebraicCondition hQ1Impl
  obtain ⟨B2Impl, hB2, sumFinsuppEquivProdFinsuppInProof_4⟩ := evalNeZero_67 valuationSubringInProof_4 hQ2Impl
  obtain ⟨MatrixDetCondition, frameInProof_3, hFrame_92⟩ := evalNeZero_67 MatrixIntermediateFieldCondition_4 hPowBound_80
  refine ⟨BbImpl ∪ constantZeroImpl ∪ B1Impl ∪ B2Impl ∪ MatrixDetCondition, ?_, fun al halImpl => ?_⟩
  · have := Finset.card_union_le (BbImpl ∪ constantZeroImpl ∪ B1Impl ∪ B2Impl) MatrixDetCondition
    have := Finset.card_union_le (BbImpl ∪ constantZeroImpl ∪ B1Impl) B2Impl
    have := Finset.card_union_le (BbImpl ∪ constantZeroImpl) B1Impl
    have := Finset.card_union_le BbImpl constantZeroImpl
    omega
  · simp only [Finset.mem_union, not_or] at halImpl
    obtain ⟨⟨⟨⟨hab, ha0⟩, ha1Impl⟩, ha2Impl⟩, ha3Impl⟩ := halImpl
    refine ⟨hb al hab, fun i => ?_⟩
    fin_cases i
    · exact hr0 al (hB0' al ha0)
    · exact hr1 al (hB1' al ha1Impl)
    · exact hr2Impl al (sumFinsuppEquivProdFinsuppInProof_4 al ha2Impl)
    · exact hr3Impl al (hFrame_92 al ha3Impl)

theorem powNeTop {K : Type} [Field K] [CharZero K] (G : MvPolynomial (Fin 3) ℤ) (e : ℕ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) G)) (he : G.IsHomogeneous e) (he1 : 1 ≤ e)
    (x0 x1 : ℤ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (hc : eval ![x0, x1, 1] G ≠ 0)
    (s : Fin 4 → K) (hs : IsNondegenerateZeroSum s) (hsG : aeval (Fin.init s) G = 0) :
    ∃ al : ℤ, 0 ≤ al ∧ al ≤ 3 * (e + 1) ^ 2 ∧ s 0 - x0 * s 2 + al * (s 1 - x1 * s 2) ≠ 0 ∧
      (top (mvPolynomialInProof_810 G al x0 x1)).natDegree = (mvPolynomialInProof_810 G al x0 x1).totalDegree ∧
      (top (mvPolynomialInProof_810 G al x0 x1)).Separable ∧
      ∀ i, IsCoprime (top (mvPolynomialInProof_810 G al x0 x1)) (natDegreeNeEval (initInProof al x0 x1) 0 1 Polynomial.X i) := by
  obtain ⟨hIrreducibleAevalIdentity, hCastRingHomEqTotalDegree, hHspec_7, hHspec_5, hspec⟩ := irreducibleEqAeval G e hirr he he1 x0 x1 hc
  have hc' : ((eval ![x0, x1, 1] G : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hc
  obtain ⟨AnalyticAtCarrier, hBI, hHc_9⟩ := cardLePolynomial_3 _ e _ hc' hIrreducibleAevalIdentity hCastRingHomEqTotalDegree he1 hHspec_7 hHspec_5
  obtain ⟨hZeroGe_8, hBLeSubmoduleSystem, hInit⟩ := cardNeIsCoprime G e hirr he he1 x0 x1 h0 h1 hc s hs hsG
  set T : Finset ℤ := Finset.Icc 0 (3 * ((e : ℤ) + 1) ^ 2) with hT
  set S : Finset ℤ := Finset.filter (fun a : ℤ => ((a : ℤ) : ℚ) ∈ AnalyticAtCarrier) T with hS
  set notInPrime : Finset ℤ := hZeroGe_8 ∪ S with hBad
  have hfil : S.card ≤ AnalyticAtCarrier.card :=
    Finset.card_le_card_of_injOn (fun a : ℤ => (a : ℚ))
      (fun a ha => (Finset.mem_filter.mp ha).2) (fun a _ b _ h => by simpa using h)
  have hNotInPrimeIdentity : notInPrime.card ≤ 4 * e + 1 + 2 * e ^ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hBLeSubmoduleSystem (hfil.trans hBI))
  have isPreconnectedInProof_12 : T.card = 3 * (e + 1) ^ 2 + 1 := by
    rw [hT, Int.card_Icc]
    have : (3 * ((e : ℤ) + 1) ^ 2 + 1 - 0) = ((3 * (e + 1) ^ 2 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hlt : notInPrime.card < T.card := by
    rw [isPreconnectedInProof_12]
    nlinarith
  obtain ⟨al, hExistsMemNotMemOfCardLtCard_6, hExistsMemNotMemOfCardLtCard_4⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hJImpl : al ∉ hZeroGe_8 := fun h => hExistsMemNotMemOfCardLtCard_4 (Finset.mem_union_left _ h)
  have hI : (al : ℚ) ∉ AnalyticAtCarrier := fun h =>
    hExistsMemNotMemOfCardLtCard_4 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hExistsMemNotMemOfCardLtCard_6, h⟩))
  obtain ⟨hAddLeArithmetic_2, hCoeffGtIdentity⟩ := Finset.mem_Icc.mp hExistsMemNotMemOfCardLtCard_6
  obtain ⟨hNatDegreeIdentity_17, htop, hnatImpl⟩ := mvPolynomialEqTop_5 G e he al x0 x1 hc
  obtain ⟨hb, hcop⟩ := hInit al hJImpl
  refine ⟨al, hAddLeArithmetic_2, hCoeffGtIdentity, hb, ?_, ?_, ?_⟩
  · rw [htop, hnatImpl, hNatDegreeIdentity_17]
  · rw [htop, ← hspec al]
    exact hHc_9 _ hI
  · intro i
    rw [htop]
    exact hcop i

theorem aevalEqMonomial_4 (d : ℕ) (a : Fin 2 →₀ ℕ) (c : ℤ) :
    (aeval ![1, X 0, X 1] (monomial (finsuppEquivFunOnFinite_25 d a) c) : MvPolynomial (Fin 2) ℤ) =
      monomial a c := by
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_two]
  simp [finsuppEquivFunOnFinite_25, algebraMap_eq]

def evalDistinct_2 (H : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ a ∈ H.support, monomial (finsuppEquivFunOnFinite_25 H.totalDegree a) (H.coeff a)

theorem evalDistinctIsHomogeneous_3 (H : MvPolynomial (Fin 2) ℤ) : (evalDistinct_2 H).IsHomogeneous H.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ ?_
  refine degreeEqD_4 _ _ ?_
  have h := le_totalDegree ha
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem aevalEqH (H : MvPolynomial (Fin 2) ℤ) :
    (aeval ![1, X 0, X 1] (evalDistinct_2 H) : MvPolynomial (Fin 2) ℤ) = H := by
  rw [evalDistinct_2, map_sum]
  simp_rw [aevalEqMonomial_4]
  exact (as_sum H).symm

theorem evalDistinctBound_2 (H : MvPolynomial (Fin 2) ℤ) : expLeY (evalDistinct_2 H) ≤ expLeY H := by
  refine (monomialLeNatAbs_2 _ _).trans (le_of_eq ?_)
  simp_rw [monomialLeNatAbs]
  rfl

theorem aevalEqZero_139 {K : Type} [Field K] (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → K)
    (hs0 : s 0 ≠ 0) (hz : aeval ![s 1 / s 0, s 2 / s 0] H = 0) :
    aeval (Fin.init s) (evalDistinct_2 H) = 0 := by
  have h1 : aeval ![s 1 / s 0, s 2 / s 0]
      (aeval ![1, X 0, X 1] (evalDistinct_2 H) : MvPolynomial (Fin 2) ℤ) = 0 := by
    rw [aevalEqH]; exact hz
  rw [comp_aeval_apply] at h1
  have h2 : aeval (Fin.init s) (evalDistinct_2 H) = s 0 ^ H.totalDegree *
      aeval (fun j => aeval ![s 1 / s 0, s 2 / s 0]
        ((![1, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℤ) j)) (evalDistinct_2 H) := by
    rw [← aevalIdentity_733 _ _ (evalDistinctIsHomogeneous_3 H)]
    refine congrArg (fun w => aeval w (evalDistinct_2 H)) (funext fun j => ?_)
    fin_cases j <;> simp [Fin.init] <;> field_simp
  rw [h2, h1, mul_zero]

end totalDegreeSum

theorem totalDegreeSum : ValuationFilterCondition := by
  intro F _ _ m H s hH hb hz hs
  have hs0 : s 0 ≠ 0 := hs.2.1 0
  have hG0Impl : totalDegreeSum.evalDistinct_2 H ≠ 0 := by
    intro h0
    apply hH
    rw [← totalDegreeSum.aevalEqH H, h0, map_zero]
  have hBaseMembership : Bounded m (totalDegreeSum.evalDistinct_2 H) :=
    ⟨(totalDegreeSum.evalDistinctIsHomogeneous_3 H).totalDegree_le.trans hb.1,
      (totalDegreeSum.evalDistinctBound_2 H).trans hb.2⟩
  obtain ⟨G, e, hirr, he, he1, hem, hMvPolynomialEqZero, hl1Impl⟩ := totalDegreeSum.valuationEqAlgebraMap m H.totalDegree
    (totalDegreeSum.evalDistinct_2 H) (Fin.init s) hG0Impl (totalDegreeSum.evalDistinctIsHomogeneous_3 H) hBaseMembership
    (totalDegreeSum.aevalEqZero_139 H s hs0 hz)
  have hG0Impl : G ≠ 0 := by rintro rfl; simp at hirr
  obtain ⟨x0, x1, h0, hMulNeMulNeZero_4, h1, lamInProof_79, hc⟩ := totalDegreeSum.valuationLtOne_4 G e hG0Impl he
  obtain ⟨al, hAddLeArithmetic_2, hale, hb0Impl, hdegImpl, hsep, hcop⟩ :=
    totalDegreeSum.powNeTop G e hirr he he1 x0 x1 h0 h1 hc s hs hMvPolynomialEqZero
  obtain ⟨hsum, carrierInProof_18, hptImpl, hzeroImpl⟩ := totalDegreeSum.evalLtTaylor G e he al x0 x1 s hs hMvPolynomialEqZero hb0Impl
  obtain ⟨heightLeFinrank, hcz⟩ := totalDegreeSum.size m e G he hem hl1Impl al x0 x1 ⟨hAddLeArithmetic_2, hale⟩ ⟨h0, hMulNeMulNeZero_4, h1, lamInProof_79⟩
  exact ⟨totalDegreeSum.mvPolynomialInProof_810 G al x0 x1, totalDegreeSum.initInProof al x0 x1,
    s 0 - x0 * s 2 + al * (s 1 - x1 * s 2),
    (s 1 - x1 * s 2) / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)),
    s 2 / (s 0 - x0 * s 2 + al * (s 1 - x1 * s 2)), ⟨⟨heightLeFinrank, hcz⟩,
    totalDegreeSum.irreducibleCastRingHom G e hirr he he1 al x0 x1 hc, ⟨hdegImpl, hsep, hcop⟩, hsum, carrierInProof_18,
    ⟨hs, hptImpl, hzeroImpl⟩⟩⟩

end Arithmetic.LevelSeven.Field
