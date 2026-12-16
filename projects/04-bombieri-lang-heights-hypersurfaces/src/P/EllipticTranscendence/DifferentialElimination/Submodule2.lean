import Mathlib
import P.EllipticTranscendence.DifferentialElimination.VarsCore
import P.EllipticTranscendence.DifferentialElimination.LamHcong
import P.EllipticTranscendence.DifferentialElimination.LamBind
import P.EllipticTranscendence.DifferentialElimination.ModelSpecCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimates.G IsogenyEstimates.E

noncomputable section

def existsIsUnitFactorial_2 (P : Polynomial MvPolynomialCarrier_2) : ℕ := ∑ i ∈ P.support, l1InProof_2 (P.coeff i)

theorem mvPolynomialEqZero_38 : l1InProof_2 (0 : MvPolynomialCarrier_2) = 0 := by simp [l1InProof_2]

theorem coeffIdentity_200 (P : Polynomial MvPolynomialCarrier_2) (S : Finset ℕ) (h : P.support ⊆ S) :
    existsIsUnitFactorial_2 P = ∑ i ∈ S, l1InProof_2 (P.coeff i) := by
  unfold existsIsUnitFactorial_2
  apply Finset.sum_subset h
  intro i _ hi
  rw [Polynomial.notMem_support_iff.1 hi, mvPolynomialEqZero_38]

theorem addBound_72 (a b : MvPolynomialCarrier_2) : l1InProof_2 (a + b) ≤ l1InProof_2 a + l1InProof_2 b := by
  have := (sumBoundTotalDegreeFinsetSum (Fin 10) (Fin 2) Finset.univ ![a, b]).1
  simpa [Fin.sum_univ_two] using this

theorem mulBoundInProof_22 (a b : MvPolynomialCarrier_2) : l1InProof_2 (a * b) ≤ l1InProof_2 a * l1InProof_2 b := (totalDegreeMul_2 _ a b).1

theorem addBound_563 (P Q : Polynomial MvPolynomialCarrier_2) : existsIsUnitFactorial_2 (P + Q) ≤ existsIsUnitFactorial_2 P + existsIsUnitFactorial_2 Q := by
  classical
  rw [coeffIdentity_200 (P + Q) (P.support ∪ Q.support) Polynomial.support_add,
    coeffIdentity_200 P (P.support ∪ Q.support) Finset.subset_union_left,
    coeffIdentity_200 Q _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact addBound_72 _ _

theorem sumBound_244 {ι : Type*} (s : Finset ι) (f : ι → Polynomial MvPolynomialCarrier_2) :
    existsIsUnitFactorial_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, existsIsUnitFactorial_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [existsIsUnitFactorial_2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (addBound_563 _ _).trans (Nat.add_le_add_left ih _)

theorem polynomialBound_64 (n : ℕ) (a : MvPolynomialCarrier_2) : existsIsUnitFactorial_2 (Polynomial.monomial n a) ≤ l1InProof_2 a := by
  classical
  rw [coeffIdentity_200 _ {n} (Polynomial.support_monomial_subset n a)]
  simp

theorem mulBoundInProof_436 (P Q : Polynomial MvPolynomialCarrier_2) : existsIsUnitFactorial_2 (P * Q) ≤ existsIsUnitFactorial_2 P * existsIsUnitFactorial_2 Q := by
  rw [Polynomial.mul_eq_sum_sum]
  calc _ ≤ ∑ i ∈ P.support, existsIsUnitFactorial_2 (Q.sum fun j a => Polynomial.monomial (i + j) (P.coeff i * a)) :=
        sumBound_244 _ _
    _ ≤ ∑ i ∈ P.support, ∑ j ∈ Q.support, l1InProof_2 (P.coeff i) * l1InProof_2 (Q.coeff j) :=
        Finset.sum_le_sum fun i _ => by
          simp only [Polynomial.sum]
          exact (sumBound_244 _ _).trans (Finset.sum_le_sum fun j _ =>
            (polynomialBound_64 _ _).trans (mulBoundInProof_22 _ _))
    _ = existsIsUnitFactorial_2 P * existsIsUnitFactorial_2 Q := by rw [existsIsUnitFactorial_2, existsIsUnitFactorial_2, Finset.sum_mul_sum]

theorem oneIdentity_407 : l1InProof_2 (1 : MvPolynomialCarrier_2) = 1 := by simp [l1InProof_2]

theorem polynomialBound_30 (a : MvPolynomialCarrier_2) : existsIsUnitFactorial_2 (Polynomial.C a) ≤ l1InProof_2 a := by
  rw [← Polynomial.monomial_zero_left]; exact polynomialBound_64 _ _

theorem polynomialLeOne_14 : existsIsUnitFactorial_2 (Polynomial.X : Polynomial MvPolynomialCarrier_2) ≤ 1 := by
  rw [← Polynomial.monomial_one_one_eq_X]
  exact (polynomialBound_64 _ _).trans oneIdentity_407.le

theorem powBoundInProof_1778 (P : Polynomial MvPolynomialCarrier_2) (i : ℕ) : existsIsUnitFactorial_2 (P ^ i) ≤ existsIsUnitFactorial_2 P ^ i := by
  induction i with
  | zero => simpa using (polynomialBound_30 1).trans oneIdentity_407.le
  | succ i ih => rw [pow_succ, pow_succ]; exact (mulBoundInProof_436 _ _).trans (Nat.mul_le_mul ih le_rfl)

theorem mulBoundInProof_181 (f : MvPolynomialCarrier_2 →+* MvPolynomialCarrier_2) (P : Polynomial MvPolynomialCarrier_2) (d Mf : ℕ)
    (hf : ∀ a : MvPolynomialCarrier_2, a.totalDegree ≤ d → l1InProof_2 (f a) ≤ l1InProof_2 a * Mf)
    (hd : ∀ n, (P.coeff n).totalDegree ≤ d) : existsIsUnitFactorial_2 (P.map f) ≤ existsIsUnitFactorial_2 P * Mf := by
  rw [coeffIdentity_200 _ P.support (Polynomial.support_map_subset f P), existsIsUnitFactorial_2, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_map]; exact hf _ (hd i)

def submoduleInProof_6 (P : Polynomial MvPolynomialCarrier_2) (a b : ℕ) : Prop := ∀ n, (P.coeff n).totalDegree ≤ a + b * n

theorem submoduleInProof_366 {P : Polynomial MvPolynomialCarrier_2} {a b a' b' : ℕ} (h : submoduleInProof_6 P a b) (ha : a ≤ a') (hb : b ≤ b') :
    submoduleInProof_6 P a' b' := fun n => (h n).trans (Nat.add_le_add ha (Nat.mul_le_mul_right n hb))

theorem submoduleInProof_663 {P Q : Polynomial MvPolynomialCarrier_2} {a b : ℕ} (hP : submoduleInProof_6 P a b) (hQ : submoduleInProof_6 Q a b) : submoduleInProof_6 (P + Q) a b :=
  fun n => by
    rw [Polynomial.coeff_add]
    exact (totalDegree_add _ _).trans (max_le (hP n) (hQ n))

theorem submoduleInProof_652 (a b : ℕ) : submoduleInProof_6 0 a b := fun n => by simp

theorem submoduleMembership_119 {ι : Type*} (s : Finset ι) (f : ι → Polynomial MvPolynomialCarrier_2) {a b : ℕ}
    (h : ∀ i ∈ s, submoduleInProof_6 (f i) a b) : submoduleInProof_6 (∑ i ∈ s, f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using submoduleInProof_652 a b
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact submoduleInProof_663 (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submoduleInProof_432 {P Q : Polynomial MvPolynomialCarrier_2} {a a' b : ℕ} (hP : submoduleInProof_6 P a b) (hQ : submoduleInProof_6 Q a' b) :
    submoduleInProof_6 (P * Q) (a + a') b := fun n => by
  rw [Polynomial.coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x hx => ?_)
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  refine (totalDegree_mul _ _).trans ?_
  calc _ ≤ (a + b * x.1) + (a' + b * x.2) := Nat.add_le_add (hP x.1) (hQ x.2)
    _ = a + a' + b * n := by rw [← hx]; ring

theorem submodulePolynomial_13 (p : MvPolynomialCarrier_2) (a b : ℕ) (h : p.totalDegree ≤ a) : submoduleInProof_6 (Polynomial.C p) a b := fun n => by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h.trans (Nat.le_add_right _ _)
  · simp

theorem submodulePolynomial_11 (p : MvPolynomialCarrier_2) (m a b : ℕ) (h : p.totalDegree ≤ a + b * m) :
    submoduleInProof_6 (Polynomial.C p * Polynomial.X ^ m) a b := fun n => by
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hn
  · rw [hn]; exact h
  · simp

theorem submodulePolynomial_10 (b : ℕ) : submoduleInProof_6 (Polynomial.X : Polynomial MvPolynomialCarrier_2) 0 b := fun n => by
  rw [Polynomial.coeff_X]
  split_ifs <;> simp

theorem submodulePolynomial_12 (a b : ℕ) : submoduleInProof_6 (1 : Polynomial MvPolynomialCarrier_2) a b := by
  simpa using submodulePolynomial_13 1 a b (by simp)

theorem submoduleInProof_533 {P : Polynomial MvPolynomialCarrier_2} {a b : ℕ} (h : submoduleInProof_6 P a b) (i : ℕ) : submoduleInProof_6 (P ^ i) (i * a) b := by
  induction i with
  | zero => simpa using submodulePolynomial_12 0 b
  | succ i ih => rw [pow_succ, Nat.succ_mul]; exact submoduleInProof_432 ih h

theorem submoduleInProof_448 {P : Polynomial MvPolynomialCarrier_2} {a b : ℕ} (h : submoduleInProof_6 P a b) (h0 : P.coeff 0 = 0) :
    submoduleInProof_6 P 0 (a + b) := fun n => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  · calc _ ≤ a + b * n := h n
      _ ≤ 0 + (a + b) * n := by nlinarith

theorem submoduleInProof_309 (f : MvPolynomialCarrier_2 →+* MvPolynomialCarrier_2) {P : Polynomial MvPolynomialCarrier_2} {a b : ℕ}
    (hf : ∀ p : MvPolynomialCarrier_2, (f p).totalDegree ≤ p.totalDegree) (h : submoduleInProof_6 P a b) : submoduleInProof_6 (P.map f) a b :=
  fun n => by rw [Polynomial.coeff_map]; exact (hf _).trans (h n)

theorem mvPolynomialBound_11 (a : ℤ) : l1InProof_2 (C a : MvPolynomialCarrier_2) ≤ a.natAbs := by
  classical
  by_cases ha : a = 0
  · simp [ha, l1InProof_2]
  · rw [MvPolynomial.C_apply, l1InProof_2, MvPolynomial.support_monomial, if_neg ha,
      Finset.sum_singleton, MvPolynomial.coeff_monomial, if_pos rfl]

theorem mvPolynomialEqOne_3 (i : Fin 10) : l1InProof_2 (X i : MvPolynomialCarrier_2) = 1 := by
  classical
  simp [l1InProof_2, MvPolynomial.support_X]

theorem totalDegreeBound_60 (b : Y) : (bindMvPolynomial b).totalDegree ≤ b.totalDegree ∧ l1InProof_2 (bindMvPolynomial b) ≤ l1InProof_2 b := by
  have h := lamBind (Fin 5) (Fin 10) b mvPolynomialInProof_74
  refine ⟨h.2 fun i => by simp [mvPolynomialInProof_74], ?_⟩
  have := h.1 1 le_rfl fun i => by simp [mvPolynomialInProof_74, mvPolynomialEqOne_3]
  simpa [bindMvPolynomial] using this

theorem totalDegreeLePow_4 (j : ℕ) (i : Fin 5) : (bindMvPolynomial ((D ℤ)^[j] (X i))).totalDegree ≤ 1 + 2 * j ∧
    l1InProof_2 (bindMvPolynomial ((D ℤ)^[j] (X i))) ≤ (100 * (j + 1)) ^ j := by
  have h := succIterateSuccApply_2 j i
  have h2 := totalDegreeBound_60 ((D ℤ)^[j] (X i))
  exact ⟨h2.1.trans h.1, h2.2.trans h.2⟩

theorem totalDegreeBound_55 (n : ℕ) (p : MvPolynomialCarrier_2) : (C ((n : ℕ) : ℤ) * p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]

theorem submodulePolynomial_6 (μ T c : ℕ) : submoduleInProof_6 (polynomialInProof_16 μ T c) (2 * μ + 3) 2 := by
  unfold polynomialInProof_16
  refine submoduleInProof_663 (submodulePolynomial_13 _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (submoduleMembership_119 _ _ fun i _ => submoduleMembership_119 _ _ fun j hj => ?_)
  refine submodulePolynomial_11 _ _ _ _ ((totalDegreeBound_55 _ _).trans ((totalDegreeLePow_4 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).1
  omega

theorem submodulePolynomial_9 (μ T c : ℕ) : submoduleInProof_6 (polynomialInProof_16 μ T c) (2 * T) 0 := by
  unfold polynomialInProof_16
  refine submoduleInProof_663 (submodulePolynomial_13 _ _ _ (by rw [totalDegree_C]; exact Nat.zero_le _)) (submoduleMembership_119 _ _ fun i _ => submoduleMembership_119 _ _ fun j hj => ?_)
  refine submodulePolynomial_11 _ _ _ _ ((totalDegreeBound_55 _ _).trans ((totalDegreeLePow_4 j _).1.trans ?_))
  have := (Finset.mem_Ioo.1 hj).2
  omega

theorem polynomialBound_67 (p : MvPolynomialCarrier_2) (m : ℕ) : existsIsUnitFactorial_2 (Polynomial.C p * Polynomial.X ^ m) ≤ l1InProof_2 p := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  exact polynomialBound_64 _ _

theorem polynomialLeFactorial (μ T c : ℕ) :
    existsIsUnitFactorial_2 (polynomialInProof_16 μ T c) ≤ (3 * T + 1) * ((c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T) := by
  unfold polynomialInProof_16
  set Bd := (c + 1) ^ 3 * μ.factorial * T.factorial * (100 * T) ^ T
  have hT : 1 ≤ (100 * T) ^ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · simp [h]
    · exact Nat.one_le_pow _ _ (by omega)
  have hc0 : l1InProof_2 (C ((μ.factorial * T.factorial : ℕ) : ℤ) : MvPolynomialCarrier_2) ≤ Bd := by
    refine (mvPolynomialBound_11 _).trans ?_
    simp only [Int.natAbs_natCast, Bd]
    have : 1 ≤ (c + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    calc μ.factorial * T.factorial = 1 * μ.factorial * T.factorial * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul this le_rfl) le_rfl) hT
  have htermImpl : ∀ i : Fin 3, ∀ j ∈ Finset.Ioo μ T,
      existsIsUnitFactorial_2 (Polynomial.C (C ((c ^ (i.val + 1) * μ.factorial * (T.factorial / j.factorial) : ℕ) : ℤ) *
        bindMvPolynomial ((D ℤ)^[j] (X (IsogenyEstimates.M.powerSeries_7 i)))) * Polynomial.X ^ (j - μ - 1)) ≤ Bd := by
    intro i j hj
    have hjT : j < T := (Finset.mem_Ioo.1 hj).2
    refine (polynomialBound_67 _ _).trans ((mulBoundInProof_22 _ _).trans ?_)
    refine Nat.mul_le_mul ((mvPolynomialBound_11 _).trans ?_) ((totalDegreeLePow_4 j _).2.trans ?_)
    · simp only [Int.natAbs_natCast]
      refine Nat.mul_le_mul (Nat.mul_le_mul ?_ le_rfl) (Nat.div_le_self _ _)
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    · calc (100 * (j + 1)) ^ j ≤ (100 * T) ^ j := Nat.pow_le_pow_left (by omega) _
        _ ≤ (100 * T) ^ T := Nat.pow_le_pow_right (by omega) hjT.le
  refine (addBound_563 _ _).trans ?_
  refine (Nat.add_le_add ((polynomialBound_30 _).trans hc0) ((sumBound_244 _ _).trans (Finset.sum_le_sum fun i _ =>
    (sumBound_244 _ _).trans (Finset.sum_le_sum (htermImpl i))))).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.card_Ioo, smul_eq_mul]
  have : T - μ - 1 ≤ T := by omega
  nlinarith

theorem totalDegreeBound_66 (p : MvPolynomialCarrier_2) (n : ℕ) : (p * C ((n : ℕ) : ℤ)).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]

theorem mulBoundInProof_363 (p : MvPolynomialCarrier_2) (n : ℕ) : l1InProof_2 (p * C ((n : ℕ) : ℤ)) ≤ l1InProof_2 p * n :=
  (mulBoundInProof_22 _ _).trans (Nat.mul_le_mul le_rfl ((mvPolynomialBound_11 _).trans (by simp)))

theorem mulBoundInProof_422 (p : MvPolynomialCarrier_2) (n : ℕ) : l1InProof_2 (C ((n : ℕ) : ℤ) * p) ≤ n * l1InProof_2 p :=
  (mulBoundInProof_22 _ _).trans (Nat.mul_le_mul ((mvPolynomialBound_11 _).trans (by simp)) le_rfl)

theorem submodulePolynomial_7 (lam : Fin 10 → MvPolynomialCarrier_2) (μ T' c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2)
    (a1 b dα hSymplecticGroupIdentity sumSubDistribSubEqAddNegGt derivationSubmodule : ℕ)
    (hX : submoduleInProof_6 (Polynomial.X * (polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)) a1 b)
    (hα : α.totalDegree ≤ dα) (hβ : β'.totalDegree ≤ hSymplecticGroupIdentity) (hN : submoduleInProof_6 N sumSubDistribSubEqAddNegGt 0)
    (hP : ∀ n, (PpImpl.coeff n).totalDegree ≤ derivationSubmodule) :
    submoduleInProof_6 (polynomialInProof_12 lam μ T' c N PpImpl α β') (dα + sumSubDistribSubEqAddNegGt + (hSymplecticGroupIdentity + (derivationSubmodule + PpImpl.natDegree * a1))) b := by
  unfold polynomialInProof_12
  refine submoduleInProof_663 (submoduleInProof_366 (a' := dα + sumSubDistribSubEqAddNegGt + (hSymplecticGroupIdentity + (derivationSubmodule + PpImpl.natDegree * a1)))
    (submoduleInProof_432 (submodulePolynomial_13 _ dα b ((totalDegreeBound_55 _ _).trans hα)) (submoduleInProof_366 hN le_rfl (Nat.zero_le b)))
    (by omega) le_rfl) (submoduleInProof_366 (a' := dα + sumSubDistribSubEqAddNegGt + (hSymplecticGroupIdentity + (derivationSubmodule + PpImpl.natDegree * a1)))
    (submoduleInProof_432 (submodulePolynomial_13 _ hSymplecticGroupIdentity b hβ) (submoduleMembership_119 (a := derivationSubmodule + PpImpl.natDegree * a1) _ _ fun i hi => ?_)) (by omega) le_rfl)
  have hi : i ≤ PpImpl.natDegree := by simpa [Nat.lt_succ_iff] using hi
  exact submoduleInProof_366 (submoduleInProof_432 (submodulePolynomial_13 _ derivationSubmodule b ((totalDegreeBound_66 _ _).trans (hP _))) (submoduleInProof_533 hX i))
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _) le_rfl

theorem polynomialLeFactorial_2 (lam : Fin 10 → MvPolynomialCarrier_2) (μ T' c : ℕ) (N PpImpl : Polynomial MvPolynomialCarrier_2) (α β' : MvPolynomialCarrier_2) (P : ℕ)
    (hP1 : 1 ≤ P) (polynomialInProof_119 : existsIsUnitFactorial_2 (Polynomial.X * (polynomialInProof_16 μ (T' + μ) c).map (bind₁ lam)) ≤ P) :
    existsIsUnitFactorial_2 (polynomialInProof_12 lam μ T' c N PpImpl α β') ≤ (T' + μ).factorial ^ PpImpl.natDegree * l1InProof_2 α * existsIsUnitFactorial_2 N +
      l1InProof_2 β' * ((∑ n ∈ Finset.range (PpImpl.natDegree + 1), l1InProof_2 (PpImpl.coeff n)) *
        (T' + μ).factorial ^ PpImpl.natDegree * P ^ PpImpl.natDegree) := by
  unfold polynomialInProof_12
  set k := PpImpl.natDegree
  set AddSubgroupMatrixWIdentityData := (T' + μ).factorial
  refine (addBound_563 _ _).trans (Nat.add_le_add ((mulBoundInProof_436 _ _).trans (Nat.mul_le_mul
    ((polynomialBound_30 _).trans ((mulBoundInProof_22 _ _).trans (Nat.mul_le_mul ((mvPolynomialBound_11 _).trans (by simp)) le_rfl)))
    le_rfl)) ((mulBoundInProof_436 _ _).trans (Nat.mul_le_mul (polynomialBound_30 _) ?_)))
  refine (sumBound_244 _ _).trans ?_
  have supportInProof_11 : ∀ i ∈ Finset.range (k + 1), AddSubgroupMatrixWIdentityData ^ (k - i) ≤ AddSubgroupMatrixWIdentityData ^ k := fun i _ =>
    Nat.pow_le_pow_right (Nat.factorial_pos _) (Nat.sub_le _ _)
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), l1InProof_2 (PpImpl.coeff (k - i)) * AddSubgroupMatrixWIdentityData ^ k * P ^ k :=
        Finset.sum_le_sum fun i hi => by
          have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
          refine (mulBoundInProof_436 _ _).trans (Nat.mul_le_mul ((polynomialBound_30 _).trans ((mulBoundInProof_363 _ _).trans
            (Nat.mul_le_mul le_rfl (supportInProof_11 i hi)))) ((powBoundInProof_1778 _ _).trans ?_))
          exact (Nat.pow_le_pow_left polynomialInProof_119 i).trans (Nat.pow_le_pow_right hP1 hi')
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact Finset.sum_range_reflect (fun n => l1InProof_2 (PpImpl.coeff n)) (k + 1)

theorem polynomialBound_43 (lam : Fin 10 → MvPolynomialCarrier_2) (M : ℕ) (hM : 1 ≤ M) (hlam : ∀ i, l1InProof_2 (lam i) ≤ M)
    (μ T c : ℕ) :
    existsIsUnitFactorial_2 (Polynomial.X * (polynomialInProof_16 μ T c).map (bind₁ lam)) ≤ existsIsUnitFactorial_2 (polynomialInProof_16 μ T c) * M ^ (2 * T) := by
  refine (mulBoundInProof_436 _ _).trans ?_
  refine (Nat.mul_le_mul polynomialLeOne_14 le_rfl).trans ?_
  rw [one_mul]
  refine mulBoundInProof_181 _ _ (2 * T) _ (fun a ha => ?_) (fun n => by simpa using submodulePolynomial_9 μ T c n)
  refine ((lamBind (Fin 10) (Fin 10) a lam).1 M hM hlam).trans (Nat.mul_le_mul le_rfl ?_)
  exact Nat.pow_le_pow_right hM ha

end
end IsogenyEstimates.X.AdicAbvAddLeMaxMaxSynthPendingTheory
