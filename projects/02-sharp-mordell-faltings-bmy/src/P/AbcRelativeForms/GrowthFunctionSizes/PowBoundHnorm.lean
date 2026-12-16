module
public import P.AbcRelativeForms.GrowthFunctionSizes.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.ModelProximityRelations Arithmetic.V.UniformlyEncardCondition

section norm
variable {σ : Type}

private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffBound_13 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  have hP : supportCoeff_2 P = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  have hQ : supportCoeff_2 Q = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      simp [MvPolynomial.notMem_support_iff.mp ha]
  calc supportCoeff_2 (P + Q) = ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_subset MvPolynomial.support_add fun a _ ha => by
          rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = supportCoeff_2 P + supportCoeff_2 Q := by rw [Finset.sum_add_distrib, hP, hQ]

private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_13 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffLeNatAbs_2 (d : σ →₀ ℕ) (r : ℤ) :
    supportCoeff_2 (MvPolynomial.monomial d r) = r.natAbs := by
  classical
  by_cases h : r = 0 <;> simp [supportCoeff_2, MvPolynomial.support_monomial, h]

private theorem supportCoeffEqNatAbs_2 (r : ℤ) :
    supportCoeff_2 (MvPolynomial.C r : MvPolynomial σ ℤ) = r.natAbs := by
  rw [MvPolynomial.C_apply, supportCoeffLeNatAbs_2]

private theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← MvPolynomial.C_1, supportCoeffEqNatAbs_2]
  rfl

private theorem supportCoeffEqN (n : ℕ) : supportCoeff_2 (n : MvPolynomial σ ℤ) = n := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial σ ℤ), supportCoeffEqNatAbs_2, Int.natAbs_natCast]

private theorem supportCoeffIdentity_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2, MvPolynomial.support_neg]

private theorem supportCoeffBound_14 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul_monomial]
  rw [h]
  refine (supportCoeffBound_4 _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => supportCoeffBound_4 _ _).trans_eq ?_
  simp only [supportCoeffLeNatAbs_2, Int.natAbs_mul]
  rw [supportCoeff_2, supportCoeff_2, Finset.sum_mul_sum]

private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, supportCoeff_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, supportCoeffEqOne_3]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul_left _ ih)

end norm

section esymmInProof_2
variable (N : ℕ)

private def mvPolynomialInProof_230 (j : ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : j < N then MvPolynomial.X ⟨j, h⟩ else if j = N then 1 else 0

private def mvPolynomialInProof_332 (j : ℕ) : MvPolynomial (Fin N) ℤ := if j ≤ N then mvPolynomialInProof_230 N (N - j) else 0

private def mvPolynomialInProof_353 : ℕ → MvPolynomial (Fin N) ℤ
  | 0 => N
  | m + 1 => -((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolynomialInProof_332 N (m + 1) -
      ∑ i ∈ Finset.range m, mvPolynomialInProof_332 N (i + 1) * mvPolynomialInProof_353 (m - i)

private def mvPolynomialInProof_344 (E : ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ f : Fin E → Fin (N + 1),
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolynomialInProof_230 N (f t + 1)) *
      mvPolynomialInProof_353 N (∑ t, ((f t : ℕ) + 1))

end esymmInProof_2

section evaluation
open Arithmetic.V.UniformlyEncardCondition
variable {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S)

private theorem coeffEqUniv {k : ℕ} (hk : k ≤ N) :
    (∏ i, (X - C (ε i))).coeff k =
      (-1) ^ (N - k) * (Finset.univ.val.map ε).esymm (N - k) := by
  have h : ∏ i, (X - C (ε i)) = ((Finset.univ.val.map ε).map fun t => X - C t).prod := by
    rw [Multiset.map_map]
    rfl
  rw [h, Multiset.prod_X_sub_C_coeff _ (by simpa using hk)]
  simp

private theorem natDegreeLeN_5 : (∏ i, (X - C (ε i))).natDegree ≤ N :=
  (natDegree_prod_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (ε i)).trans (by simp)

private theorem mvPolynomialEqCoeff_8 (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolynomialInProof_230 N j) =
      (∏ i, (X - C (ε i))).coeff j := by
  unfold mvPolynomialInProof_230
  split_ifs with h h'
  · simp
  · subst h'
    rw [coeffEqUniv ε le_rfl]
    simp
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt
      ((natDegreeLeN_5 ε).trans_lt (by omega))]

private theorem univEqZero_3 {j : ℕ} (hj : N < j) : (Finset.univ.val.map ε).esymm j = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa using hj)]
  simp

private theorem mvPolynomialEqUniv (j : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolynomialInProof_332 N j) =
      (-1) ^ j * (Finset.univ.val.map ε).esymm j := by
  unfold mvPolynomialInProof_332
  split_ifs with h
  · rw [mvPolynomialEqCoeff_8, coeffEqUniv ε (Nat.sub_le N j), Nat.sub_sub_self h]
  · rw [map_zero, univEqZero_3 ε (by omega), mul_zero]

private theorem hasAntidiagonalEqRange {M : Type} [AddCommMonoid M] (m : ℕ) (F : ℕ × ℕ → M) :
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal (m + 1) with a.1 ∈ Set.Ioo 0 (m + 1), F a =
      ∑ i ∈ Finset.range m, F (i + 1, m - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, ite_false, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [Finset.mem_range.mp hi]

private theorem polynomialIdentity_7 (m : ℕ) :
    ∑ i, ε i ^ (m + 1) =
      -((m + 1 : ℕ) : S) * ((-1) ^ (m + 1) * (Finset.univ.val.map ε).esymm (m + 1)) -
        ∑ i ∈ Finset.range m,
          (-1) ^ (i + 1) * (Finset.univ.val.map ε).esymm (i + 1) * ∑ l, ε l ^ (m - i) := by
  have h := congrArg (MvPolynomial.aeval ε)
    (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℤ (m + 1) m.succ_pos)
  rw [hasAntidiagonalEqRange] at h
  simp only [MvPolynomial.psum, map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_X, MvPolynomial.aeval_esymm_eq_multiset_esymm] at h
  rw [h]
  ring

private theorem mvPolynomialEqSum_7 (k : ℕ) :
    MvPolynomial.aeval (fun l : Fin N => (∏ i, (X - C (ε i))).coeff l) (mvPolynomialInProof_353 N k) =
      ∑ i, ε i ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolynomialInProof_353]
    | succ m =>
      rw [mvPolynomialInProof_353, polynomialIdentity_7 ε m]
      simp only [map_sub, map_mul, map_neg, map_natCast, map_sum, mvPolynomialEqUniv]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih (m - i) (by omega)]

private theorem finsuppEqInl (j : Fin N) :
    expBound ε j = ∑ n : Fin (N + 1), (((n : ℕ) + 1 : ℕ) : S) *
      (∏ i, (X - C (ε i))).coeff ((n : ℕ) + 1) * ε j ^ ((n : ℕ) + 1) := by
  have hd : (derivative (∏ i, (X - C (ε i)))).natDegree < N + 1 :=
    (natDegree_derivative_le _).trans_lt (by have := natDegreeLeN_5 ε; omega)
  rw [expBound, eval_eq_sum_range' hd, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_derivative]
  push_cast
  ring

private theorem mvPolynomialInProof_312 (E : ℕ) : MvPolynomialAevalCondition_6 E (mvPolynomialInProof_344 N E) := by
  intro S _ ε
  simp only [mvPolynomialInProof_344, map_sum, map_mul, map_prod, map_natCast, mvPolynomialEqCoeff_8,
    mvPolynomialEqSum_7, finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_const E, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end evaluation

section normLeEval
variable (N : ℕ)

private theorem mvPolynomialEqZero_9 (n : ℕ) : (n : MvPolynomial (Fin N) ℤ).totalDegree = 0 := by
  rw [← map_natCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin N) ℤ), MvPolynomial.totalDegree_C]

private theorem mvPolynomialLeOne_9 (j : ℕ) : (mvPolynomialInProof_230 N j).totalDegree ≤ 1 := by
  unfold mvPolynomialInProof_230
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · simp
  · simp

private theorem supportCoeffLeOne_4 (j : ℕ) : supportCoeff_2 (mvPolynomialInProof_230 N j) ≤ 1 := by
  unfold mvPolynomialInProof_230
  split_ifs
  · rw [MvPolynomial.X, supportCoeffLeNatAbs_2]
    rfl
  · rw [supportCoeffEqOne_3]
  · simp [supportCoeff_2]

private theorem mvPolynomialLeOne_7 (j : ℕ) : (mvPolynomialInProof_332 N j).totalDegree ≤ 1 := by
  unfold mvPolynomialInProof_332
  split_ifs
  · exact mvPolynomialLeOne_9 N _
  · simp

private theorem supportCoeffLeOne_3 (j : ℕ) : supportCoeff_2 (mvPolynomialInProof_332 N j) ≤ 1 := by
  unfold mvPolynomialInProof_332
  split_ifs
  · exact supportCoeffLeOne_4 N _
  · simp [supportCoeff_2]

private theorem mvPolynomialLeK (k : ℕ) : (mvPolynomialInProof_353 N k).totalDegree ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolynomialInProof_353, mvPolynomialEqZero_9]
    | succ m =>
      rw [mvPolynomialInProof_353]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_neg, mvPolynomialEqZero_9]
        have := mvPolynomialLeOne_7 N (m + 1)
        omega
      · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := mvPolynomialLeOne_7 N (i + 1)
        have h2 := ih (m - i) (by omega)
        omega

private theorem supportCoeffLeFactorial (k : ℕ) :
    supportCoeff_2 (mvPolynomialInProof_353 N k) ≤ (N + 1) * (k + 1).factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => simp [mvPolynomialInProof_353, supportCoeffEqN]
    | succ m =>
      have hsum : supportCoeff_2 (∑ i ∈ Finset.range m, mvPolynomialInProof_332 N (i + 1) * mvPolynomialInProof_353 N (m - i)) ≤
          m * ((N + 1) * (m + 1).factorial) := by
        refine (supportCoeffBound_4 _ _).trans ((Finset.sum_le_card_nsmul _ _
          ((N + 1) * (m + 1).factorial) fun i hi => ?_).trans (by simp))
        refine (supportCoeffBound_14 _ _).trans ?_
        calc supportCoeff_2 (mvPolynomialInProof_332 N (i + 1)) * supportCoeff_2 (mvPolynomialInProof_353 N (m - i))
            ≤ 1 * ((N + 1) * (m - i + 1).factorial) :=
              Nat.mul_le_mul (supportCoeffLeOne_3 N _) (ih _ (by omega))
          _ ≤ (N + 1) * (m + 1).factorial := by
              rw [one_mul]
              exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
      have hOneBound_24 :
          supportCoeff_2 (-((m + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolynomialInProof_332 N (m + 1)) ≤ m + 1 := by
        refine (supportCoeffBound_14 _ _).trans ?_
        rw [supportCoeffIdentity_2, supportCoeffEqN]
        simpa using Nat.mul_le_mul_left (m + 1) (supportCoeffLeOne_3 N (m + 1))
      rw [mvPolynomialInProof_353, sub_eq_add_neg]
      refine (supportCoeffBound_13 _ _).trans ?_
      rw [supportCoeffIdentity_2, Nat.factorial_succ (m + 1)]
      have hf := Nat.self_le_factorial (m + 1)
      generalize (m + 1).factorial = F at hf hsum ⊢
      nlinarith

private theorem mvPolynomialLeSupportCoeff {E : ℕ} (f : Fin E → Fin (N + 1)) :
    (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolynomialInProof_230 N (f t + 1)).totalDegree ≤ E ∧
      supportCoeff_2 (∏ t, (((f t : ℕ) + 1 : ℕ) : MvPolynomial (Fin N) ℤ) * mvPolynomialInProof_230 N (f t + 1)) ≤
        (N + 1) ^ E ∧ ∑ t, ((f t : ℕ) + 1) ≤ E * (N + 1) := by
  refine ⟨(MvPolynomial.totalDegree_finsetProd _ _).trans ?_,
    (supportCoeffLeCard _ _).trans ?_, (Finset.sum_le_card_nsmul _ _ (N + 1) fun t _ => ?_).trans ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ => ?_).trans (by simp)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [mvPolynomialEqZero_9, zero_add]
    exact mvPolynomialLeOne_9 N _
  · refine (Finset.prod_le_pow_card _ _ (N + 1) fun t _ => ?_).trans (by simp)
    refine (supportCoeffBound_14 _ _).trans ?_
    rw [supportCoeffEqN]
    have := (f t).isLt
    have := supportCoeffLeOne_4 N ((f t : ℕ) + 1)
    nlinarith
  · exact Nat.succ_le_of_lt (f t).isLt
  · simp

private theorem mvPolynomialLeAdd_2 (E : ℕ) :
    (mvPolynomialInProof_344 N E).totalDegree ≤ E + E * (N + 1) := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun f _ => ?_)
  obtain ⟨h1, -, h3⟩ := mvPolynomialLeSupportCoeff N f
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have := mvPolynomialLeK N (∑ t, ((f t : ℕ) + 1))
  omega

private theorem supportCoeffLeFactorial_2 (E : ℕ) :
    supportCoeff_2 (mvPolynomialInProof_344 N E) ≤
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) := by
  refine (supportCoeffBound_4 _ _).trans ((Finset.sum_le_card_nsmul _ _
    ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) fun f _ => ?_).trans (by simp))
  obtain ⟨-, h2, h3⟩ := mvPolynomialLeSupportCoeff N f
  refine (supportCoeffBound_14 _ _).trans (Nat.mul_le_mul h2 ?_)
  exact (supportCoeffLeFactorial N _).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.succ_le_succ h3)))

private theorem addLeFactorial_2 (N E : ℕ) :
    E + E * (N + 1) ≤ (N + E + 2) ^ 5 ∧
      (N + 1) ^ E * ((N + 1) ^ E * ((N + 1) * (E * (N + 1) + 1).factorial)) ≤
        2 ^ (N + E + 2) ^ 5 := by
  have hN : N + 1 ≤ N + E + 2 := by omega
  have hE : E + 1 ≤ N + E + 2 := by omega
  have hA : (N + 1) * E ≤ (N + E + 2) * (N + E + 2) := Nat.mul_le_mul hN (by omega)
  have hK : E * (N + 1) + 1 ≤ (N + E + 2) * (N + E + 2) := by nlinarith
  have hKInclusion : (E * (N + 1) + 1) * (E * (N + 1) + 1) ≤
      (N + E + 2) * (N + E + 2) * ((N + E + 2) * (N + E + 2)) := Nat.mul_le_mul hK hK
  generalize hc : N + E + 2 = c at hN hE hA hK hKInclusion ⊢
  have hc2Impl : 2 ≤ c := by omega
  have memComplSingletonIff_2 : 2 * 2 ≤ c * c := Nat.mul_le_mul hc2Impl hc2Impl
  have hcc : 2 * c ≤ c * c := Nat.mul_le_mul_right c hc2Impl
  have hLogIdentity_13 : 4 * (c * c) ≤ c * c * (c * c) := Nat.mul_le_mul_right (c * c) memComplSingletonIff_2
  have h4 : 2 * (c * c) + c ≤ c * c * (c * c) := by linarith
  have h5 : c * c * (c * c) * 2 ≤ c ^ 5 := by
    have : c ^ 5 = c * c * (c * c) * c := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hc2Impl
  refine ⟨by nlinarith, ?_⟩
  have h2 : ∀ n : ℕ, n ≤ 2 ^ n := fun n => Nat.lt_two_pow_self.le
  calc _ ≤ (2 ^ (N + 1)) ^ E * ((2 ^ (N + 1)) ^ E *
        (2 ^ (N + 1) * (2 ^ (E * (N + 1) + 1)) ^ (E * (N + 1) + 1))) := by
        gcongr
        · exact h2 _
        · exact h2 _
        · exact h2 _
        · exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (h2 _) _)
    _ = 2 ^ ((N + 1) * E + ((N + 1) * E +
        ((N + 1) + (E * (N + 1) + 1) * (E * (N + 1) + 1)))) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ c ^ 5 := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

private theorem powBoundInProof_488 (a b : ℕ) : (b + 2) ^ 5 ≤ arithmeticInProof a b := by
  unfold arithmeticInProof
  calc (b + 2) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by norm_num : 5 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))

private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) : G b ≤ G' b := by
  obtain ⟨⟨hmono, hcastInProof⟩, h9Impl⟩ := h
  have hle : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (hcastInProof x)
    unfold arithmeticInProof
    exact (by omega : x ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
  have hiterImpl := hmono.monotone_iterate_of_le_map (hle b)
  calc G b = G^[1] b := rfl
    _ ≤ G^[9] b := hiterImpl (by norm_num : 1 ≤ 9)
    _ ≤ G' b := h9Impl b

end normLeEval

theorem HeightResidueShortCoversData.powBoundHnorm : IntermediateFieldSubmoduleMatrixData MvPolynomialBoundedDegreeCondition_5 := by
  intro a G G' hS N E
  have hG : (N + E + 2) ^ 5 ≤ G' (N + E) :=
    (powBoundInProof_488 a (N + E)).trans ((hS.1.2 (N + E)).trans (hmonoLeTransLe hS (N + E)))
  obtain ⟨hdegImpl, hnorm⟩ := addLeFactorial_2 N E
  refine ⟨mvPolynomialInProof_344 N E, ⟨?_, ?_⟩, mvPolynomialInProof_312 E⟩
  · exact (mvPolynomialLeAdd_2 N E).trans (hdegImpl.trans hG)
  · exact (supportCoeffLeFactorial_2 N E).trans
      (hnorm.trans (Nat.pow_le_pow_right (by norm_num) hG))

end Arithmetic.V.GrowthSteps
