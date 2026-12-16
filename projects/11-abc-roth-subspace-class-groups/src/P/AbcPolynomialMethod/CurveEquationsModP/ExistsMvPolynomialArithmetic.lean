import P.AbcPolynomialMethod.CurveEquationsModP.ArithmeticSubring
import P.AbcPolynomialMethod.CurveEquationsModP.IsWeightedHomogeneousZeroPowerBasis
import P.AbcPolynomialMethod.CurveEquationsModP.ArithmeticDeductionConditionMul
import P.AbcPolynomialMethod.CurveEquationsModP.LeftMulMatrixLeMul

noncomputable section
namespace ExplicitBounds.CurvesImpl
open Polynomial

variable {K : Type} [Field K]

theorem coeffEqDerivative_5 (u : K[X][X]) (i : ℕ) : (sumMonomial u).coeff i = derivative (u.coeff i) := by
  simp only [sumMonomial, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem sumMonomialIdentity_2 (u v : K[X][X]) : sumMonomial (u + v) = sumMonomial u + sumMonomial v := by
  ext1 i; simp [coeffEqDerivative_5]

private theorem derivativeIdentity_12 (c : K[X]) : sumMonomial (C c) = C (derivative c) := by
  ext1 i; rw [coeffEqDerivative_5, coeff_C, coeff_C]; split_ifs <;> simp

private theorem sumMonomialIdentity_7 (u : K[X][X]) : sumMonomial (u * X) = sumMonomial u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeffEqDerivative_5]

private theorem sumMonomialIdentity_5 (u : K[X][X]) (c : K[X]) :
    sumMonomial (u * C c) = sumMonomial u * C c + u * C (derivative c) := by
  ext1 i; simp [coeffEqDerivative_5, coeff_mul_C, derivative_mul]

private theorem derivativeEqMvPolynomial_7 (F : Arithmetic.D.subringInProof_4 K) :
    derivative (mvPolynomialAeval_11 F) = mvPolynomialAeval_11 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_11]
  | add P Q hP hQ => simp only [mvPolynomialAeval_11, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_11, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem derivativeEqMvPolynomial_6 (P : MvPolynomial (Fin 3) K) :
    derivative (mvPolynomialAeval_15 P) = mvPolynomialAeval_15 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_15]
  | add P Q hP hQ => simp only [mvPolynomialAeval_15, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_15, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem sumMonomialEqMvPolynomial (P : MvPolynomial (Fin 3) K) :
    sumMonomial (mvPolynomialAeval_15 P) = mvPolynomialAeval_15 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_15, Polynomial.algebraMap_apply, derivativeIdentity_12]
  | add P Q hP hQ => simp only [mvPolynomialAeval_15, map_add, sumMonomialIdentity_2] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_15, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, sumMonomialIdentity_7, hP]; ring
    · simp [MvPolynomial.pderiv_X, sumMonomialIdentity_5, hP]; ring

theorem arithmeticEqMvPolynomial_2 (i : Fin 2) (G : (Arithmetic.D.subringInProof_4 K)[X]) (n : ℕ) : (Arithmetic.D.natDegreeBound i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [Arithmetic.D.natDegreeBound, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem derivativeIdentity_55 (G : (Arithmetic.D.subringInProof_4 K)[X]) :
    derivative (mvPolynomialPolynomial_5 G) = mvPolynomialPolynomial_5 (derivative G) := by
  simp only [mvPolynomialPolynomial_5, derivative_map]

private theorem arithmeticEqSumMonomial (G : (Arithmetic.D.subringInProof_4 K)[X]) :
    mvPolynomialPolynomial_5 (Arithmetic.D.natDegreeBound 1 G) = sumMonomial (mvPolynomialPolynomial_5 G) := by
  ext1 n
  rw [coeffEqOptionEquivLeft, coeffEqDerivative_5, coeffEqOptionEquivLeft, arithmeticEqMvPolynomial_2,
    derivativeEqMvPolynomial_7]

private theorem derivativeEqCoeff_2 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem mvPolynomialEqArithmetic {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]} (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) :
    C (MvPolynomial.X 0) * Arithmetic.D.natDegreeBound 0 G + C (MvPolynomial.X 1) * Arithmetic.D.natDegreeBound 1 G +
      C (a : Arithmetic.D.subringInProof_4 K) * (X * derivative G) = C ((a * N : ℕ) : Arithmetic.D.subringInProof_4 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, arithmeticEqMvPolynomial_2, derivativeEqCoeff_2]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : Arithmetic.D.subringInProof_4 K) + (a : Arithmetic.D.subringInProof_4 K) * n = ((a * N : ℕ) :
        Arithmetic.D.subringInProof_4 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem arithmeticEqMul {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) :
    mvPolynomialPolynomial_5 (Arithmetic.D.natDegreeBound 0 G) + C X * sumMonomial (mvPolynomialPolynomial_5 G) +
      C (a : K[X]) * (X * derivative (mvPolynomialPolynomial_5 G)) =
      C ((a * N : ℕ) : K[X]) * mvPolynomialPolynomial_5 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (mvPolynomialEqArithmetic hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← arithmeticEqSumMonomial]
  simpa [mvPolynomialPolynomial_5] using e

private theorem mvPolynomialIdentity_95 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvPolynomialInProof_161 G) = mvPolynomialInProof_161 (G.map (MvPolynomial.map f)) := by
  simp only [mvPolynomialInProof_161, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem mvPolynomialIdentity_478 (G : (Arithmetic.D.subringInProof_4 K)[X]) :
    mvPolynomialAeval_15 (mvPolynomialInProof_161 G) = mvPolynomialPolynomial_5 G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [mvPolynomialPolynomial_5, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem addLeN_7 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    ArithmeticDeductionCondition a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem natDegreeInProof_28 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : ArithmeticDeductionCondition a n u) (c : K[X]) :
    ArithmeticDeductionCondition a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using ArithmeticDeductionCondition.aevalIff (K := K) (a := a) _
  · exact (ArithmeticDeductionCondition.submoduleIff_21 hc).mpr hu

private theorem sumMembership_76 {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, ArithmeticDeductionCondition a n (f i)) : ArithmeticDeductionCondition a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (ArithmeticDeductionCondition a n) (fun _ _ => ArithmeticDeductionCondition.add) (ArithmeticDeductionCondition.aevalIff n) hf

private theorem succPowSucc_12 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : ArithmeticDeductionCondition a n u) (k : ℕ) :
    ArithmeticDeductionCondition a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using ArithmeticDeductionCondition.sizeLePow_6 (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem mulAddSubAddCancel {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) : ArithmeticDeductionCondition a (a * N) (mvPolynomialPolynomial_5 G) := by
  intro i hi
  rw [coeffEqOptionEquivLeft] at hi ⊢
  by_cases hiN : i ≤ N
  · have h1 := natDegreeLeD_12 (hG.hom i hiN)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
    have h3 : ((mvPolynomialAeval_11 (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [mvPolynomialAeval_11])).elim

private theorem supportIdentity_37 (P : MvPolynomial (Fin 3) K) :
    mvPolynomialAeval_15 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvPolynomialAeval_15, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem supportIdentityFinsetSumCoeff {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (explicitBoundsCurves_5 a) e) : ArithmeticDeductionCondition a e (mvPolynomialAeval_15 P) := by
  rw [addLeN_7]
  intro i j hij
  rw [supportIdentity_37, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, explicitBoundsCurves_5]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def rangeNatDegree_7 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem gDvdNorm (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      rangeNatDegree_7 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have hCLeH_2 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have hdegImpl : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, hdegImpl, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at hCLeH_2
  have hb : AdjoinRoot.mk G (rangeNatDegree_7 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [rangeNatDegree_7, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * hCLeH_2

private theorem hwDerivative {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (hdegImpl : G.natDegree = N) (hN : 1 ≤ N) (hw : ArithmeticDeductionCondition a (a * N) G) :
    ArithmeticDeductionCondition a (a * (N - 1) * (N - 1)) (rangeNatDegree_7 G hG) := by
  have hw' : ArithmeticDeductionCondition a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : ArithmeticDeductionCondition a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.sizeLePow_3 using 1; push_cast [Nat.cast_sub hN]; ring
  refine sumMembership_76 _ _ fun k hk => ?_
  rw [Finset.mem_range, hdegImpl] at hk
  refine ArithmeticDeductionCondition.mono ?_ (natDegreeInProof_28 (succPowSucc_12 hd k) _)
  have h1 := leftMulMatrixLeMul hG hdegImpl hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem subringIsHomogeneous_2 (n : ℕ) :
    ((n : Arithmetic.D.subringInProof_4 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivativeCoeff_2 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (subringIsHomogeneous_2 (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem laurentSeriesEqZero {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]} (hG : Arithmetic.D.SubfieldWittVectorCondition a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem arithmeticEqMvPolynomial_3 (G : (Arithmetic.D.subringInProof_4 K)[X]) (α β : K) (lam : Arithmetic.D.subringInProof_4 K) (i : ℕ) :
    (Arithmetic.D.mvPolynomialLam G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : Arithmetic.D.subringInProof_4 K) + 1)) := by
  simp [Arithmetic.D.mvPolynomialLam, arithmeticEqMvPolynomial_2, coeff_derivative]

private theorem arithmeticEqZero_8 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) (α β : K) (lam : Arithmetic.D.subringInProof_4 K) {i : ℕ} (hi : N ≤ i) :
    (Arithmetic.D.mvPolynomialLam G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [arithmeticEqMvPolynomial_3, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem arithmeticLam {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) (ha : 1 ≤ a) (α β : K) {lam : Arithmetic.D.subringInProof_4 K}
    (hlam : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((Arithmetic.D.mvPolynomialLam G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have e3Impl : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 e3Impl
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have t3Impl := hlam.mul ((hG.hom (i + 1) hi).mul
      (subringIsHomogeneous_2 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at t3Impl
    rw [arithmeticEqMvPolynomial_3]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at t3Impl
    exact (t1.add t2).add t3Impl
  · rw [arithmeticEqZero_8 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem arithmeticEqZero_9 {a N : ℕ} {G : (Arithmetic.D.subringInProof_4 K)[X]}
    (hG : Arithmetic.D.SubfieldWittVectorCondition a N G) (ha : 1 ≤ a) (α β : K) (lam : Arithmetic.D.subringInProof_4 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (Arithmetic.D.mvPolynomialLam G α β lam).coeff i = 0 := by
  refine arithmeticEqZero_8 hG α β lam (not_lt.mp fun h => ?_)
  have e3Impl : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at e3Impl
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem arithmeticIdentity_15 (G : (Arithmetic.D.subringInProof_4 K)[X]) (α β : K)
    (lam : Arithmetic.D.subringInProof_4 K) :
    mvPolynomialPolynomial_5 (Arithmetic.D.mvPolynomialLam G α β lam) = C (C α) * mvPolynomialPolynomial_5 (Arithmetic.D.natDegreeBound 0 G) +
      C (C β) * sumMonomial (mvPolynomialPolynomial_5 G) +
        C (mvPolynomialAeval_11 lam) * derivative (mvPolynomialPolynomial_5 G) := by
  rw [← arithmeticEqSumMonomial, derivativeIdentity_55]
  simp [Arithmetic.D.mvPolynomialLam, mvPolynomialPolynomial_5, mvPolynomialAeval_11, Polynomial.map_add, Polynomial.map_mul]

theorem existsMvPolynomialArithmetic {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {EvalBallCondition : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : RedAlgebraMapTagRedData p K a N EvalBallCondition C0) :
    ∃ b : K[X][X], OneLeTwoLeMonicAdjoinRootData p a N (mvPolynomialPolynomial_5 (EvalBallCondition.map (MvPolynomial.map wittVector_23))) b
      (mvPolynomialAeval_15 C0)
      (mvPolynomialAeval_11 (Arithmetic.D.finrankBound (EvalBallCondition.map (MvPolynomial.map wittVector_23))
        (derivative (EvalBallCondition.map (MvPolynomial.map wittVector_23))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.lamArithmetic
  set G := EvalBallCondition.map (MvPolynomial.map wittVector_23) with hGdef
  have hF := hd.wittVector_56
  have hm := monicInProof_16 hF
  have hdegImpl := natDegreeEqN_3 hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := finrankBoundIsHomogeneous_2 hF (derivativeCoeff_2 hF)
    fun i hi => laurentSeriesEqZero hF hi
  have hΦ := finrankBoundIsHomogeneous_2 hF
    (arithmeticLam hF ha α β hd.lamIsHomogeneous)
    fun i hi => arithmeticEqZero_9 hF ha α β lam hi
  have hnorm : mvPolynomialAeval_11 (Arithmetic.D.finrankBound G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (mvPolynomialPolynomial_5 G) (derivative (mvPolynomialPolynomial_5 G))) := by
    rw [derivativeIdentity_55]
    exact normIdentity_4 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have hTotalDegreeLePow_2 : (mvPolynomialAeval_11 (Arithmetic.D.finrankBound G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [natDegreeEqD_2 hD hL.mvPolynomialEval_24]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨rangeNatDegree_7 _ hm, ha, hN2, hm, hdegImpl, mulAddSubAddCancel hF,
    irreducibleInProof_4 hF hd.irreducible, hnorm, hTotalDegreeLePow_2,
    hwDerivative hm hdegImpl (by omega) (mulAddSubAddCancel hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact gDvdNorm _ hm
  · convert supportIdentityFinsetSumCoeff hL.isWeightedHomogeneousElimInr using 1; push_cast; ring
  · have h1 : mvPolynomialAeval_15 (MvPolynomial.pderiv 1 (mvPolynomialInProof_161 G)) =
        derivative (mvPolynomialPolynomial_5 G) := by
      rw [← derivativeEqMvPolynomial_6, mvPolynomialIdentity_478]
    have h2 := mvPolynomialIdentity_478 G
    have h3 : mvPolynomialAeval_15 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [mvPolynomialAeval_15]
    rw [derivativeEqMvPolynomial_6, hL.hMvPolynomialIdentity_2 1, mvPolynomialIdentity_95, ← hGdef]
    simp only [mvPolynomialAeval_15] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : mvPolynomialAeval_15 (MvPolynomial.pderiv 2 (mvPolynomialInProof_161 G)) =
        sumMonomial (mvPolynomialPolynomial_5 G) := by
      rw [← sumMonomialEqMvPolynomial, mvPolynomialIdentity_478]
    have h2 := mvPolynomialIdentity_478 G
    have h3 : mvPolynomialAeval_15 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [mvPolynomialAeval_15]
    rw [sumMonomialEqMvPolynomial, hL.hMvPolynomialIdentity_2 2, mvPolynomialIdentity_95, ← hGdef]
    simp only [mvPolynomialAeval_15] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, explicitBoundsCurves_10]
  · refine ⟨C (mvPolynomialAeval_11 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ latticeInProof_18 => ?_⟩
    have key : AdjoinRoot.mk (mvPolynomialPolynomial_5 G)
        ((C (mvPolynomialAeval_11 lam) - C (C ((a : K) * α)) * X) * derivative (mvPolynomialPolynomial_5 G) +
          C (C β - C α * X) * sumMonomial (mvPolynomialPolynomial_5 G)) =
        AdjoinRoot.mk (mvPolynomialPolynomial_5 G) (mvPolynomialPolynomial_5 (Arithmetic.D.mvPolynomialLam G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := arithmeticEqMul hF
      rw [arithmeticIdentity_15]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : mvPolynomialAeval_11 (Arithmetic.D.finrankBound G (Arithmetic.D.mvPolynomialLam G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (mvPolynomialPolynomial_5 G)
          (mvPolynomialPolynomial_5 (Arithmetic.D.mvPolynomialLam G α β lam))) :=
      normIdentity_4 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at latticeInProof_18
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at hTotalDegreeLePow_2
      omega
    have := hd.hHDvdFinrankBound (arithmeticSubring h.natDegree h) (arithmeticSubringDvdD hD hΔ)
      (arithmeticSubringDvdD hΦ latticeInProof_18)
    rwa [arithmeticSubringEqNatDegree h0] at this

end ExplicitBounds.CurvesImpl
