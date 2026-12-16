import P.NumberFieldHouses.EffectiveCurveHeights.NormIdentity
import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialFractionRing
import P.NumberFieldHouses.EffectiveCurveHeights.PowerBasisAdjoinRoot

noncomputable section
namespace Arithmetic.D
open Polynomial

variable {K : Type} [Field K]

theorem coeffEqDerivative (u : K[X][X]) (i : ℕ) : (vandermondeGtDet u).coeff i = derivative (u.coeff i) := by
  simp only [vandermondeGtDet, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem addIdentity_97 (u v : K[X][X]) : vandermondeGtDet (u + v) = vandermondeGtDet u + vandermondeGtDet v := by
  ext1 i; simp [coeffEqDerivative]

theorem derivativeIdentity_2 (c : K[X]) : vandermondeGtDet (C c) = C (derivative c) := by
  ext1 i; rw [coeffEqDerivative, coeff_C, coeff_C]; split_ifs <;> simp

theorem mulIdentity_476 (u : K[X][X]) : vandermondeGtDet (u * X) = vandermondeGtDet u * X := by
  ext1 i; rcases i with _ | i <;> simp [coeffEqDerivative]

theorem mulEqDerivative_2 (u : K[X][X]) (c : K[X]) : vandermondeGtDet (u * C c) = vandermondeGtDet u * C c + u * C (derivative c) := by
  ext1 i; simp [coeffEqDerivative, coeff_mul_C, derivative_mul]

theorem derivativeEqMvPolynomial_3 (F : subringInProof_4 K) : derivative (mvPolynomialAeval_8 F) = mvPolynomialAeval_8 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_8]
  | add P Q hP hQ => simp only [mvPolynomialAeval_8, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_8, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem derivativeEqMvPolynomial_4 (P : MvPolynomial (Fin 3) K) : derivative (mvPolynomialAeval_18 P) = mvPolynomialAeval_18 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_18]
  | add P Q hP hQ => simp only [mvPolynomialAeval_18, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_18, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem mvPolynomialIdentity_331 (P : MvPolynomial (Fin 3) K) : vandermondeGtDet (mvPolynomialAeval_18 P) = mvPolynomialAeval_18 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_18, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, derivativeIdentity_2]
  | add P Q hP hQ => simp only [mvPolynomialAeval_18, map_add, addIdentity_97] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_18, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, mulIdentity_476, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, mulEqDerivative_2, hP]; ring

theorem coeffEqMvPolynomial_2 (i : Fin 2) (G : (subringInProof_4 K)[X]) (n : ℕ) : (natDegreeBound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [natDegreeBound, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem derivativeIdentity_45 (G : (subringInProof_4 K)[X]) : derivative (aevalNeZero G) = aevalNeZero (derivative G) := by
  simp only [aevalNeZero, derivative_map]

theorem coeffIdentityEq (G : (subringInProof_4 K)[X]) : aevalNeZero (natDegreeBound 1 G) = vandermondeGtDet (aevalNeZero G) := by
  ext1 n; rw [coeffIdentity_33, coeffEqDerivative, coeffIdentity_33, coeffEqMvPolynomial_2, derivativeEqMvPolynomial_3]

theorem derivativeEqCoeff_2 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem mvPolynomialEqSubring_4 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    C (MvPolynomial.X 0) * natDegreeBound 0 G + C (MvPolynomial.X 1) * natDegreeBound 1 G + C (a : subringInProof_4 K) * (X * derivative G) =
      C ((a * N : ℕ) : subringInProof_4 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, coeffEqMvPolynomial_2, derivativeEqCoeff_2]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : subringInProof_4 K) + (a : subringInProof_4 K) * n = ((a * N : ℕ) : subringInProof_4 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem derivativeEqMul_6 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) :
    aevalNeZero (natDegreeBound 0 G) + C X * vandermondeGtDet (aevalNeZero G) + C (a : K[X]) * (X * derivative (aevalNeZero G)) =
      C ((a * N : ℕ) : K[X]) * aevalNeZero G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (mvPolynomialEqSubring_4 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← coeffIdentityEq]
  simpa [aevalNeZero] using e

private theorem mvPolynomialIdentity_171 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvPolynomialInProof_175 G) = mvPolynomialInProof_175 (G.map (MvPolynomial.map f)) := by
  simp only [mvPolynomialInProof_175, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem polynomialMvPolynomialEq (G : (subringInProof_4 K)[X]) : mvPolynomialAeval_18 (mvPolynomialInProof_175 G) = aevalNeZero G := by
  rw [mvPolynomialAeval_18, mvPolynomialInProof_175, aevalNeZero, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem valueEqZero_103 (a : ℕ) (n : ℤ) : submoduleInProof_3 a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem singleEqInr (a : ℕ) : submoduleInProof_3 a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem addLeN {a : ℕ} {n : ℤ} {u : K[X][X]} :
    submoduleInProof_3 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem submoduleNatDegree_2 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (c : K[X]) : submoduleInProof_3 a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem inlIdentity_9 (h0 : MvPolynomialCondition_3) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, submoduleInProof_3 a n (f i)) : submoduleInProof_3 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (submoduleInProof_3 a n) (fun u v hu hvImpl => ((h0 K a).2.1 n u v hu hvImpl).1) (valueEqZero_103 a n) hf

theorem submoduleInProof_224 (h0 : MvPolynomialCondition_3) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : submoduleInProof_3 a n u) (k : ℕ) : submoduleInProof_3 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using singleEqInr (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem submoduleInProof_528 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) : submoduleInProof_3 a (a * N) (aevalNeZero G) := by
  intro i hi
  rw [coeffIdentity_33] at hi ⊢
  by_cases hiN : i ≤ N
  · have h1 := natDegreeLeD_6 (hG.hom i hiN)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
    have h3 : ((mvPolynomialAeval_8 (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [mvPolynomialAeval_8])).elim

theorem supportIdentity_55 (P : MvPolynomial (Fin 3) K) :
    mvPolynomialAeval_18 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvPolynomialAeval_18, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem submoduleInProof_619 {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (submoduleExpSym a) e) :
    submoduleInProof_3 a e (mvPolynomialAeval_18 P) := by
  rw [addLeN]
  intro i j hij
  rw [supportIdentity_55, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, submoduleExpSym] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def rangeNatDegree_7 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem gDvdNorm (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - rangeNatDegree_7 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have hCLeH_2 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have hdegImpl : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, hdegImpl, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at hCLeH_2
  have hb : AdjoinRoot.mk G (rangeNatDegree_7 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [rangeNatDegree_7, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * hCLeH_2

theorem submoduleInProof_498 (h0 : MvPolynomialCondition_3) (h0Impl : MonicNatDegreeCondition_11) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (hdegImpl : G.natDegree = N)
    (hN : 1 ≤ N) (hw : submoduleInProof_3 a (a * N) G) : submoduleInProof_3 a (a * (N - 1) * (N - 1)) (rangeNatDegree_7 G hG) := by
  have hw' : submoduleInProof_3 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : submoduleInProof_3 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine inlIdentity_9 h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, hdegImpl] at hk
  have hc := submoduleNatDegree_2 (submoduleInProof_224 h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := h0Impl K a N (a * (N - 1)) G (derivative G) hG hdegImpl hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem subringIsHomogeneous_2 (n : ℕ) : ((n : subringInProof_4 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem derivativeCoeff_2 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (subringIsHomogeneous_2 (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem laurentSeriesEqZero {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem lamEqMvPolynomial (G : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K) (i : ℕ) :
    (mvPolynomialLam G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : subringInProof_4 K) + 1)) := by
  simp [mvPolynomialLam, coeffEqMvPolynomial_2, coeff_derivative]

theorem lamEqZero_6 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (α β : K) (lam : subringInProof_4 K) {i : ℕ}
    (hi : N ≤ i) : (mvPolynomialLam G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [lamEqMvPolynomial, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem lamCoeff_3 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (ha : 1 ≤ a) (α β : K)
    {lam : subringInProof_4 K} (hlam : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((mvPolynomialLam G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have e3Impl : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 e3Impl
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have t3Impl := hlam.mul ((hG.hom (i + 1) hi).mul (subringIsHomogeneous_2 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at t3Impl
    rw [lamEqMvPolynomial]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at t3Impl
    exact (t1.add t2).add t3Impl
  · rw [lamEqZero_6 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem lamEqZero_5 {a N : ℕ} {G : (subringInProof_4 K)[X]} (hG : SubfieldWittVectorCondition a N G) (ha : 1 ≤ a) (α β : K) (lam : subringInProof_4 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (mvPolynomialLam G α β lam).coeff i = 0 := by
  refine lamEqZero_6 hG α β lam (not_lt.mp fun h => ?_)
  have e3Impl : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at e3Impl
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem lamIdentity_105 (G : (subringInProof_4 K)[X]) (α β : K) (lam : subringInProof_4 K) :
    aevalNeZero (mvPolynomialLam G α β lam) = C (C α) * aevalNeZero (natDegreeBound 0 G) + C (C β) * vandermondeGtDet (aevalNeZero G) + C (mvPolynomialAeval_8 lam) * derivative (aevalNeZero G) := by
  rw [← coeffIdentityEq, derivativeIdentity_45]
  simp [mvPolynomialLam, aevalNeZero, mvPolynomialAeval_8, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem lamData_2 (h0 : MvPolynomialCondition_3) (h0Impl : MonicNatDegreeCondition_11)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (subringInProof_4 K)[X]}, SubfieldWittVectorCondition a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (finrankBound G H).IsHomogeneous (N * w)) : PrimeIsAlgClosedCondition_10 := by
  intro p _ K _ _ _ a N EvalBallCondition C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := monicInProof_9 hF
  have hdegImpl := natDegreeEqN hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (derivativeCoeff_2 hF) (fun i hi => laurentSeriesEqZero hF hi)
  have hΦ := hres hF (lamCoeff_3 hF ha α β hd.hlam) (fun i hi => lamEqZero_5 hF ha α β lam hi)
  have hnorm : mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))
        (derivative (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))) := by
    rw [derivativeIdentity_45]; exact normIdentity_4 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have hTotalDegreeLePow_2 : (mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))))).natDegree =
      a * N * (N - 1) := by
    rw [natDegreeEqD_3 hD hL.hMvPolynomialNeZero]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨rangeNatDegree_7 _ hm, ?_⟩
  refine ⟨ha, hN2, hm, hdegImpl, submoduleInProof_528 hF, irreducibleInProof hF hd.vanishingIdealEqIdeal, hnorm, hTotalDegreeLePow_2,
    submoduleInProof_498 h0 h0Impl hm hdegImpl (by omega) (submoduleInProof_528 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact gDvdNorm _ hm
  · have := submoduleInProof_619 hL.hom
    convert this using 1; push_cast; ring
  · have h1 : mvPolynomialAeval_18 (MvPolynomial.pderiv 1 (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) =
        derivative (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) := by rw [← derivativeEqMvPolynomial_4, polynomialMvPolynomialEq]
    have h2 := polynomialMvPolynomialEq (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))
    have h3 : mvPolynomialAeval_18 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [mvPolynomialAeval_18]
    rw [derivativeEqMvPolynomial_4, hL.modularFormDiscriminant_2 1, mvPolynomialIdentity_171]
    simp only [mvPolynomialAeval_18] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : mvPolynomialAeval_18 (MvPolynomial.pderiv 2 (mvPolynomialInProof_175 (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) =
        vandermondeGtDet (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) := by rw [← mvPolynomialIdentity_331, polynomialMvPolynomialEq]
    have h2 := polynomialMvPolynomialEq (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))
    have h3 : mvPolynomialAeval_18 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [mvPolynomialAeval_18]
    rw [mvPolynomialIdentity_331, hL.modularFormDiscriminant_2 2, mvPolynomialIdentity_171]
    simp only [mvPolynomialAeval_18] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, evalEqSuccAbove]
  · refine ⟨C (mvPolynomialAeval_8 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ latticeInProof_18 => ?_⟩
    have key : AdjoinRoot.mk (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))
        ((C (mvPolynomialAeval_8 lam) - C (C ((a : K) * α)) * X) * derivative (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) +
          C (C β - C α * X) * vandermondeGtDet (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) =
        AdjoinRoot.mk (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal))) (aevalNeZero (mvPolynomialLam (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := derivativeEqMul_6 hF
      rw [lamIdentity_105]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (mvPolynomialLam (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (aevalNeZero (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))
          (aevalNeZero (mvPolynomialLam (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) α β lam))) :=
      normIdentity_4 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at latticeInProof_18
    have hD0 : mvPolynomialAeval_8 (finrankBound (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)) (derivative (EvalBallCondition.map (MvPolynomial.map isReducedIdeal)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at hTotalDegreeLePow_2; omega
    have h0Impl : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (isHomogeneousInProof h.natDegree h) (isHomogeneousDvdD hD hΔ) (isHomogeneousDvdD hΦ latticeInProof_18)
    rwa [isHomogeneousEqNatDegree h0Impl] at this

theorem lamDataH0 (h0 : MvPolynomialCondition_3) (h0Impl : MonicNatDegreeCondition_11) : PrimeIsAlgClosedCondition_10 :=
  lamData_2 h0 h0Impl fun hG hH hHImpl => finrankBoundIsHomogeneous hG hH hHImpl

end Arithmetic.D
