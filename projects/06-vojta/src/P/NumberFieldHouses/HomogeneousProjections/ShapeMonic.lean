import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.EffectiveCurveHeights.RangeNatDegree
import P.NumberFieldHouses.HomogeneousProjections.SubmoduleCastMul
import P.NumberFieldHouses.HomogeneousProjections.SubmoduleInProof3Add

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial

namespace PrimeCharPCondition_170

variable {K : Type} [Field K]

theorem gIdentity_53 (a N : ℕ) (G : K[X][X]) : mvPolynomialAeval_21 (mvPolynomialInProof_125 a N G) = G := by
  simp only [mvPolynomialAeval_21, mvPolynomialInProof_125, Polynomial.sum_def, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, one_pow, mul_one]
  conv_rhs => rw [G.as_sum_support_C_mul_X_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  conv_rhs => rw [(G.coeff i).as_sum_support_C_mul_X_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Polynomial.algebraMap_apply]

theorem derivativeEqMvPolynomial_9 (P : MvPolynomial (Fin 3) K) : derivative (mvPolynomialAeval_21 P) = mvPolynomialAeval_21 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_21]
  | add P Q hP hQ => simp only [mvPolynomialAeval_21, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_21, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X] <;> ring

theorem mvPolynomialIdentity_348 (P : MvPolynomial (Fin 3) K) : D.vandermondeGtDet (mvPolynomialAeval_21 P) = mvPolynomialAeval_21 (MvPolynomial.pderiv 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvPolynomialAeval_21, Polynomial.algebraMap_apply, D.derivativeIdentity_2]
  | add P Q hP hQ => simp only [mvPolynomialAeval_21, map_add, D.addIdentity_97] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvPolynomialAeval_21, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simp [MvPolynomial.pderiv_X, D.mulEqDerivative_2, hP]; ring
    · simp [MvPolynomial.pderiv_X, D.mulIdentity_476, hP]; ring
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP

theorem supportIdentity_45 (P : MvPolynomial (Fin 3) K) :
    mvPolynomialAeval_21 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 0) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvPolynomialAeval_21, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem submoduleInProof_608 {a N d e : ℕ} (hN : 1 ≤ N) {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (subMembership_5 a N) d) (hd : d = 2 * N * e) : D.submoduleInProof_3 a e (mvPolynomialAeval_21 P) := by
  rw [D.addLeN]
  intro i j hij
  rw [supportIdentity_45, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hw
        rw [show subMembership_5 a N 0 = 2 * N from rfl, show subMembership_5 a N 1 = 2 * N * a from rfl, show subMembership_5 a N 2 = 1 from rfl,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hd] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have key : 2 * N * (m 0 + a * m 1) ≤ 2 * N * e := by rw [← hw]; nlinarith [Nat.zero_le (m 2)]
        exact_mod_cast Nat.le_of_mul_le_mul_left key (by omega)
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hm0; exact (hm0 (by simp)).elim

theorem normLeMul_18 {a N : ℕ} {G : K[X][X]} (hm : G.Monic) (hdegImpl : G.natDegree = N) (hN : 1 ≤ N)
    (hw : D.submoduleInProof_3 a (a * N) G) : (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))).natDegree ≤ a * N * (N - 1) := by
  have hw' : D.submoduleInProof_3 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : D.submoduleInProof_3 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (D.submoduleMono_3 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  have h1 := D.submoduleCastMul K a N (a * (N - 1)) G (derivative G) hm hdegImpl hw' hd N le_rfl
  rw [Nat.sub_self] at h1
  have hnorm : Algebra.norm K[X] (AdjoinRoot.mk G (derivative G)) = C ((-1) ^ G.natDegree) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hm).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det (AdjoinRoot.powerBasis' hm).basis, Matrix.det_eq_sign_charpoly_coeff]
    simp
  rw [hnorm]
  calc _ ≤ _ := natDegree_C_mul_le _ _
    _ ≤ N * (a * (N - 1)) := h1
    _ = a * N * (N - 1) := by ring

end PrimeCharPCondition_170

theorem shapeMonic : PrimeCharPCondition_170 := by
  intro p _ K _ _ a N l G C0 hD hirr hC
  have hm := hD.shape.monic
  have hdegImpl := hD.shape.deg
  have hN := hD.N2
  have hw : D.submoduleInProof_3 a (a * N) G := by
    intro i hi
    have hiN : i ≤ N := hdegImpl ▸ le_natDegree_of_ne_zero hi
    have h : (G.coeff i).natDegree + a * i ≤ a * N :=
      calc (G.coeff i).natDegree + a * i ≤ a * (N - i) + a * i := Nat.add_le_add_right (hD.shape.wt i) _
        _ = a * N := by rw [← mul_add, Nat.sub_add_cancel hiN]
    exact_mod_cast h
  have h1 : mvPolynomialAeval_21 (MvPolynomial.pderiv 1 (mvPolynomialInProof_125 a N G)) = derivative G := by
    rw [← PrimeCharPCondition_170.derivativeEqMvPolynomial_9, PrimeCharPCondition_170.gIdentity_53]
  have h0 : mvPolynomialAeval_21 (MvPolynomial.pderiv 0 (mvPolynomialInProof_125 a N G)) = D.vandermondeGtDet G := by
    rw [← PrimeCharPCondition_170.mvPolynomialIdentity_348, PrimeCharPCondition_170.gIdentity_53]
  have h2 := PrimeCharPCondition_170.gIdentity_53 a N G
  have hX1 : mvPolynomialAeval_21 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [mvPolynomialAeval_21]
  have hClosedBallMembership : mvPolynomialAeval_21 (MvPolynomial.X 0 : MvPolynomial (Fin 3) K) = C X := by simp [mvPolynomialAeval_21]
  refine ⟨D.rangeNatDegree_7 G hm, ?_⟩
  refine ⟨hD.a1, hN, hm, hdegImpl, hw, hirr, rfl, hD.ne, PrimeCharPCondition_170.normLeMul_18 hm hdegImpl (by omega) hw,
    D.submoduleInProof_498 D.submoduleMono_3 D.submoduleCastMul hm hdegImpl (by omega) hw,
    D.gDvdNorm G hm, ?_, ?_, ?_, ?_⟩
  · have := PrimeCharPCondition_170.submoduleInProof_608 (e := p * a * N) (by omega) hC.hom (by ring)
    exact_mod_cast this
  · rw [PrimeCharPCondition_170.derivativeEqMvPolynomial_9, hC.modularFormDiscriminant_2 1]
    simp only [mvPolynomialAeval_21] at h1 h2 hX1 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, hX1]
  · rw [PrimeCharPCondition_170.mvPolynomialIdentity_348, hC.modularFormDiscriminant_2 0]
    simp only [mvPolynomialAeval_21] at h0 h2 hClosedBallMembership ⊢
    simp only [map_sub, map_mul, map_pow, h0, h2, hClosedBallMembership, D.evalEqSuccAbove]
  · refine ⟨(l : K[X][X]), -1, fun h hΔ hn => hD.R h hΔ ?_⟩
    rwa [neg_one_mul, ← sub_eq_add_neg] at hn

end Arithmetic.IntegralPoints
