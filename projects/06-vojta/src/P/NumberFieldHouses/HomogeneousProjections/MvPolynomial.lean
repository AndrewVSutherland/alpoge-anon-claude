import P.NumberFieldHouses.HomogeneousProjections.IsWeightedHomogeneousLead
import P.NumberFieldHouses.HomogeneousProjections.HdiffHideal

noncomputable section
namespace Arithmetic.IntegralPoints
open Polynomial
open D (MatrixDetCondition isWeightedHomogeneous_6)

namespace RangeBoundTopCondition_2
variable {K : Type} [Field K]

def mvPolynomialInProof_295 (K : Type) [Field K] (N : ℕ) : MvPolynomial (Fin 2) K →ₐ[K] MatrixDetCondition K :=
  MvPolynomial.aeval ![MvPolynomial.X (0, 0), MvPolynomial.X (2, 0) ^ (2 * N)]

theorem mvPolynomialEqSupport_26 (N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    mvPolynomialInProof_295 K N (f.homogenize n) = ∑ j ∈ f.support, MvPolynomial.C (f.coeff j) * MvPolynomial.X (0, 0) ^ j *
      MvPolynomial.X (2, 0) ^ (2 * N * (n - j)) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow, homogenize_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [homogenize_C_mul, homogenize_X_pow ((le_natDegree_of_mem_supp j hj).trans hf)]
  simp [mvPolynomialInProof_295, pow_mul, mul_assoc]

theorem mulEqMvPolynomial_3 (a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    hom a N (2 * N * n) (C f) = mvPolynomialInProof_295 K N (f.homogenize n) := by
  rw [mvPolynomialEqSupport_26 N hf, hom, sum_C_index (sum_zero_index _), sum_def]
  simp [Nat.mul_sub]

theorem mvPolynomialHomogenize (p a N : ℕ) {n : ℕ} {f : K[X]} (hf : f.natDegree ≤ n) :
    (mvPolynomialInProof_295 K N (f.homogenize n)).IsWeightedHomogeneous (subMembership (subMembership_5 a N) p) (2 * N * n) := by
  rw [mvPolynomialEqSupport_26 N hf]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ((le_natDegree_of_mem_supp j hj).trans hf)
  have h := ((MvPolynomial.isWeightedHomogeneous_C (subMembership (subMembership_5 a N) p) (f.coeff j)).mul
    (isWeightedHomogeneous_6 (MvPolynomial.isWeightedHomogeneous_X K (subMembership (subMembership_5 a N) p) (0, 0)) j)).mul
    (isWeightedHomogeneous_6 (MvPolynomial.isWeightedHomogeneous_X K (subMembership (subMembership_5 a N) p) (2, 0))
      (2 * N * (j + i - j)))
  convert h using 1
  simp [subMembership, subMembership_5]
  ring

end RangeBoundTopCondition_2

open RangeBoundTopCondition_2 in
theorem leRflPowNeZero : RangeBoundTopCondition_2 := by
  intro p K _ a N T δ n Δ hΔ hδ
  rw [mulEqMvPolynomial_3 a N le_rfl]
  refine ⟨mvPolynomialHomogenize p a N le_rfl, ?_⟩
  have hE : Δ ^ T ≠ 0 := pow_ne_zero _ hΔ
  have hle : T * Δ.natDegree ≤ T * δ := Nat.mul_le_mul_left _ hδ
  have hr : ((X : K[X]) ^ (T * δ + n) % Δ ^ T).natDegree ≤ T * δ :=
    (natDegree_le_natDegree (degree_mod_lt _ hE).le).trans (natDegree_pow Δ T ▸ hle)
  have hdm := EuclideanDomain.div_add_mod ((X : K[X]) ^ (T * δ + n)) (Δ ^ T)
  have hq : ((X : K[X]) ^ (T * δ + n) / Δ ^ T).natDegree ≤ T * δ + n - T * Δ.natDegree := by
    rcases eq_or_ne ((X : K[X]) ^ (T * δ + n) / Δ ^ T) 0 with h | h
    · rw [h, natDegree_zero]; exact Nat.zero_le _
    · have h1 := natDegree_mul hE h
      rw [eq_sub_of_add_eq hdm, natDegree_pow] at h1
      have h2 := natDegree_sub_le_of_le (natDegree_X_pow_le (R := K) (T * δ + n)) hr
      omega
  refine ⟨_, _, ?_, mvPolynomialHomogenize p a N hq, mvPolynomialHomogenize p a N hr⟩
  have hpowImpl : (Δ ^ T).homogenize (T * Δ.natDegree) = Δ.homogenize Δ.natDegree ^ T := by
    simpa using homogenize_finsetProd (s := Finset.range T) (p := fun _ => Δ) (n := fun _ => Δ.natDegree)
      fun _ _ => le_rfl
  have h1 := homogenize_mul _ _ (natDegree_pow Δ T).le hq
  have h2 := homogenize_mul _ (1 : K[X]) hr (n := n) (by simp)
  rw [Nat.add_sub_of_le (hle.trans (Nat.le_add_right _ _)), hpowImpl] at h1
  rw [mul_one, homogenize_one] at h2
  have h := congrArg (fun f : K[X] => mvPolynomialInProof_295 K N (f.homogenize (T * δ + n))) hdm
  simp only [homogenize_add, h1, h2, homogenize_X_pow le_rfl, Nat.sub_self, pow_zero, mul_one, map_add, map_mul,
    map_pow] at h
  rw [show mvPolynomialInProof_295 K N (MvPolynomial.X 0) = MvPolynomial.X (0, 0) by simp [mvPolynomialInProof_295],
    show mvPolynomialInProof_295 K N (MvPolynomial.X 1) = MvPolynomial.X (2, 0) ^ (2 * N) by simp [mvPolynomialInProof_295], ← pow_mul] at h
  rw [← h, mul_comm]

end Arithmetic.IntegralPoints
