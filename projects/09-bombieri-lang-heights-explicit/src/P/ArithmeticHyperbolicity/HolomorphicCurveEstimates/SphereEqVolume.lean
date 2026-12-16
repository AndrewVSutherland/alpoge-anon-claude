import Mathlib
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SphereEqZero

open MeasureTheory Metric Set MvPolynomial
open scoped ContDiff

namespace Arithmetic.Hyperbolic.EuclideanSpaceUpperSemicontinuous.ToSphereHomogeneousComponentZeroTheory

variable {d : ℕ}

open Arithmetic.Hyperbolic.EuclideanSpaceUpperSemicontinuous.InnerSingleRightNormEqOfMemSphereTheory

private theorem homogeneousComponentEqPderiv (k : ℕ) (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    homogeneousComponent k (pderiv i P) = pderiv i (homogeneousComponent (k + 1) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial s c =>
    have hs : (monomial s c).IsHomogeneous s.degree := isHomogeneous_monomial c rfl
    rw [homogeneousComponent_of_mem (hs.pderiv (i := i)), homogeneousComponent_of_mem hs]
    split_ifs with h2 h1 h1
    · rfl
    · have h0 : s.degree = 0 := by omega
      rw [Finsupp.degree_eq_zero_iff] at h0
      subst h0
      simp [monomial_zero']
    · omega
    · simp
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem homogeneousComponentEqPderiv_2 (k : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    homogeneousComponent k (∑ j, pderiv j (pderiv j P)) =
      ∑ j, pderiv j (pderiv j (homogeneousComponent (k + 2) P)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [homogeneousComponentEqPderiv, homogeneousComponentEqPderiv]

private theorem pderivEqZero_33 {h : MvPolynomial (Fin d) ℝ}
    (hh : ∑ j, pderiv j (pderiv j h) = 0) {m : ℕ} (hm : 0 < m) :
    ∑ j, pderiv j (pderiv j (homogeneousComponent m h)) = 0 := by
  rcases Nat.lt_or_ge m 2 with hm2Impl | hm2Impl
  · obtain rfl : m = 1 := by omega
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← zero_add 1, ← homogeneousComponentEqPderiv, homogeneousComponent_zero, pderiv_C]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [← homogeneousComponentEqPderiv_2, hh, map_zero]

private theorem mvPolynomialIdentity_5 {p : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hp : p.IsHomogeneous k) (t : ℝ) (f : Fin d → ℝ) :
    eval (t • f) p = t ^ k * eval f p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hk : s.degree = k := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp hs)
  rw [eval_monomial, eval_monomial, ← hk, Finsupp.degree_apply]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

private theorem continuousGtEval_4 (q : MvPolynomial (Fin d) ℝ) :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 => eval (fun i => x.1 i) q :=
  (MvPolynomial.continuous_eval q).comp
    (continuous_pi fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)

theorem sphereEqVolume (hd : 0 < d) (h : MvPolynomial (Fin d) ℝ)
    (hh : ∑ j, pderiv j (pderiv j h) = 0) (t : ℝ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => (t • x.1) i) h ∂volume.toSphere =
      (volume.toSphere : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).real univ * eval 0 h := by
  set N := h.totalDegree
  have hsplit : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, eval (fun i => (t • x.1) i) h =
      ∑ m ∈ Finset.range (N + 1), t ^ m * eval (fun i => x.1 i) (homogeneousComponent m h) := by
    intro x
    have hx : (fun i => (t • x.1) i) = t • fun i => x.1 i := by
      funext i; simp
    conv_lhs => rw [← sum_homogeneousComponent h]
    rw [map_sum, hx]
    exact Finset.sum_congr rfl fun m _ =>
      mvPolynomialIdentity_5 (homogeneousComponent_isHomogeneous m h) t _
  simp_rw [hsplit]
  rw [integral_finsetSum _ fun m _ =>
    (show Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        t ^ m * eval (fun i => x.1 i) (homogeneousComponent m h) from
      continuous_const.mul (continuousGtEval_4 _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  rw [Finset.sum_range_succ', Finset.sum_eq_zero, zero_add]
  · simp only [pow_zero, one_mul, homogeneousComponent_zero, eval_C, integral_const, smul_eq_mul]
    rw [eval_zero, constantCoeff_eq]
  · intro m _
    rw [integral_const_mul, sphereEqZero hd _ (Nat.succ_pos m)
      (homogeneousComponent_isHomogeneous _ h) (pderivEqZero_33 hh (Nat.succ_pos m)),
      mul_zero]

end Arithmetic.Hyperbolic.EuclideanSpaceUpperSemicontinuous.ToSphereHomogeneousComponentZeroTheory
