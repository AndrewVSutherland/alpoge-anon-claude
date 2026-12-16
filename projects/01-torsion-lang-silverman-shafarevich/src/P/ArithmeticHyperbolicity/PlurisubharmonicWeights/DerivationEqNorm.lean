import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableAtGtEval
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.NormLeMax

noncomputable section

open Polynomial

namespace Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_4.NormSubNormLeEqnTheory

open Arithmetic.Hyperbolic Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_4.MonicNatDegreeCondition_6
open Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_5.DifferentiableAtApplyFunSumTheory

variable {n : ℕ} (Z : UniformlyEncardCondition n)

private theorem algebraMapEqAeval_4 (ξ : Space n) (t : ℂ) :
    derivationInProof_2 Z.eqn (ξ, t) = (Z.eqn.map (MvPolynomial.eval ξ)).eval t :=
  (eval_map _ _).symm

private theorem eqnMvPolynomial_2 (ξ : Space n) : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _

private theorem eqnIdentity_3 (ξ : Space n) :
    (Z.eqn.map (MvPolynomial.eval ξ)).natDegree = Z.eqn.natDegree := Z.monic.natDegree_map _

private theorem eqnIffDerivation (ξ : Space n) (t : ℂ) :
    t ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots ↔ derivationInProof_2 Z.eqn (ξ, t) = 0 := by
  rw [mem_roots (eqnMvPolynomial_2 Z ξ).ne_zero, IsRoot.def, algebraMapEqAeval_4]

theorem normBoundInProof_85 : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space n) (t : ℂ),
    derivationInProof_2 Z.eqn (ξ, t) = 0 → ‖t‖ ≤ K * (1 + ‖ξ‖) ^ L := by
  choose c m hc hm using fun i => mvPolynomialLeNorm (Z.eqn.coeff i)
  have hc0 : 0 ≤ ∑ k ∈ Finset.range Z.eqn.natDegree, c k := Finset.sum_nonneg fun k _ => hc k
  refine ⟨1 + ∑ k ∈ Finset.range Z.eqn.natDegree, c k, ∑ k ∈ Finset.range Z.eqn.natDegree, m k,
    by linarith, fun ξ t ht => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have h1 := normLeMax_2 (eqnMvPolynomial_2 Z ξ) ((eqnIffDerivation Z ξ t).2 ht |> fun h =>
    (mem_roots (eqnMvPolynomial_2 Z ξ).ne_zero).1 h)
  rw [eqnIdentity_3 Z ξ] at h1
  have hRangeEqOneLePow : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := one_le_pow₀ hX
  have hsum : ∑ k ∈ Finset.range Z.eqn.natDegree, ‖(Z.eqn.map (MvPolynomial.eval ξ)).coeff k‖ ≤
      (∑ k ∈ Finset.range Z.eqn.natDegree, c k) *
        (1 + ‖ξ‖) ^ (∑ k ∈ Finset.range Z.eqn.natDegree, m k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [coeff_map]
    exact (hm k ξ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX
      (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) hk)) (hc k))
  rw [add_mul, one_mul]
  linarith

theorem tNeMvPolynomial : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space n) (t t' : ℂ),
    MvPolynomial.eval ξ Z.metricStrictBound ≠ 0 → derivationInProof_2 Z.eqn (ξ, t) = 0 → derivationInProof_2 Z.eqn (ξ, t') = 0 → t ≠ t' →
      ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖ := by
  obtain ⟨mvPolynomialInProof_23, Lr, hKr, oneLeExpExp⟩ := normBoundInProof_85 Z
  obtain ⟨a, b, hab⟩ := Z.normIdentity_2
  obtain ⟨Cb, cardFactorial, hb⟩ := evalLeNatDegree b
  refine ⟨(|Cb| + 1) * (1 + mvPolynomialInProof_23) ^ cardFactorial * (2 * mvPolynomialInProof_23) ^ (Z.eqn.natDegree - 2),
    cardFactorial + Lr * cardFactorial + Lr * (Z.eqn.natDegree - 2), by positivity, fun ξ t t' _ ht ht' hNeInProof => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have derivInProof_3 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ mvPolynomialInProof_23 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => oneLeExpExp ξ u ((eqnIffDerivation Z ξ u).1 hu)
  have hderImpl := derivativeLeNatDegree (eqnMvPolynomial_2 Z ξ) hR ((eqnIffDerivation Z ξ t).2 ht)
    ((eqnIffDerivation Z ξ t').2 ht') hNeInProof
  rw [eqnIdentity_3 Z ξ] at hderImpl
  have hrootsInProof_8 : (b.map (MvPolynomial.eval ξ)).eval t *
      (Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t = MvPolynomial.eval ξ Z.metricStrictBound := by
    have h := congrArg (fun P => (P.map (MvPolynomial.eval ξ)).eval t) hab
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
      eval_C, ← derivative_map] at h
    have hq : (Z.eqn.map (MvPolynomial.eval ξ)).eval t = 0 := by rw [← algebraMapEqAeval_4]; exact ht
    rw [hq, mul_zero, zero_add] at h
    exact h
  have h1t : 1 + ‖t‖ ≤ (1 + mvPolynomialInProof_23) * (1 + ‖ξ‖) ^ Lr := by
    have := oneLeExpExp ξ t ht
    rw [add_mul, one_mul]
    linarith
  have hbt : ‖(b.map (MvPolynomial.eval ξ)).eval t‖ ≤
      |Cb| * (1 + ‖ξ‖) ^ cardFactorial * ((1 + mvPolynomialInProof_23) * (1 + ‖ξ‖) ^ Lr) ^ cardFactorial := by
    rw [eval_map]
    refine (hb ξ t).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
      (pow_le_pow_left₀ (by positivity) h1t cardFactorial) (by positivity) (by positivity))
  calc ‖MvPolynomial.eval ξ Z.metricStrictBound‖
      = ‖(b.map (MvPolynomial.eval ξ)).eval t‖ *
          ‖(Z.eqn.map (MvPolynomial.eval ξ)).derivative.eval t‖ := by rw [← hrootsInProof_8, norm_mul]
    _ ≤ (|Cb| * (1 + ‖ξ‖) ^ cardFactorial * ((1 + mvPolynomialInProof_23) * (1 + ‖ξ‖) ^ Lr) ^ cardFactorial) *
          (‖t - t'‖ * (2 * (mvPolynomialInProof_23 * (1 + ‖ξ‖) ^ Lr)) ^ (Z.eqn.natDegree - 2)) :=
        mul_le_mul hbt hderImpl (norm_nonneg _) (by positivity)
    _ = |Cb| * (1 + mvPolynomialInProof_23) ^ cardFactorial * (2 * mvPolynomialInProof_23) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (cardFactorial + Lr * cardFactorial + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        simp only [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ (|Cb| + 1) * (1 + mvPolynomialInProof_23) ^ cardFactorial * (2 * mvPolynomialInProof_23) ^ (Z.eqn.natDegree - 2) *
          (1 + ‖ξ‖) ^ (cardFactorial + Lr * cardFactorial + Lr * (Z.eqn.natDegree - 2)) * ‖t - t'‖ := by
        gcongr
        linarith

theorem derivationLeNorm : ∃ (K : ℝ) (L : ℕ), 0 < K ∧ ∀ (ξ : Space n) (t s : ℂ),
    derivationInProof_2 Z.eqn (ξ, t) = 0 → ‖s - t‖ ≤ 1 → ‖derivationInProof_2 Z.eqn (ξ, s)‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖s - t‖ := by
  obtain ⟨mvPolynomialInProof_23, Lr, hKr, oneLeExpExp⟩ := normBoundInProof_85 Z
  refine ⟨(2 * mvPolynomialInProof_23 + 1) ^ (Z.eqn.natDegree - 1), Lr * (Z.eqn.natDegree - 1), by positivity,
    fun ξ t s ht hst => ?_⟩
  have hX : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have derivInProof_3 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ Lr := one_le_pow₀ hX
  have hR : ∀ u ∈ (Z.eqn.map (MvPolynomial.eval ξ)).roots, ‖u‖ ≤ mvPolynomialInProof_23 * (1 + ‖ξ‖) ^ Lr :=
    fun u hu => oneLeExpExp ξ u ((eqnIffDerivation Z ξ u).1 hu)
  have h := evalLeNatDegree_5 (eqnMvPolynomial_2 Z ξ) hR ((eqnIffDerivation Z ξ t).2 ht) s
  rw [eqnIdentity_3 Z ξ, ← algebraMapEqAeval_4] at h
  have hs : ‖s‖ + mvPolynomialInProof_23 * (1 + ‖ξ‖) ^ Lr ≤ (2 * mvPolynomialInProof_23 + 1) * (1 + ‖ξ‖) ^ Lr := by
    have h1 := norm_sub_norm_le s t
    have h2 := oneLeExpExp ξ t ht
    nlinarith
  calc ‖derivationInProof_2 Z.eqn (ξ, s)‖ ≤ ‖s - t‖ * (‖s‖ + mvPolynomialInProof_23 * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := h
    _ ≤ ‖s - t‖ * ((2 * mvPolynomialInProof_23 + 1) * (1 + ‖ξ‖) ^ Lr) ^ (Z.eqn.natDegree - 1) := by gcongr
    _ = (2 * mvPolynomialInProof_23 + 1) ^ (Z.eqn.natDegree - 1) * (1 + ‖ξ‖) ^ (Lr * (Z.eqn.natDegree - 1)) *
          ‖s - t‖ := by
        simp only [mul_pow, ← pow_mul]; ring

theorem derivationEqNorm (ξ : Space n) (s : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ‖derivationInProof_2 Z.eqn (ξ, s)‖ < ρ ^ Z.eqn.natDegree) :
    ∃ t, derivationInProof_2 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < ρ := by
  rw [algebraMapEqAeval_4, ← eqnIdentity_3 Z ξ] at hs
  obtain ⟨t, ht, hst⟩ := normStrictBound_13 (eqnMvPolynomial_2 Z ξ) hρ hs
  exact ⟨t, (eqnIffDerivation Z ξ t).1 ht, hst⟩

end Arithmetic.Hyperbolic.StepProofs.ArithmeticHyperbolicCondition_4.NormSubNormLeEqnTheory
