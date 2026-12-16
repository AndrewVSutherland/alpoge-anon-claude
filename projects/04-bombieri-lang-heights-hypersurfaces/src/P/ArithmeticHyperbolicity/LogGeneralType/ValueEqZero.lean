import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.Log.MetricBallTheory.PtsConditionCondition.FinConsUnitsSmulTheory

open Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

lemma mvPolynomialIdentity_5 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (a : ℂ) (y : Space N) : MvPolynomial.eval (a • y) p = a ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd := hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hd, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi => by simpa using hi)]
  ring

lemma smulApplySmulEqMulEq_2 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (a : ℂ)
    (c : Space R) : sumEqRange σ y (a • c) = a • sumEqRange σ y c := by
  funext l
  simp only [sumEqRange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sumIdentity_194 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) {ι : Type}
    (s : Finset ι) (c : ι → Space R) : sumEqRange σ y (∑ i ∈ s, c i) = ∑ i ∈ s, sumEqRange σ y (c i) := by
  funext l
  simp only [sumEqRange, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma powIdentity_1136 {R P d : ℕ} {σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ}
    (hσ : ∀ i l, (σ i l).IsHomogeneous d) (a : ℂ) (y : Space N) (c : Space R) :
    sumEqRange σ (a • y) c = a ^ d • sumEqRange σ y c := by
  funext l
  simp only [sumEqRange, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mvPolynomialIdentity_5 (hσ _ l)]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma fieldIdentity_9 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : Space N) (c : Space C.R) :
    sumEqRange C.field (a • y) (a ^ ((1 : ℤ) - C.e) • c) = a • sumEqRange C.field y c := by
  rw [smulApplySmulEqMulEq_2, powIdentity_1136 C.degrees.1, smul_smul]
  congr 1
  rw [← zpow_natCast, ← zpow_add₀ ha]
  simp

lemma powIdentity_85 (C : Pair N n) {a : ℂ} (ha : a ≠ 0) (y : Space N) (c : Fin n → Space C.R) :
    C.finrankEqLogHeight (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) = a ^ (C.k + 1) • C.finrankEqLogHeight y c := by
  have hvImpl : ∀ d, sumEqRange C.value (a • y) (a ^ ((1 : ℤ) - C.e) • d) = a ^ (C.k + 1) • sumEqRange C.value y d := by
    intro d
    rw [smulApplySmulEqMulEq_2, powIdentity_1136 C.degrees.2.1, smul_smul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ ha]
    congr 1
    push_cast
    ring
  funext a' l
  refine Fin.cases ?_ (fun j => ?_) a'
  · simp [Pair.finrankEqLogHeight, mvPolynomialIdentity_5 (C.degrees.2.2 l)]
  · simp only [Pair.finrankEqLogHeight, Fin.cons_succ, Pi.smul_apply]
    rw [hvImpl]
    rfl

lemma powGt_33 (hC : ConeIsCompactCondition) {C : Pair N n} {y : Space N}
    {c : Fin n → Space C.R} {a : ℂ} (ha : a ≠ 0) (h : C.BijectiveOfRealCondition y c) :
    C.BijectiveOfRealCondition (a • y) (fun j => a ^ ((1 : ℤ) - C.e) • c j) := by
  refine ⟨((hC N n C.toCone).2.2 y h.1).1 a ha |>.1, ?_⟩
  rw [powIdentity_85 C ha]
  exact h.2.units_smul (fun _ => Units.mk0 _ (pow_ne_zero _ ha))

lemma continuousGt_5 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (b : Space R) :
    Continuous fun z : Space N => sumEqRange σ z b := by
  refine continuous_pi fun l => ?_
  simp only [sumEqRange]
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (MvPolynomial.continuous_eval _)

lemma continuousGt_4 (C : Pair N n) (c : Fin n → Space C.R) :
    Continuous fun z : Space N => C.finrankEqLogHeight z c := by
  unfold Pair.finrankEqLogHeight
  exact Continuous.finCons (continuous_pi fun a => (MvPolynomial.continuous_eval _))
    (continuous_pi fun j => continuousGt_5 _ _)

lemma mulEqMvPolynomial (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (a : ℂ) (V : Space N) :
    C.natDegreeIdentity δ φ y (a • V) = ‖a‖ ^ 2 * C.natDegreeIdentity δ φ y V := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  rw [(hH y hy).2, (hH y hy).2]
  simp only [distBound_4, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, RCLike.star_def, Complex.mul_conj']
  have : ((‖a‖ : ℂ) ^ 2) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

lemma valueEqZero_387 (hF : SpaceContinuousOnCondition) {C : ConeSpaceToConeEqnData N n} {δ : ℝ} {φ : Space N → ℝ}
    (hφ : ContDiffOnCondition φ) {y : Space N} (hy : y ∈ C.pts) (a : ℂ) : C.natDegreeIdentity δ φ y (a • y) = 0 := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  have h := ((hb y hy).2 0).2.2 1 a one_ne_zero
  simp only [one_smul, smul_zero, zero_add] at h
  rw [h]
  simpa using mulEqMvPolynomial hF (δ := δ) hφ hy 0 0

end Arithmetic.Hyperbolic.Log.MetricBallTheory.PtsConditionCondition.FinConsUnitsSmulTheory
