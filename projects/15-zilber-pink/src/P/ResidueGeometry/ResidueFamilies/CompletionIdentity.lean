module

public import P.ResidueGeometry.ResidueFamilies.MulExpect
public import P.ResidueGeometry.ResidueFamilies.AppSub
public import P.ResidueGeometry.ResidueFamilies.SumLeData2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction
theorem spanLeCard {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have := (abs_le.1 (matrixLeMul x y)).2
  refine (pow_le_pow_iff_left₀ (valueNonneg _) (by linarith [valueNonneg x, valueNonneg y])
    two_ne_zero).1 ?_
  nlinarith [powEqMatrix x y]
theorem distBound_65 {X : Type*} [MetricSpace X] [RadialMetricAction X] (x y : X) : radius x ≤ dist x y + radius y :=
  dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} {L : SubBoundedLatticeHomData M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F}
  {ξ ζ : L2Filtration L.S}
abbrev completionIdentity (L : SubBoundedLatticeHomData M hM) (ν : ι → K) (z : ι → M.F) (ξ : L2Filtration L.S) : ℝ :=
  mulExpect fun i => dist (z i) (L.evalIdentity_14 (ν i) ξ)
omit [Nonempty ι] in
theorem subalgebraEndEqCompletionIdentity (z : ι → M.F) (ξ : L2Filtration L.S) :
    L.subalgebraEnd_2 ν ϑ z ξ = completionIdentity L ν z ξ ^ 2 / 2 + ϑ * (L.stepSub_2 ξ).toReal := by
  rw [completionIdentity, powIdentity_94]; rfl
theorem completionIdentityLeToReal (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (hValuePos_4 : 0 ≤ ϑ) (hz : ∀ i, radius (z i) ≤ m) :
    completionIdentity L ν z ξ ≤ m ∧ ϑ * (L.stepSub_2 ξ).toReal ≤ m ^ 2 / 2 := by
  have hm := (valueNonneg _).trans (hz (Classical.arbitrary ι))
  have e := (subalgebraEndEqCompletionIdentity z ξ).symm.trans_le h.subalgebraEndLeIntegralClosure
  have := (Finset.expect_le_expect (s := .univ) fun i _ =>
    pow_le_pow_left₀ (valueNonneg _) (hz i) 2).trans_eq (Fintype.expect_const (m ^ 2))
  have := mul_nonneg hValuePos_4 (L.stepSub_2 ξ).toReal_nonneg
  exact ⟨(pow_le_pow_iff_left₀ (valueNonneg_81 _) hm two_ne_zero).1 (by linarith),
    by nlinarith [sq_nonneg (completionIdentity L ν z ξ)]⟩
theorem mBound_10 (h : L.StepSubSubalgebraEndCondition ν ϑ z ξ) (hValuePos_4 : 0 ≤ ϑ) (hz : ∀ i, radius (z i) ≤ m) : radius ξ ≤ m := by
  have e := h.powIdentity_53
  have := (Finset.expect_le_expect (s := .univ) fun i _ => (le_abs_self _).trans
    ((matrixLeMul (z i) (L.evalIdentity_14 (ν i) ξ)).trans ((mul_le_mul_of_nonneg_right (hz i)
      (valueNonneg _)).trans_eq (by rw [L.evalIdentityIdentity_11])))).trans_eq (Fintype.expect_const (m * radius ξ))
  simp only [SubBoundedLatticeHomData.matrixEvalIdentity] at e
  nlinarith [mul_nonneg hValuePos_4 (L.stepSub_2 ξ).toReal_nonneg, valueNonneg ξ,
    (valueNonneg _).trans (hz (Classical.arbitrary ι))]
theorem distBound_147 (hν : UnivFilterCondition ν π) (hR : 0 ≤ R) (hξ : StepCondition ξ R) (hζ : StepCondition ζ R)
    (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal))) ≤ ε ^ 2) :
    mulExpect (fun i => dist (L.evalIdentity_14 (ν i) (ξ ⊞₂ ζ)) (L.evalIdentity_14 (ν i) ξ ⊞₂ L.evalIdentity_14 (ν i) ζ)) ≤ ε := by
  refine aBound_2 hε₀ ((Finset.expect_le_expect fun i _ => L.distLeMatrix_7 (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.matrixLeToReal hν hR hξ hζ h₁ h₂]
theorem toRealDistinct (hξ : StepCondition ξ R) (hζ : StepCondition ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    L.stepSub_2 (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.stepSub_2 (ξ ⊞₂ ζ)).toReal ≤ (L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal := by
  have top := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  exact ⟨ne_top_of_le_ne_top top (L.stepSubBound_2 hξ hζ),
    (ENNReal.toReal_mono top (L.stepSubBound_2 hξ hζ)).trans_eq (ENNReal.toReal_add h₁ h₂)⟩
theorem aevalEqZero_3 {x : ι → M.F} {χ mvPolynomialInProof_1018 : L2Filtration L.S} {β : ℝ} (hν : UnivFilterCondition ν π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hz : ∀ i, radius (z i) ≤ m) (hχ : StepCondition χ R) (fin : L.stepSub_2 χ ≠ ∞)
    (hx : ∀ i, dist (x i) (L.evalIdentity_14 (ν i) χ) ≤ β) (h₀ : L.StepSubSubalgebraEndCondition ν ϑ z mvPolynomialInProof_1018) (stepCondition_30 : StepCondition mvPolynomialInProof_1018 R)
    (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolynomialInProof_1018).toReal))) ≤ ε ^ 2) :
    L.subalgebraEnd_2 ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ mvPolynomialInProof_1018) ≤
      L.subalgebraEnd_2 ν ϑ z mvPolynomialInProof_1018 + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.stepSub_2 χ).toReal := by
  have hg : completionIdentity L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ mvPolynomialInProof_1018) ≤ completionIdentity L ν z mvPolynomialInProof_1018 + (β + ε) :=
    (addBound_106 hβ (fun i => dist_nonneg) fun i => by
      linarith [hx i,
        dist_triangle (x i ⊞₂ z i) (L.evalIdentity_14 (ν i) χ ⊞₂ L.evalIdentity_14 (ν i) mvPolynomialInProof_1018) (L.evalIdentity_14 (ν i) (χ ⊞₂ mvPolynomialInProof_1018)),
        distBound (x i) (z i) (L.evalIdentity_14 (ν i) χ) (L.evalIdentity_14 (ν i) mvPolynomialInProof_1018),
        dist_comm (L.evalIdentity_14 (ν i) (χ ⊞₂ mvPolynomialInProof_1018)) (L.evalIdentity_14 (ν i) χ ⊞₂ L.evalIdentity_14 (ν i) mvPolynomialInProof_1018)]).trans
      (add_le_add le_rfl (add_le_add le_rfl (distBound_147 hν hR hχ stepCondition_30 fin h₀.1 hε₀ hε)))
  have hd := mul_le_mul_of_nonneg_left (toRealDistinct hχ stepCondition_30 fin h₀.1).2 hValuePos_4
  rw [subalgebraEndEqCompletionIdentity, subalgebraEndEqCompletionIdentity]
  nlinarith [pow_le_pow_left₀ (valueNonneg_81 _) hg 2, mul_le_mul_of_nonneg_right (completionIdentityLeToReal h₀ hValuePos_4 hz).1
    (add_nonneg hβ hε₀), valueNonneg_81 fun i => dist (z i) (L.evalIdentity_14 (ν i) mvPolynomialInProof_1018)]
theorem distLePow_14 {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ mvPolynomialInProof_1018 : L2Filtration L.S} {β : ℝ} (hν : UnivFilterCondition ν π)
    (hR : 0 ≤ R) (hχ : StepCondition χ R) (fin : L.stepSub_2 χ ≠ ∞) (stepCondition_30 : StepCondition mvPolynomialInProof_1018 R) (hStepSubDistinct : L.stepSub_2 mvPolynomialInProof_1018 ≠ ∞)
    (hm : radius mvPolynomialInProof_1018 ≤ m) (hx : ∀ i, dist (L.evalIdentity_14 (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.evalIdentity_14 c₀ χ) x₀ ≤ β)
    (supportIdentity : ∀ i, conePairing (L.evalIdentity_14 (ν i) mvPolynomialInProof_1018) (x i) = 0) (matrixEvalIdentity_6 : conePairing (L.evalIdentity_14 c₀ mvPolynomialInProof_1018) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolynomialInProof_1018).toReal))) ≤ ε ^ 2) :
    dist (L.evalIdentity_14 c₀ (χ ⊞₂ mvPolynomialInProof_1018)) (L.evalIdentity_14 c₀ χ ⊞₂ L.evalIdentity_14 c₀ mvPolynomialInProof_1018) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have isOpenMemTarget : ∀ c y, dist (L.evalIdentity_14 c χ) y ≤ β → conePairing (L.evalIdentity_14 c mvPolynomialInProof_1018) y = 0 →
      |conePairing (L.evalIdentity_14 c χ) (L.evalIdentity_14 c mvPolynomialInProof_1018)| ≤ m * β := fun c y hy h => by
    have := matrixLeDist_2 (L.evalIdentity_14 c mvPolynomialInProof_1018) (L.evalIdentity_14 c χ) y
    rw [h, sub_zero, matrixIdentity, L.evalIdentityIdentity_11] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((valueNonneg mvPolynomialInProof_1018).trans hm))
  have low := (Fintype.expect_const (-(m * β) - conePairing χ mvPolynomialInProof_1018)).symm.trans_le (Finset.expect_le_expect
    fun i _ => sub_le_sub_right (abs_le.1 (isOpenMemTarget (ν i) (x i) (hx i) (supportIdentity i))).1 (conePairing χ mvPolynomialInProof_1018))
  linarith [L.matrixLeToReal hν hR hχ stepCondition_30 fin hStepSubDistinct, L.distLeMatrix_7 c₀ χ mvPolynomialInProof_1018,
    (abs_le.1 (isOpenMemTarget c₀ x₀ hx₀ matrixEvalIdentity_6)).2]

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
