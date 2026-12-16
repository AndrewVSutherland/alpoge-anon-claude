module

public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction

variable {L : Type*} [CompleteRankLattice L] {x z : L2Filtration L} {R ϑ : ℝ} {r : ℕ}

theorem negNonposTransLt (hR : 0 ≤ R) : StepCondition (0 : L2Filtration L) R :=
  ⟨by rw [L2Filtration.stepEqBot]; exact ite_eq_left (by linarith),
    fun a ha => by rw [L2Filtration.stepEqBot]; exact ite_eq_right (not_le.2 (by linarith))⟩

theorem rBound_6 (hL : totalRank L = 1) (hR : 0 ≤ R) (hx : StepCondition x R) : radius x ≤ R := by
  have h := L2Filtration.powBoundInProof_60 hx.1 hx.2
  rw [hL, mul_one] at h
  nlinarith [valueNonneg x]

theorem oneBound_3 (hL : totalRank L = 1) (S : L) : radius (L2Filtration.ofLatticeElement S) ≤ 1 := by
  nlinarith [L2Filtration.powIdentity_5 S, CompleteRankLattice.leTopOrdNonnegLe S, valueNonneg (L2Filtration.ofLatticeElement S)]

theorem mulLeOfLeOneLeftOneBoundLe (hL : totalRank L = 1) (S : L) (x : L2Filtration L) : |conePairing (L2Filtration.ofLatticeElement S) x| ≤ radius x :=
  (matrixLeMul _ _).trans (mul_le_of_le_one_left (valueNonneg x) (oneBound_3 hL S))

theorem rBound_5 (hL : totalRank L = 1) (x : L2Filtration L) : |x.firstMoment| ≤ radius x := by
  have h := mulLeOfLeOneLeftOneBoundLe hL ⊤ x
  rwa [L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul] at h

theorem stepIdentity_18 (hValuePos_4 : 0 < ϑ) (hz : StepStepConditionCondition z ϑ (r * ϑ)) (u : L2Filtration L) :
    conePairing z u = -(r * ϑ) * u.firstMoment
      + ϑ * ∑ v : Fin (2 * r), conePairing (L2Filtration.ofLatticeElement (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  obtain ⟨hm, h₁, h₂⟩ := hz
  rw [L2Filtration.matrixIdentity_60 (by positivity) h₁ h₂ u]
  congr 1
  have iteratedPreimage (k : ℕ) : ∫ a in ((k : ℝ) - r) * ϑ..((k : ℝ) + 1 - r) * ϑ, conePairing (L2Filtration.ofLatticeElement (z.step a)) u
      = ϑ * conePairing (L2Filtration.ofLatticeElement (z.step (((k : ℝ) + 1 - r) * ϑ))) u := by
    rw [intervalIntegral.integral_congr_ae
      (g := fun _ => conePairing (L2Filtration.ofLatticeElement (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    refine Filter.Eventually.of_forall fun a ha => ?_
    rw [Set.uIoc_of_le (by linarith)] at ha
    have hc : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hValuePos_4, div_le_iff₀ hValuePos_4]
      push_cast
      constructor <;> linarith [ha.1, ha.2]
    rw [hm a, hc]
    push_cast
    ring_nf
  have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) (n := 2 * r) (f := fun a => conePairing (L2Filtration.ofLatticeElement (z.step a)) u)
    fun k _ => L2Filtration.intervalIntegrableGtMatrix z u _ _
  push_cast at hs
  rw [show (0 - (r : ℝ)) * ϑ = -(r * ϑ) by ring, show (2 * (r : ℝ) - r) * ϑ = r * ϑ by ring] at hs
  rw [← hs, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => ϑ * conePairing (L2Filtration.ofLatticeElement (z.step (((k : ℝ) + 1 - r) * ϑ))) u)]
  exact Finset.sum_congr rfl fun k _ => iteratedPreimage k

theorem inlBound_4 (hValuePos_4 : 0 < ϑ) (hz : StepCondition z R) (hr : R ≤ r * ϑ) :
    StepStepConditionCondition (z.discretize ϑ 0 hValuePos_4) ϑ (r * ϑ) := by
  simp only [StepStepConditionCondition, StepCondition, L2Filtration.inlBoundEqStep, sub_zero, zero_add]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [mul_div_assoc, show ϑ * (⌈a / ϑ⌉ / ϑ) = (⌈a / ϑ⌉ : ℝ) by field_simp, Int.ceil_intCast]
  · rw [show -(r * ϑ) / ϑ = ((-(r : ℤ) : ℤ) : ℝ) by push_cast; field_simp, Int.ceil_intCast]
    exact top_unique (hz.1 ▸ z.anti (by push_cast; linarith))
  · exact hz.2 _ (by linarith [(div_le_iff₀' hValuePos_4).1 (Int.le_ceil (a / ϑ))])

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
