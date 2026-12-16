module
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.StepCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def StepCondition_3 {L : Type*} [CompleteRankLattice L] (r : ℝ) (x y : L2Filtration L) : Prop :=
  ∀ a, y.step (a + r) ≤ x.step a ∧ x.step a ≤ y.step (a - r)

section Lat
variable {L : Type*} [CompleteRankLattice L]

theorem StepCondition_3.symm {r : ℝ} {x y : L2Filtration L} (h : StepCondition_3 r x y) : StepCondition_3 r y x := by
  intro a
  refine ⟨?_, ?_⟩
  · simpa using (h (a + r)).2
  · simpa using (h (a - r)).1

theorem StepCondition_3.trans {r r' : ℝ} {x y z : L2Filtration L} (h : StepCondition_3 r x y) (h' : StepCondition_3 r' y z) : StepCondition_3 (r + r') x z := by
  intro a
  refine ⟨?_, ?_⟩
  · calc z.step (a + (r + r')) = z.step (a + r + r') := by rw [add_assoc]
      _ ≤ y.step (a + r) := (h' (a + r)).1
      _ ≤ x.step a := (h a).1
  · calc x.step a ≤ y.step (a - r) := (h a).2
      _ ≤ z.step (a - r - r') := (h' (a - r)).2
      _ = z.step (a - (r + r')) := by rw [sub_add_eq_sub_sub]

theorem StepCondition_3.mono {r r' : ℝ} {x y : L2Filtration L} (h : StepCondition_3 r x y) (hr : r ≤ r') : StepCondition_3 r' x y := by
  intro a
  exact ⟨le_trans (y.anti (by linarith)) (h a).1, le_trans (h a).2 (y.anti (by linarith))⟩

theorem StepCondition_3.stepBoundInProof {r : ℝ} {x y : L2Filtration L} (h : StepCondition_3 r x y) {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    y.step (a / t + r) ≤ (t • x).step a ∧ (t • x).step a ≤ y.step (a / t - r) := by
  rw [L2Filtration.stepBoundInProof ht]
  exact h (a / t)

end Lat

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A}

theorem distBound_45 {C : ℝ} (hA : d.NumberFieldAlgebraMapCondition C) {y : A.M.F} {R B : ℝ} (h : IsRat d y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.IsFiniteStepGenerated w ∧ StepStepConditionCondition w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.firstMoment| ≤ 2 * δ ∧ StepCondition_3 (2 * δ) w y := by
  obtain ⟨θ, ⟨hValuePos_26, idealInProof_70⟩, hD⟩ := d.mulIdentity_24 h.fin hδ
  have hLe_2 : δ ≠ 0 := hδ.ne'
  have hstepImpl : ∀ a, ((y.discretize δ θ hδ).shift (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := by
    intro a
    rw [L2Filtration.natAbsEqStep, L2Filtration.inlBoundEqStep]
    have e : a - -θ - θ = a := by ring
    rw [e]
  have hlo : ∀ a, a ≤ θ + δ * ⌈a / δ⌉ := by
    intro a
    have h1 := Int.le_ceil (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  have hhi : ∀ a, θ + δ * ⌈a / δ⌉ < a + 2 * δ := by
    intro a
    have h1 := Int.ceil_lt_add_one (a / δ)
    have h2 : δ * (a / δ) = a := by field_simp
    nlinarith
  obtain ⟨hSupportEqBy, hSMembershipIdentity⟩ := h.fin
  obtain ⟨hyT, hyBImpl⟩ := h.range
  have hdist : dist ((y.discretize δ θ hδ).shift (-θ)) y ≤ 2 * δ := by
    have hr := L2Filtration.distLeMul (θ := θ) hδ y
    rw [subEqOne, Real.sqrt_one, mul_one] at hr
    calc dist ((y.discretize δ θ hδ).shift (-θ)) y
        ≤ dist ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) + dist (y.discretize δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.discretize δ θ hδ) := by
          rw [L2Filtration.distIdentity_14 (subEqOne A), dist_comm (y.discretize δ θ hδ) y]
      _ ≤ δ + δ := by
          rw [abs_neg, abs_of_nonneg hValuePos_26]
          exact add_le_add idealInProof_70.le hr
      _ = 2 * δ := by ring
  refine ⟨(y.discretize δ θ hδ).shift (-θ), ⟨hSupportEqBy.subset ?_, fun a => ?_⟩, ⟨fun a => ?_, ?_, ?_⟩, ?_, hdist, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, (hstepImpl a).symm⟩
  · rw [hstepImpl a]
    exact hSMembershipIdentity _
  · rw [hstepImpl a, hstepImpl (δ * ⌈a / δ⌉)]
    have e : δ * (⌈a / δ⌉ : ℝ) / δ = ⌈a / δ⌉ := by field_simp
    rw [e, Int.ceil_intCast]
  · rw [hstepImpl]
    apply top_unique
    calc ⊤ = y.step (-R) := hyT.symm
      _ ≤ y.step (θ + δ * ⌈-R' / δ⌉) := y.anti (by linarith [hhi (-R')])
  · intro a ha
    rw [hstepImpl]
    exact hyBImpl _ (by linarith [hlo a])
  · have e := d.natAbsEqMul_2 1 (-θ) (y.discretize δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hm := L2Filtration.subLeDist_2 (subEqOne A) ((y.discretize δ θ hδ).shift (-θ)) y
    rw [h.mean, sub_zero] at hm
    exact hm.trans hdist
  · intro a
    rw [hstepImpl a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end ZeroFreeHalfPlane
