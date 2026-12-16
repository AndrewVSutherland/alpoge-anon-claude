module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.RationalPointApproximation.RationalPointSteps.LatStep
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem distBound_45 (w : PairMemDomUpperData L) {y : w.W.M.F} {R B : ℝ} (h : w.IsRat y R B) {δ R' : ℝ}
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ u, w.RangeStepCondition u ∧ StepStepConditionCondition u δ R' ∧ w.heightImpl u ≤ B ∧ dist u y ≤ 2 * δ ∧ |u.firstMoment| ≤ 2 * δ ∧
      StepCondition_3 (2 * δ) u y := by
  have hm : totalRank (w.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact w.W.mass
  obtain ⟨θ, ⟨hValuePos_26, idealInProof_70⟩, hD⟩ := w.mulIdentity_24 h.fin hδ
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
    rw [hm, Real.sqrt_one, mul_one] at hr
    calc dist ((y.discretize δ θ hδ).shift (-θ)) y
        ≤ dist ((y.discretize δ θ hδ).shift (-θ)) (y.discretize δ θ hδ) + dist (y.discretize δ θ hδ) y :=
          dist_triangle _ _ _
      _ = |-θ| + dist y (y.discretize δ θ hδ) := by
          rw [L2Filtration.distIdentity_14 hm, dist_comm (y.discretize δ θ hδ) y]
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
  · have e := w.heightIdentity_4 1 (-θ) (y.discretize δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hD.trans h.ht
  · have hmn := L2Filtration.subLeDist_2 hm ((y.discretize δ θ hδ).shift (-θ)) y
    rw [h.mean, sub_zero] at hmn
    exact hmn.trans hdist
  · intro a
    rw [hstepImpl a]
    exact ⟨y.anti (by linarith [hhi a]), y.anti (by linarith [hlo a])⟩

end ZeroFreeHalfPlane.Field.QuantitativeImpl
