import P.MilnorWoodMethod.BranchedCoverFunctions.LastIdentity
import P.MilnorWoodMethod.BranchedCoverFunctions.SliceEqCons

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace EventuallyBindEventuallyPureTheory

theorem siegelGtAeval (sl : ValuationSubringMvPolynomial_3) (n : ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1))
    (hU : U.MvPolynomialEvalCondition) : ∀ᶠ L in evalIdentity_9 n,
    (U.aevalNeIdeal L).MvPolynomialEvalCondition ∧ (U.aevalNeIdeal L).asIdealEqP = U.asIdealEqP ∧ (∀ f, U.OpensDifferentiableAtToMulData f → (U.aevalNeIdeal L).OpensDifferentiableAtToMulData f) ∧
    (∀ f, U.MvPolynomialEvalCondition_3 f → (U.aevalNeIdeal L).MvPolynomialEvalCondition_3 f) ∧ (∀ B, U.LinearIndependentCondition B → (U.aevalNeIdeal L).LinearIndependentCondition B) ∧
    (∀ φ, U.ContinuousOnClosedBallCondition φ → (U.aevalNeIdeal L).ContinuousOnClosedBallCondition φ) ∧ (U.aevalNeIdeal L).Le U.α (U.aevalNeIdeal L).α ∧ (U.aevalNeIdeal L).Le (U.aevalNeIdeal L).α U.α := by
  induction n with
  | zero =>
    have h0 : U.Le U.α U.α := ⟨0, fun _ _ => (add_zero _).ge⟩
    simp only [evalIdentity_9, eventually_pure, cIdentity_25]
    exact ⟨hU, trivial, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, h0, h0⟩
  | succ n ih =>
    obtain ⟨hae, hs⟩ := sl (n + 1) X U hU
    simp only [evalIdentity_9, eventually_bind, eventually_map]
    filter_upwards [hae] with a ha
    obtain ⟨s1, s2, s3Impl, s4Impl, cardGt, ⟨C, synthInstanceCheckSynthOrder⟩, ⟨C', valuationSubringMembership⟩⟩ := hs a ha
    filter_upwards [ih (U.slice a) s1] with L ⟨l1, l2Impl, expLeNorm, logLeMul, addBound_3, _, ⟨D, addLePow_2⟩, ⟨D', powerSeriesCardLe⟩⟩
    rw [← sliceEqCons_2 X U a L]
    refine ⟨l1, l2Impl.trans s2, fun f h => expLeNorm f (s3Impl f h), fun f h => logLeMul f (s4Impl f h), fun B h => addBound_3 B (cardGt B h),
      fun φ h => Submodule.span_mono (fun B hB => addBound_3 B (cardGt B hB)) h, ⟨C + D, fun x hx => ?_⟩,
      ⟨C' + D', fun x hx => ?_⟩⟩
    · linarith [synthInstanceCheckSynthOrder x hx.1, addLePow_2 x hx]
    · linarith [valuationSubringMembership x hx.1, powerSeriesCardLe x hx]

end EventuallyBindEventuallyPureTheory

open EventuallyBindEventuallyPureTheory in
theorem lastIdentity_8 : ArithmeticCondition_123 := fun sl n =>
  ⟨evalIdentityNeBot n, lastIdentity_7 n, addMemO n, cIdentity_25, sliceEqCons_2, siegelGtAeval sl n⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis
