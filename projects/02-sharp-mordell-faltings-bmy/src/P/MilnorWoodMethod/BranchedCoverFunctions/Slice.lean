import P.MilnorWoodMethod.BranchedCoverFunctions.SliceIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis
open Hyperbolic (Space detIdentity)

namespace SliceDifferentiableOnTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {a : Space (n + 1)}

theorem sliceInProof_13 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) :
    (U.slice a).OpensDifferentiableAtToMulData f := by
  refine ((sh n X _ (sliceInProof_5 sh hU ha)).2.2.2.2.1 f).2 fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (sliceIff U a x).1 hx
  obtain ⟨r, hr, σ, hσ, e⟩ := ballEqX sh hU hxU
  refine ⟨_, _, sliceInProof_7 U a hσ, ?_, ?_, ?_⟩
  · rw [mem_preimage, hx']
    exact mem_ball_self hr
  · rw [Function.comp_apply, hx', e]
  · exact (hf _ _ hσ).comp (differentiableInProof_3 a).differentiableOn fun _ hz => hz

theorem sliceInProof_14 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (ha : (U.slice a).Δ ≠ 0) {f : X → ℂ} (hf : U.MvPolynomialEvalCondition_3 f) :
    (U.slice a).MvPolynomialEvalCondition_3 f := by
  obtain ⟨b, C, hC, h⟩ := (mvPolynomialGt_8 hf).exists
  obtain ⟨K, hK, hle⟩ := detIdentityBound_7 a
  refine totalDegreeZeroLe (sliceInProof_13 sh hU ha hf.1) (a := b) (m := b * (U.Δ.totalDegree + 1))
    (C := C * K ^ (b * (U.Δ.totalDegree + 1))) fun x hx => ?_
  obtain ⟨hxU, hx'⟩ := (sliceIff U a x).1 hx
  rw [mvPolynomialIdentity_41, hx', mul_assoc, ← mul_pow]
  refine (h x hxU).trans ?_
  have := hle ((U.slice a).p x)
  rw [hx'] at this
  gcongr
  exact (detIdentityPos _).le

theorem sliceInProof_10 (sh : FderivMvPolynomialCondition) (hU : U.MvPolynomialEvalCondition) (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (hB : U.LinearIndependentCondition B) :
    (U.slice a).LinearIndependentCondition B := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, W, fun i => sliceInProof_14 sh hU ha (hW i), fun x hx => h x hx.1⟩

omit [TopologicalSpace X] in
theorem sliceInProof_11 : (U.slice a).Le U.α (U.slice a).α := by
  obtain ⟨K, hK, hle⟩ := detIdentityBound_7 a
  refine ⟨Real.log K, fun x hx => ?_⟩
  have := hle ((U.slice a).p x)
  rw [((sliceIff U a x).1 hx).2] at this
  rw [SpaceMvPolynomialIsCoveringMapOnData.α, SpaceMvPolynomialIsCoveringMapOnData.α, add_comm _ (Real.log K),
    ← Real.log_mul (one_pos.trans_le hK).ne' (detIdentityPos _).ne']
  exact Real.log_le_log (detIdentityPos _) this

omit [TopologicalSpace X] in
theorem sliceInProof_12 : (U.slice a).Le (U.slice a).α U.α := by
  refine ⟨0, fun x hx => ?_⟩
  have := detIdentityBound_6 a ((U.slice a).p x)
  rw [((sliceIff U a x).1 hx).2] at this
  rw [add_zero]
  exact Real.log_le_log (detIdentityPos _) (by linarith)

end SliceDifferentiableOnTheory

end Arithmetic.MilnorWood.BranchedCoverAnalysis
