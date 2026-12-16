import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.TrdegIntermediateFields.Submodule
import P.TranscendenceValuations.ResidueMaps.IsTranscendenceBasisMulRightComm
set_option autoImplicit false

namespace UniformPoints.IsTranscendenceBasisMulLeMulTheory.C
open UniformPoints.C

theorem rangeIdentity_19 (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ]
    [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (f : UniformBounds.subringInProof_4 z D) (μ : ValuationSubring K → ℕ) (a b : ℕ) :
    submoduleInProof_30 D μ a * submoduleInProof_30 D μ b ≤ submoduleInProof_30 D μ (a + b) :=
  have r := fun m => ((uniformPoints_9 k K f.fg σ z D f).1 μ m).1
  Submodule.mul_le.2 fun _ p _ q => (r _ _).2 (by simpa only [mul_one] using subalgebraGtMul_2 uniformBounds_4 f ((r _ _).1 p) ((r _ _).1 q))

theorem addLeCard (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (subMembership : UniformBounds.SubringSubCondition) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) : UniformPoints.C.ValuationSubringContainsSpecial := by
  rintro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top f' μ l singleMembership ⟨analyticAtInProof, u, g, tb, n, hg⟩
  have r := (uniformPoints_9 k K f.fg σ z D f).1 μ
  have h := low fun a m => ((r l).1 _).1 (hg a m)
  obtain ⟨c, c0, hc⟩ := zMemSubmodule uniformBounds_4 f vEqZero uniformBounds_2 tb n h
  obtain ⟨S, hS⟩ := f.fg
  obtain ⟨d, d0, L, hd⟩ := den uniformBounds_4 f subMembership tb n h (Subtype.val : S → K)
  exact ⟨fun c c' => ⟨intermediateFieldEqTop_2 (fun a => (r a).2.1 singleMembership) c, mulNotMemNonunits (rangeIdentity_19 uniformPoints_9 uniformBounds_4 f μ) c c'⟩, integralIdentity (rangeIdentity_19 uniformPoints_9 uniformBounds_4 f μ) (((r 0).1 _).2 g0Impl)
    (fun a => (r a).2.1 singleMembership) (algebraicIndependentEqZero f.tb f'.tb.1) top analyticAtInProof tb.1 n c0 d0 hg (((r _).1 _).2 hc) hS fun a m =>
      ((r _).1 _).2 (hd a (m.imp_right fun q => ⟨⟨a, q⟩, rfl⟩))⟩

end UniformPoints.IsTranscendenceBasisMulLeMulTheory.C
