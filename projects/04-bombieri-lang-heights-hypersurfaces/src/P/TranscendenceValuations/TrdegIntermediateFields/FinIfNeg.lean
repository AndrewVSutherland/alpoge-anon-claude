import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.ResidueMaps.ValuationLeOneIffValuation
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IsTranscendenceBasisNotGeTheory.C

theorem selImpl (natDegreeBound : UniformBounds.UpdateSubringCondition) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (uniformBounds_4 : UniformBounds.SubmoduleSubalgebraCondition) (subMembership : UniformBounds.SubringSubCondition) (uniformPoints_9 : UniformPoints.C.SubmoduleSubalgebraCondition_2) (uniformPoints_52 : UniformPoints.C.ValuationSubringMatrixCondition_2) (isAlgClosedDistinct : UniformPoints.C.MulIdentityValuationSubringCondition) : UniformPoints.C.ValuationSubringTranscendental := by
  intro k K _ _ _ _ fg σ _ _ z D f ι _ b μ w l e T singleMembership hb ⟨analyticAtInProof, y, g, tb, g0Impl, hg⟩ ⟨j, tr⟩ hT
  have rr := (uniformPoints_9 k K fg σ z D f).1 μ
  obtain ⟨N, x, 𝒢, pd, fin, pu⟩ := uniformPoints_52 k K fg σ z D f ι b μ w singleMembership hb
  obtain ⟨O, u, i, A, m, t, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := sMemEval f natDegreeBound uniformBounds_2 (b j) tr (fun O n => by_contra fun c => n (by
      have := hb O
      rwa [if_neg fun h => c (h j)] at this)) e T hT _ singleMembership.choose_spec (fun Φ => factorialBound f uniformBounds_4 subMembership analyticAtInProof tb g0Impl fun a s => ((rr l).1 _).1 (hg a s))
    𝒢 (fun O s => let ⟨_, _, _, u, i, v, _⟩ := pd O s; ⟨u, i, v⟩) fin (UniformPoints.C.submoduleInProof_30 D μ) (fun m => (rr m).2.1 singleMembership) (fun m g => ((rr m).1 g).1) pu (UniformPoints.C.mulIdentity k)
    fun O u i T v p s => ((isAlgClosedDistinct k K fg σ).1 O u i T v p s).imp fun _ q => ⟨q.1, q.2, q.2.2.2.2.1⟩
  exact ⟨O, u, i, A, m, t, a1, a2, a3, a4Impl, ackBound_2, ackBound_3 _, a7⟩
end UniformPoints.IsTranscendenceBasisNotGeTheory.C
