import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.DetLog

open MeasureTheory Metric Filter Topology Arithmetic Arithmetic.Hyperbolic

namespace ProjectiveVarieties
open OfRealLeCoeAddHaarBallCenterTheory

theorem qualitativeNaturalAbc_9 : ExplicitBoundsAndL2Inputs → SpaceNNRealCondition_3 := fun z n Z h hh hb => by
  obtain ⟨Ω, root, a, ⟨o, -⟩, comapInProof, m, tb⟩ := z.existsElimMulComm n Z
  obtain ⟨-, s2, s3Impl⟩ := z.openPartialHomeomorphEqTarget n 0 0 Z Fin.elim0
  obtain ⟨a', ha⟩ := s3Impl.exists
  have gp : ∀ a, ∀ q ∈ Z.pts, 0 < Z.completionIdentity a q.1 := fun a q h =>
    pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (add_pos_of_pos_of_nonneg two_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)) _
  have isTranscendenceBasisInProof_33 := fun p (hp : p ∈ Z.pts) => tb p hp p.2 (by simpa using gp a p hp)
  obtain ⟨g, σ, hσ, dg, lim⟩ := (z.birationalInProof (n + 1) Ω o).2 (fun k q => h k (Fin.tail q, root q)) fun q hq => by
    obtain ⟨-, -, t, s, e, -⟩ := ha _ (m q hq).1
    have ackBound_4 := gp a' _ (m q hq).1
    obtain ⟨r, tendstoGtAtTop, B, hB⟩ := hb _ t s _ (mem_ball_self ackBound_4)
    exact detLog (o.mem_nhds hq) comapInProof.continuousOn (fun q hq => (m q hq).1) (s2 _ (m q hq).1 _ t s (mem_ball_self ackBound_4) e) ackBound_4 tendstoGtAtTop (fun i => hh i _ t s)
      (fun i => ((z.birationalInProof n _ isOpen_ball).1 _ (hh i _ t s)).2) hB
  refine ⟨fun p => g (Fin.cons p.2 p.1), σ, hσ, fun U t s => dg.comp (differentiableOnCons s.2.1) fun ξ hξ => (isTranscendenceBasisInProof_33 _ (s.2.2 ξ hξ)).1, fun p hp => ?_⟩
  have := lim.tendsto_at (isTranscendenceBasisInProof_33 p hp).1
  simpa only [(isTranscendenceBasisInProof_33 p hp).2, Fin.tail_cons] using this

end ProjectiveVarieties
