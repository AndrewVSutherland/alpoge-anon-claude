import P.TranscendenceValuations.ValuationIntegrality.CenterInvariant
set_option autoImplicit false

noncomputable section
namespace UniformPoints.ComputableAdjoinTheory
open IntermediateField GT Set MvPolynomial
theorem degreeEqValuation (singleIdentity_5 : UniformPoints.UniformBoundsSubringCondition) : UniformPoints.GeneralPositionCountCondition := by
  rintro le ⟨G, cG, hG⟩ ⟨G', computableInProof_144, hG'⟩
  obtain ⟨c, cc, lc, hc⟩ := centerInvariant le
  obtain ⟨m, cm, hm⟩ := le
  refine ⟨⟨_, coeffIdentity_3 cm, fun n w hw k K _ _ _ _ z D aMemIntermediateField gt tb du => ?_⟩, ⟨_, cG.comp cc, fun k L _ _ _ _ _ σ N X ξ l addBound_2 ge top => ?_⟩,
    ⟨_, computableInProof_144.comp cc, fun k L _ _ _ _ _ σ N X ξ l addBound_2 ge top W _ _ gt => isTranscendenceBasisEqTrdeg fun j => ?_⟩⟩
  · have g := singleIdentity_5 k K gt.1 (Fin n) z D ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩ aMemIntermediateField (m n) (hm n).1
      ((hm n).2 k K aMemIntermediateField (tb.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)).le gt) w (by rwa [Fintype.card_fin])
    refine top_unique ((Eq.ge g).trans (adjoin.mono _ _ _ ?_))
    rintro _ ⟨a, p, b, q, rfl⟩
    exact ⟨a, b, UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.idealMemAdjoin (UniformBounds.submoduleIff_5.1 p), UniformPoints.AdjoinLeIffRestrictTotalDegreeTheory.idealMemAdjoin (UniformBounds.submoduleIff_5.1 q), rfl⟩
  · exact (encard_le_encard fun W gt => hc σ N l ξ W.val (fun _ => top.ge mem_top) gt).trans (hG k L (c σ) N X ξ (l.trans (lc σ)) (aevalEqRange (lc σ) addBound_2) ge top)
  · exact hG' k L (c σ) N X ξ (l.trans (lc σ)) (aevalEqRange (lc σ) addBound_2) ge top W (hc σ N l ξ j (fun _ => top.ge mem_top) gt)
end UniformPoints.ComputableAdjoinTheory
