import P.ShafarevichVarieties.HormanderL2Estimates.QualitativeNaturalAbc8
import P.ShafarevichVarieties.HormanderL2Estimates.Chart
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties

theorem qualitativeNaturalAbc_8 : ExplicitBoundsAndL2Inputs → CharZeroIntermediateFieldCondition_19 := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, finsuppStrictBound, wn, matrixInProof_104, h⟩ := ExistsEquivFinIsTranscendenceBasisTheory.intermediateFieldIdentity x fg hx
  obtain ⟨n, τ, tb⟩ := ExistsEquivFinIsTranscendenceBasisTheory.valuationEqOne_4 fg
  obtain ⟨Y, H⟩ := z.logInProof_20 E L ⟨M, w, finsuppStrictBound, wn, matrixInProof_104⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, ExistsEquivFinIsTranscendenceBasisTheory.chartImpl Y.adjoin_x Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end ProjectiveVarieties
