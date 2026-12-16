import P.ShafarevichVarieties.GoodReductionOfForms.ArithmeticAction
import P.ShafarevichVarieties.GoodReductionOfForms.TrivSqZeroExtAevalEquiv

theorem SmoothHypersurfaces.smoothHypersurfaces_34 : SmoothHypersurfaces.CharZeroIsAlgebraicCondition := fun _ _ _ _ _ _ =>
  ⟨fun _ _ => ⟨fun a D h => SmoothHypersurfaces.BallSigCondition.valuationBound_4 D h a, SmoothHypersurfaces.BallSigCondition.vanishingIdealIff⟩, fun _ _ => SmoothHypersurfaces.BallSigCondition.evalIdentity_3, fun _ _ _ _ _ => ⟨SmoothHypersurfaces.BallSigCondition.up, fun _ _ _ => SmoothHypersurfaces.BallSigCondition.mprInProof⟩⟩
