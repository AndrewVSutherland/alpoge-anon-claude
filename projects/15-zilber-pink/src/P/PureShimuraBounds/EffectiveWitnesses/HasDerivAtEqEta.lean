import P.PureShimuraBounds.EffectiveWitnesses.DifferentiableOnMetricCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.PureShimuraBounds.EffectiveWitnesses.DynamicalSetting

theorem PureShimuraBounds.J.hasDerivAtEqEta {F : J.Sc} {S : PureShimura.EvenAevalIdentityValuationData} (g : submoduleCompletion F) (h : M.NumberFieldPrimeCondition F S) : X.NumberFieldPrimeCondition F S := fun D R s e =>
  (h D R s e).imp fun _ c => ⟨c.1, D.n, s.2.1.1.trans (J.idLeG g R), c.2⟩
