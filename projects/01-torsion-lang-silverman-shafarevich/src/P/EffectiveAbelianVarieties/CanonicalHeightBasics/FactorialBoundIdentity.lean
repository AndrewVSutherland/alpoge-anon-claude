import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.InlInrDet
set_option autoImplicit false

theorem CanonicalHeights.P.factorialBoundIdentity : CanonicalHeights.NumberFieldSubringCondition_4 := by
  intro K _ A e ε g Ω j hε t
  obtain ⟨M, i, X, π, h1, h2, h3⟩ := ThetaConstants.repEqZero.existsNumberField_3 t hε
  exact ⟨M, i, X, π, h2, h1, h3⟩
