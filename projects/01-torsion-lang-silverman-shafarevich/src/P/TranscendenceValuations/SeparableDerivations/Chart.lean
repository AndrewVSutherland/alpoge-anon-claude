import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis
import P.TranscendenceValuations.SeparableDerivations.DivXProdUpdateOfMem
set_option autoImplicit false

namespace UniformBounds.ProdEqMulProdSdiffSingletonOfMemTheory

theorem chartImpl : UniformBounds.ValuationSubringOverCondition_4 := by
  intro F K _ _ _ _ _ κ _ _ z D isHomogeneousIdentity O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := sMemEval isHomogeneousIdentity.tb isHomogeneousIdentity.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end UniformBounds.ProdEqMulProdSdiffSingletonOfMemTheory
