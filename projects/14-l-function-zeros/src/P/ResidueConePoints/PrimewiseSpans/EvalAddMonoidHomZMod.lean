module

public import P.WittLinearExtension.TeichmullerWords.EvalEqZero

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem evalAddMonoidHomZMod {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : MixedSampleSpace → 𝔅 → Γ}
    (hZImpl : IsUniformLocal Z) (β : 𝔅) : IsUniformLocal fun ω => Z ω β :=
  ((iffCardSubmoduleIndep (E := fun α ω => Z ω α)).1 hZImpl).1 β

end ArtinLSeries.GaloisConjugateShifts.ToNNRealLeToNNRealConeTheory

