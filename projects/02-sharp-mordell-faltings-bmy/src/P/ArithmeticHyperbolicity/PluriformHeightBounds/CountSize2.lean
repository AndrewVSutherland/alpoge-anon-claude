import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition

open Arithmetic.V.SchemeSetting

namespace Arithmetic.GeneralTypeModels

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : Model L K}

def ModelCountSizeEqnData.countSize (Δ : ModelCountSizeEqnData X) : BombieriLang.ModelCountSizeEqnData X :=
  ⟨Δ.count, Δ.size, Δ.eqn, Δ.deg, Δ.level, Δ.weight, Δ.valuePos_15, Δ.homogeneous, Δ.proper⟩

theorem ModelCountSizeEqnData.countSizeIff (Δ : ModelCountSizeEqnData X) {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) :
    Δ.IndependentRatiosValuationSubring m τ f ↔ Δ.countSize.IndependentRatiosValuationSubring m τ f := Iff.rfl

end Arithmetic.GeneralTypeModels
