import P.NumberFieldHouses.EffectiveCurveHeights.MvPolynomialTotalDegreeCondition

namespace Arithmetic.D

def BlockSizeComputableCondition_2 : Prop :=
  ∀ (B blockSizeImpl : ℕ → ℕ) (continuousGtFderiv : ℕ → ℕ → ℕ → ℕ), Computable B → Computable blockSizeImpl →
    Computable (fun q : ℕ × ℕ × ℕ => continuousGtFderiv q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ × ℕ => MvPolynomialTotalDegreeCondition_5 B blockSizeImpl continuousGtFderiv q.1 q.2.1 q.2.2)

end Arithmetic.D
