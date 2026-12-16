module
public import P.EllipticGaloisImages.ProductFormula.NumberFieldPrimeCondition
public import P.EllipticGaloisImages.JInvariantRadicals.PrimeZModCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.CorollariesCondition

@[expose] public section

namespace Corollaries

theorem realCondition_4 (argumentInProof_68 : DenCofCondition) (liftInProof_39 : PrimeZModCondition_14)
    (argumentInProof_42 : RealConditionCondition_4) (argumentInProof_2 : RealConditionCondition_2) (hRootInProof_5 : NumberFieldPrimeCondition_3)
    (hTop : CorollariesCondition_27) : NumberFieldWeierstrassCurveCondition_11 :=
  have hL : RealCondition := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := argumentInProof_68 p t hp ht
    exact liftInProof_39 p t N₀ m₀ c F hp ht h
  hTop hRootInProof_5 (argumentInProof_2 hL) (argumentInProof_42 hL).1

def CorollariesCondition_72 : Prop :=
  NumberFieldWeierstrassCurveCondition_11 → NumberFieldWeierstrassCurveCondition_8 → NumberFieldWeierstrassCurveCondition_23 → NumberFieldPrimeCondition_5 →
    NumberFieldWeierstrassCurveCondition_35 → NumberFieldWeierstrassCurveCondition_14 → NumberFieldWeierstrassCurveCondition_24

end Corollaries
