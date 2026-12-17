import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry NumberField Neron

def IntermediateFieldAlgebraicClosure_33 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (A : AbelianVariety K)
  (O : ValuationSubring K) (G : GroupScheme O), IsProper G.X.hom → Flat G.X.hom →
    Nonempty (Grp.mk A.toOver ≅ baseChangeImpl O.subtype G) → GeometricallyConnected G.X.hom

def IntermediateFieldAlgebraicClosure_20 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety K)
  (𝒩 : SmoothModel A (𝓞 K)) (law : GrpObj (Over.mk 𝒩.hom)), IsProper 𝒩.hom → MeasureMassUnivIntegrableData 𝒩 law →
    GeometricallyIntegral 𝒩.hom ∧ HasSemiabelianReduction 𝒩

def CMFieldPropertiesCondition_11 : Prop := NumberFieldIsAlgClosureCondition → SchemeSpecCondition → SplitToriAbelianSemiabelian → IntermediateFieldAlgebraicClosure_33 → IntermediateFieldAlgebraicClosure_20

end Arithmetic.AbelianHeights.Semiabelian
