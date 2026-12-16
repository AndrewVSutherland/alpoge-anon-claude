import P.EffectiveAbelianVarieties.ThetaValueIntegrality.LocalRing

namespace ExplicitAbelianVarieties

open GaloisIsCommMonObjOfIsProperOfTheory NumberField CategoryTheory AlgebraicGeometry

def GrpOverCondition {K : snocLast} [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (localRingImpl w)))), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (specMapImpl (localRingImpl w).subtype)).mapGrp.obj G)

def NumberFieldCondition_29 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K), MvPolynomialSubtypeCondition A w ↔ GrpOverCondition A w

end ExplicitAbelianVarieties
