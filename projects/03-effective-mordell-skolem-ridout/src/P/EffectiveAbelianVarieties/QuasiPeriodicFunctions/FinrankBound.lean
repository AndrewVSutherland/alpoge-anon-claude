import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AlgebraicNumberSetting

open CategoryTheory AlgebraicGeometry MonObj

structure OverSpecGrpGaloisData (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] OverSpecGrpGaloisData.grp OverSpecGrpGaloisData.proper OverSpecGrpGaloisData.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : OverSpecGrpGaloisData F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev OverSpecGrpGaloisData.MvPolynomialAevalCondition (A : OverSpecGrpGaloisData F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def MatrixAlgCondition {A : OverSpecGrpGaloisData F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.MvPolynomialAevalCondition i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def finrankBound {k M : snocLast} (h : k ≤ M) : DualCondition M →* DualCondition k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end AlgebraicNumberSetting
