import P.EffectiveAbelianVarieties.ComplexUniformization.DepCondition
import P.EffectiveAbelianVarieties.ComplexUniformization.ModelConditionCongr
import P.EffectiveAbelianVarieties.ComplexUniformization.NontrivialTensorProduct
import P.EffectiveAbelianVarieties.AnalyticCones.XIdentityEqSpecMap

namespace AllData.R1Impl

open AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : snocLast} {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F}

noncomputable abbrev grpOver (A : OverSpecGrpGaloisData K) : Scheme.{0} :=
  pullback A.X.hom (specMapImpl (algebraMap K AlgebraicNumbers))

instance : IsIntegral (grpOver A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def additiveOfMul (x : spec a ⟶ A.X) : Pt A a := Additive.ofMul x

theorem ringHomEqAlgebraMap (K : snocLast) : (RingHom.id AlgebraicNumbers).comp (algebraMap K AlgebraicNumbers) = algebraMap K AlgebraicNumbers := rfl

noncomputable def freeAlgebraLePow (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (P : Pt A a) :
    Spec (.of Ω) ⟶ grpOver A :=
  pullback.lift P.xIdentity_2 (specMapImpl e) (by rw [MvPolynomialAlgebraicNumbers.xIdentityEqSpecMap, MvPolynomialAlgebraicNumbers.specMapIdentity_2, ha])

@[reassoc] theorem pullbackEqXIdentity (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (P : Pt A a) :
    freeAlgebraLePow e ha P ≫ pullback.fst _ _ = P.xIdentity_2 := pullback.lift_fst _ _ _

@[reassoc] theorem pullbackEqSpecMap (e : AlgebraicNumbers →+* Ω) (ha : e.comp (algebraMap K AlgebraicNumbers) = a) (P : Pt A a) :
    freeAlgebraLePow e ha P ≫ pullback.snd _ _ = specMapImpl e := pullback.lift_snd _ _ _

theorem specMapIdentity_5 (R : Type) [CommRing R] : specMapImpl (RingHom.id R) = 𝟙 _ := by simp [specMapImpl]

variable {φ φ' : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgebraicNumbers))

noncomputable def elimBound_3 {e : AlgebraicNumbers →+* Ω} (ha : e.comp (algebraMap K AlgebraicNumbers) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = specMapImpl e) :
    spec a ⟶ Over.mk (t ≫ specMapImpl (algebraMap K AlgebraicNumbers)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = specMapImpl a
    rw [reassoc_of% hs, MvPolynomialAlgebraicNumbers.specMapIdentity_2, ha])

end Add

end AllData.R1Impl
