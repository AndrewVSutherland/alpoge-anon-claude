import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

namespace AllData.MvPolynomialAlgebraicNumbers

open AlgebraicNumberSetting CategoryTheory AlgebraicGeometry Limits MonObj

theorem specMapIdentity_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMapImpl g ≫ specMapImpl f = specMapImpl (g.comp f) := by
  simp only [specMapImpl, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem xIdentityEqSpecMap {A : OverSpecGrpGaloisData K} {i : K →+* R} (P : Pt A i) : P.xIdentity_2 ≫ A.X.hom = specMapImpl i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : snocLast}
end AllData.MvPolynomialAlgebraicNumbers
