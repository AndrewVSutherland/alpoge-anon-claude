import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound

namespace AllData

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain AlgebraicNumberSetting
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMapImpl (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMapImpl i)

noncomputable def specInProof_8 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMapImpl ψ) (by
    simp only [Over.mk_hom, specMapImpl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def Pt (A : OverSpecGrpGaloisData F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : OverSpecGrpGaloisData F) (i : F →+* R) : AddCommGroup (Pt A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def Pt.hom {A : OverSpecGrpGaloisData F} {i : F →+* R} (P : Pt A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def Pt.xIdentity_2 {A : OverSpecGrpGaloisData F} {i : F →+* R} (P : Pt A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem Pt.ext {A : OverSpecGrpGaloisData F} {i : F →+* R} {P Q : Pt A i} (h : P.xIdentity_2 = Q.xIdentity_2) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def Pt.map (A : OverSpecGrpGaloisData F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : Pt A i →+ Pt A i' where
  toFun P := Additive.ofMul (specInProof_8 ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (specInProof_8 ψ h)
  map_add' P Q := MonObj.comp_mul (specInProof_8 ψ h) P.hom Q.hom

noncomputable def dim (A : OverSpecGrpGaloisData F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : snocLast}

abbrev MatrixMvPolynomialMatrixZeroLocus (A : OverSpecGrpGaloisData K) : Type := Pt A (algebraMap K AlgebraicNumbers)

theorem algebraicNumbersEqAlgebraMap (g : DualCondition K) : (g.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (algebraMap K AlgebraicNumbers) = algebraMap K AlgebraicNumbers :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : OverSpecGrpGaloisData K) : DistribMulAction (DualCondition K) (MatrixMvPolynomialMatrixZeroLocus A) where
  smul g P := Pt.map A (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) (algebraicNumbersEqAlgebraMap g) P
  one_smul P := by
    apply Pt.ext
    show specMapImpl (RingHom.id AlgebraicNumbers) ≫ P.xIdentity_2 = _
    simp [specMapImpl]
  mul_smul g h P := by
    apply Pt.ext
    show specMapImpl ((g.1 : AlgebraicNumbers →+* AlgebraicNumbers).comp (h.1 : AlgebraicNumbers →+* AlgebraicNumbers)) ≫ P.xIdentity_2 =
      specMapImpl (g.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ specMapImpl (h.1 : AlgebraicNumbers →+* AlgebraicNumbers) ≫ P.xIdentity_2
    simp [specMapImpl]
  smul_zero g := map_zero (Pt.map A _ (algebraicNumbersEqAlgebraMap g))
  smul_add g := map_add (Pt.map A _ (algebraicNumbersEqAlgebraMap g))

abbrev MatrixSubmoduleArithmeticAction (K : snocLast) := HeightOneSpectrum (𝓞 K)

structure RankMatrixCondition (w : MatrixSubmoduleArithmeticAction K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgebraicNumbers →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgebraicNumbers)‖ < 1

attribute [instance] RankMatrixCondition.prime

def Dv (w : MatrixSubmoduleArithmeticAction K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def dNotMemAdjoin (w : MatrixSubmoduleArithmeticAction K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def ValuationCondition_2 (w : MatrixSubmoduleArithmeticAction K) (g : DualCondition K) : Prop := ∃ E : RankMatrixCondition w, SubalgebraMatrixCondition E.e 1 g.1

variable [NumberField K]
end AllData
