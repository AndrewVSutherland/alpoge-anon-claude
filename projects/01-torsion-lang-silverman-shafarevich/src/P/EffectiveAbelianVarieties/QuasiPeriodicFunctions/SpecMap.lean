import Mathlib

namespace GaloisIsCommMonObjOfIsProperOfTheory

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def submoduleMatrix_2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

abbrev snocLast := IntermediateField ℚ AlgebraicNumbers

noncomputable abbrev DualCondition (k : snocLast) := submoduleMatrix_2 (k : Set AlgebraicNumbers)

def SubalgebraMatrixCondition {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure OverSpecGrpGaloisData (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] OverSpecGrpGaloisData.grp OverSpecGrpGaloisData.proper OverSpecGrpGaloisData.integral

section CharZeroDerivationCondition
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMapImpl (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMapImpl i)

noncomputable def specInProof_8 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMapImpl ψ) (by
    simp only [Over.mk_hom, specMapImpl, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end CharZeroDerivationCondition

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : OverSpecGrpGaloisData F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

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

variable {K : snocLast}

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

def ValuationCondition_2 (w : MatrixSubmoduleArithmeticAction K) (g : DualCondition K) : Prop := ∃ E : RankMatrixCondition w, SubalgebraMatrixCondition E.e 1 g.1

def GaloisCondition (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) (g : DualCondition K) : Prop :=
  ∀ (n : ℕ) (P : MatrixMvPolynomialMatrixZeroLocus A), ¬ Dv w n → n • P = 0 → g • P = P

def MvPolynomialSubtypeCondition (A : OverSpecGrpGaloisData K) (w : MatrixSubmoduleArithmeticAction K) : Prop := ∀ g, ValuationCondition_2 w g → GaloisCondition A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure OpensSurjSurjectiveData {F : snocLast} {X : OverSpecGrpGaloisData F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ Pt X σ) : Prop where
  surj : Function.Surjective u
  differentiableAtGtTop : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).xIdentity_2 V s) {z | ⊤ ≤ (u z).xIdentity_2 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).xIdentity_2 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).xIdentity_2 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end GaloisIsCommMonObjOfIsProperOfTheory
