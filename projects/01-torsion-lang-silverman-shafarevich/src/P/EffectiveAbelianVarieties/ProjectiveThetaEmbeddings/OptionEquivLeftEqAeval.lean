import P.EffectiveAbelianVarieties.EtaleCoordinates.GrpOver
import P.EffectiveAbelianVarieties.EtaleCoordinates.QuotientAddGroupRightInverseSurjInv
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AddGroupDiscreteTopology
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.AddGroupBasicOpenTheory
open CategoryTheory AlgebraicGeometry
open AlgebraicNumberSetting (OverSpecGrpGaloisData snocLast AlgebraicNumbers)
open ThetaConstants.repEqZero (EncArrTopEncData cjImpl)

theorem evalEqMatrix {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : OverSpecGrpGaloisData K) {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i')
    (P : AllData.Pt A i) {U : A.X.left.Opens} (m : ⊤ ≤ P.xIdentity_2 ⁻¹ᵁ U) :
    ⊤ ≤ (AllData.Pt.map A ψ h P).xIdentity_2 ⁻¹ᵁ U ∧ ∀ s, AllData.ev (AllData.Pt.map A ψ h P).xIdentity_2 U s = ψ (AllData.ev P.xIdentity_2 U s) := by
  rw [AllData.xIdentityEqSpecMap_2]
  exact AllData.hSubmoduleZModEqLeAddLeft.depEqEval m ψ

theorem algebraMapIdentity_4 {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} (P : EncArrTopEncData A e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z), cjImpl A (fun z _ => k z) P = P) :
    ∃ P' : AllData.MatrixMvPolynomialMatrixZeroLocus A, AllData.Pt.map A e rfl P' = P := by
  obtain ⟨y, hy⟩ := ThetaConstants.repEqZero.specMapEqY e P.xIdentity_2 fun σ k => (AllData.xIdentityEqSpecMap_2 A _ _ P).symm.trans (congrArg AllData.Pt.xIdentity_2 (h σ k))
  have := ThetaConstants.repEqZero.epiSpecMap e
  have w : y ≫ A.X.hom = AllData.specMapImpl (algebraMap K AlgebraicNumbers) := aevalIdentity_5 (algebraMap K AlgebraicNumbers) e A.X.hom y ((congrArg (· ≫ A.X.hom) hy).trans (Over.w P.hom))
  let P' : AllData.MatrixMvPolynomialMatrixZeroLocus A := Additive.ofMul (Over.homMk (U := AllData.spec (algebraMap K AlgebraicNumbers)) (V := A.X) y w)
  exact ⟨P', AllData.Pt.ext ((AllData.xIdentityEqSpecMap_2 A e rfl P').trans hy)⟩

theorem aevalEqOptionEquivLeft {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ P ⁻¹ᵁ U) : AllData.ev P U 1 = 1 :=
  (dif_pos h).trans (ackMembership P U h)

theorem optionEquivLeftEqAeval_2 {R : Type} [Field R] {Y : Scheme.{0}} (P : Spec (.of R) ⟶ Y) {U U' : Y.Opens} (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) (n : AllData.ev P U s ≠ 0)
    (e : U ⊓ U' = Y.basicOpen s) : ⊤ ≤ P ⁻¹ᵁ U' :=
  (ringHomIffBind P U').2 ((e.ge.trans inf_le_right) ((ringHomIffBind P _).1 (linearIndependentMemSubmodule P U h s fun z => n ((dif_pos h).trans z))))

end CanonicalHeights.P.AddGroupBasicOpenTheory
