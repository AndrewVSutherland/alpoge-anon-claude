import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.Invariant
import P.EffectiveAbelianVarieties.EtaleCoordinates.EtaleCoordinates

namespace AllData

open CategoryTheory AlgebraicGeometry NumberField AlgebraicNumberSetting
variable {K F M : snocLast}

theorem xIdentityEqSpecMap_2 {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : OverSpecGrpGaloisData K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : Pt A i) :
    (Pt.map A ψ h P).xIdentity_2 = specMapImpl ψ ≫ P.xIdentity_2 := rfl

theorem injectiveInProof_3 {K R R' : Type} [Field K] [Field R] [Field R'] (A : OverSpecGrpGaloisData K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (Pt.map A ψ h) := by
  intro P Q e
  have : Flat (specMapImpl ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMapImpl ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMapImpl ψ)
  exact Pt.ext ((cancel_epi (specMapImpl ψ)).mp (congrArg Pt.xIdentity_2 e))

theorem pIdentity_3 (h : IsAlgClosedCardCondition) {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {e : AlgebraicNumbers →+* ℂ}
    (he : e.comp (algebraMap K AlgebraicNumbers) = σ) {n : ℕ} (hn : n ≠ 0) {P : Pt A σ} (hP : n • P = 0) :
    ∃ Q : MatrixMvPolynomialMatrixZeroLocus A, Pt.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := MatrixMvPolynomialMatrixZeroLocus A) n).ker → (nsmulAddMonoidHom (α := Pt A σ) n).ker :=
    fun Q => ⟨Pt.map A e he Q.1, by
      show n • Pt.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A AlgebraicNumbers (algebraMap K AlgebraicNumbers) n hn
  have : Finite (nsmulAddMonoidHom (α := Pt A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (injectiveInProof_3 A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem strictMonoEqValuation : Nonempty (AlgebraicNumbers →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)⟩

theorem aMemRange [NumberField K] {z : AlgebraicNumbers} (h : ∀ g : DualCondition K, g.1 z = z) : z ∈ K := by
  have := C2Impl.detIdentityLeM K
  have h1 : z ∈ (⊥ : IntermediateField K AlgebraicNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : OverSpecGrpGaloisData K} {B : OverSpecGrpGaloisData F} {C : OverSpecGrpGaloisData M} {a : EtaleCoordinates A} {b : EtaleCoordinates B} {c : EtaleCoordinates C}
end AllData
