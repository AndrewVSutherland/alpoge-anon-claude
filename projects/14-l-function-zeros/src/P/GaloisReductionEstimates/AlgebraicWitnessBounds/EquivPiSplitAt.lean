module
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PiSplitAtProdAssocTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

theorem equivPiSplitAt {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type} [∀ γ, Fintype (Γ γ)]
    (X : ∀ γ, MixedSampleSpace → Γ γ) (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) : IsUniformLocal (pairVariables (X x) (X y)) := by
  let y' : {j // j ≠ x} := ⟨y, hxy.symm⟩
  let e : (∀ γ, Γ γ) ≃ (Γ x × Γ y) × ∀ j : {k : {j // j ≠ x} // k ≠ y'}, Γ j :=
    ((Equiv.piSplitAt x Γ).trans
      ((Equiv.refl (Γ x)).prodCongr (Equiv.piSplitAt y' fun j : {j // j ≠ x} => Γ j))).trans
      (Equiv.prodAssoc _ _ _).symm
  have h := ExportDependsOnTheory.submoduleIndep hX e
  exact ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o => (e fun γ => X γ o).2) h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.PiSplitAtProdAssocTheory
