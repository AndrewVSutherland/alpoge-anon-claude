module
public import P.ThetaIntegralModels.JacobianMinorPatches.SubmonoidIsLocalizationCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct

theorem smoothOfEquiv : ArithmeticAbelianHeightsCondition_45 := by
  intro hloc A B K ι _ _ _ _ _ _ _ M _ y
  refine ⟨fun c _ ↦ ?_, fun L _ _ _ _ hreg a c ↦ ?_, fun L _ c x e he ↦ ?_⟩
  · exact Algebra.Smooth.of_equiv (hloc A B K ι M y c).choose
  · obtain ⟨f, hf⟩ := hloc A B K ι M y c
    let g : L ⊗[B] chartImpl B y c ≃ₐ[B] L ⊗[A] chartImpl A y c :=
      (Algebra.TensorProduct.congr AlgEquiv.refl f.symm).trans
        (Algebra.TensorProduct.cancelBaseChange A B B L _)
    have infinitePlaceInProof_41 : f.symm ⟨_, chartMembership y a c⟩ = (1 : B) ⊗ₜ ⟨_, chartMembership y a c⟩ := by
      rw [AlgEquiv.symm_apply_eq]
      exact Subtype.ext (hf ⟨_, chartMembership y a c⟩).symm
    have hg : g.symm ((1 : L) ⊗ₜ ⟨_, chartMembership y a c⟩) =
        (1 : L) ⊗ₜ[B] (⟨_, chartMembership y a c⟩ : chartImpl B y c) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [g, infinitePlaceInProof_41]
    rw [← hg, ← MulEquivClass.map_nonZeroDivisors g.symm]
    exact Submonoid.mem_map_of_mem _ (hreg a c)
  · obtain ⟨f, -⟩ := hloc A B K ι M y c
    let : Algebra A L := (x.comp (algebraMap A B)).toAlgebra
    let xA : B →ₐ[A] L := { x with commutes' := fun _ ↦ rfl }
    let eA : chartImpl A y c →ₐ[A] L := { e with commutes' := he }
    refine ⟨(Algebra.TensorProduct.productMap xA eA).toRingHom.comp f.symm.toRingHom,
      fun b ↦ ?_⟩
    simp [Algebra.TensorProduct.algebraMap_apply, xA, eA]

end Arithmetic.AbelianHeights.MinorPatches
