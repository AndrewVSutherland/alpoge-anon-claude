module
public import P.ThetaIntegralModels.JacobianMinorPatches.AlgebraMapCondition

public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition PDerivationLifts

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K] {y : ι → K}

private theorem mulIdentity_638 (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    (((valInvSubtype B hy o a * (valInvSubtype B hy o c)⁻¹ : (submoduleLeSum B y)ˣ) : submoduleLeSum B y) : K) =
      y a / y c :=
  div_mul_div_cancel₀ (hy o)

private theorem subalgebraEqChart (hy : ∀ a, y a ≠ 0) (o c : ι) :
    (subalgebraInProof_24 B (valInvSubtype B hy o) c).map (submoduleLeSum B y).val = chartImpl B y c := by
  rw [subalgebraInProof_24, AlgHom.map_adjoin, ← Set.range_comp, chartImpl]
  congr 1
  exact congrArg Set.range (funext fun a => mulIdentity_638 hy o a c)

theorem injectiveSubtype_2 : ChartAdjoinCondition := by
  intro B K ι _ _ _ y hy o
  have hinj : Function.Injective (submoduleLeSum B y).val := Subtype.val_injective
  refine ⟨fun c v => ?_, ?_, fun c hc => ?_⟩
  · rw [← subalgebraEqChart hy o c, Subalgebra.mem_map]
    exact ⟨fun hvImpl => ⟨v, hvImpl, rfl⟩, fun ⟨w, hw, hwv⟩ => hinj hwv ▸ hw⟩
  · refine Subalgebra.map_injective hinj ?_
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
    refine le_antisymm (Algebra.adjoin_le fun _ ⟨v, _, hvImpl⟩ => hvImpl ▸ v.2) (Algebra.adjoin_le ?_)
    rintro _ ⟨⟨a, c⟩, rfl⟩
    simp only [SetLike.mem_coe]
    rw [← mulIdentity_638 (B := B) hy o a c]
    exact mul_mem (Algebra.subset_adjoin ⟨_, .inl ⟨a, rfl⟩, rfl⟩)
      (Algebra.subset_adjoin ⟨_, .inr ⟨c, rfl⟩, rfl⟩)
  · exact Algebra.FormallySmooth.of_equiv
      ((Subalgebra.equivMapOfInjective _ _ hinj).trans
        (Subalgebra.equivOfEq _ _ (subalgebraEqChart hy o c))).symm

end Arithmetic.AbelianHeights.MinorPatches
