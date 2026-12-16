import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

variable {M : Type} [Field M] [NumberField M]

private noncomputable def additiveInProof : Additive (𝓞 M)ˣ ≃+ Additive (subgroupInProof_41 M) :=
  MulEquiv.toAdditive (MonoidHom.ofInjective (f := Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M))
    (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 M) M)))

private instance instAdditive : Module.Finite ℤ (Additive (subgroupInProof_41 M)) :=
  Module.Finite.equiv (additiveInProof (M := M)).toIntLinearEquiv

private theorem finrankEqCard_11 :
    Module.finrank ℤ (Additive (subgroupInProof_41 M)) = Fintype.card (InfinitePlace M) - 1 := by
  rw [← (additiveInProof (M := M)).toIntLinearEquiv.finrank_eq, NumberField.Units.finrank_eq]
  rfl

theorem torsionAdditive : Finite (AddCommGroup.torsion (Additive (subgroupInProof_41 M))) := by
  refine Finite.of_injective (β := NumberField.Units.torsion M)
    (fun x => ⟨Additive.toMul ((additiveInProof (M := M)).symm x.1), ?_⟩) ?_
  · have h0 : IsOfFinAddOrder x.1 := x.2
    have h : IsOfFinAddOrder ((additiveInProof (M := M)).symm x.1) :=
      (additiveInProof (M := M)).symm.toAddMonoidHom.isOfFinAddOrder h0
    exact isOfFinAddOrder_ofMul_iff.mp h
  · intro x y hxy
    have h := congrArg (fun z : NumberField.Units.torsion M => Additive.ofMul z.1) hxy
    simp only [ofMul_toMul] at h
    exact Subtype.ext ((additiveInProof (M := M)).symm.injective h)

private theorem finrankEqCard_12 (W : Type) [Fintype W] [Nonempty W] :
    Module.finrank ℤ (addSubgroupInProof_24 W) = Fintype.card W - 1 := by
  classical
  let s : (W → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' (fun f : W → ℤ => ∑ x, f x) fun f g => by
    simp [Finset.sum_add_distrib]).toIntLinearMap
  have hs : Function.Surjective s := by
    intro n
    obtain ⟨w⟩ := ‹Nonempty W›
    refine ⟨Pi.single w n, ?_⟩
    simp [s]
  have h1 := (LinearMap.ker s).finrank_quotient_add_finrank
  rw [(s.quotKerEquivOfSurjective hs).finrank_eq, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  have hk : (LinearMap.ker s).toAddSubgroup = addSubgroupInProof_24 W := by
    ext f
    simp [s, addSubgroupInProof_24]
  have e : addSubgroupInProof_24 W ≃+ LinearMap.ker s := AddEquiv.addSubgroupCongr hk.symm
  rw [e.toIntLinearEquiv.finrank_eq]
  omega

theorem rangeTorsion (ψ : addSubgroupInProof_24 (InfinitePlace M) →+ Additive (subgroupInProof_41 M))
    (hψ : ∀ f, IsOfFinAddOrder (ψ f) → f = 0) :
    (ψ.range ⊔ AddCommGroup.torsion (Additive (subgroupInProof_41 M))).FiniteIndex := by
  have hinj : Function.Injective ψ.toIntLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact hψ f (by simp only [AddMonoidHom.coe_toIntLinearMap] at hf; rw [hf]; exact IsOfFinAddOrder.zero)
  let N := LinearMap.range ψ.toIntLinearMap
  have hN : Module.finrank ℤ N = Module.finrank ℤ (Additive (subgroupInProof_41 M)) := by
    rw [← (LinearEquiv.ofInjective _ hinj).finrank_eq, finrankEqCard_12, finrankEqCard_11]
  have hq := N.finrank_quotient_add_finrank
  rw [hN] at hq
  have hq0Impl : Module.finrank ℤ (Additive (subgroupInProof_41 M) ⧸ N) = 0 := by omega
  have hfin : Finite (Additive (subgroupInProof_41 M) ⧸ N) :=
    Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.mp hq0Impl)
  have hR : N.toAddSubgroup = ψ.range := by
    ext x
    simp [N]
  have hfin' : Finite (Additive (subgroupInProof_41 M) ⧸ N.toAddSubgroup) := hfin
  rw [hR] at hfin'
  have : ψ.range.FiniteIndex := (AddSubgroup.finiteIndex_iff_finite_quotient).mpr hfin'
  exact AddSubgroup.finiteIndex_of_le le_sup_left

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
