module

public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T : Type} [CommRing B] [Algebra B K] [CommRing T] [Algebra B T]

private theorem coordEqIteratedPreimage (β : Fin F.order → F.carrierInProof_3) :
    ∏ i, (coordInProof_4 F B T (β i) : T ⊗[B] submoduleLeSum B F.coord) =
      (1 : T) ⊗ₜ[B] iteratedPreimage_2 B F.coord F.origin F.order
        ⟨depInProof_12 F.coord β, depMemIteratedPreimage _ _ _⟩ := by
  have h : iteratedPreimage_2 B F.coord F.origin F.order
      ⟨depInProof_12 F.coord β, depMemIteratedPreimage _ _ _⟩ =
        ∏ i, (valInvSubtype B F.valueNeZero_16 F.origin (β i) : submoduleLeSum B F.coord) := by
    apply Subtype.ext
    simp [iteratedPreimage_2, valInvSubtype, depInProof_12, Finset.prod_div_distrib]
  rw [h, ← Algebra.TensorProduct.includeRight_apply, map_prod]
  rfl

theorem hformHgood : ArithmeticAbelianHeightsCondition_342 := by
  intro hform hnInProof R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hgood hstdImpl hmarkImpl A _ x hUnivGtGood
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := π.exists_point A (x.comp (algebraMap B T))
    obtain ⟨e', heImpl⟩ :=
      hnInProof B K F.carrierInProof_3 T A F.coord F.valueNeZero_16 F.origin x e hgood.2.1 he
    have hchart : 𝒟.chartImpl 𝒟.origin = subalgebraInProof_24 T (coordInProof_4 F B T) F.origin := by
      rw [hstdImpl.2.2.2.1, hstdImpl.2.2.2.2.2.1]
    refine ⟨e'.comp (Subalgebra.equivOfEq _ _ hchart : _ →+* _), fun w => ?_⟩
    simpa using heImpl w
  · obtain ⟨β, hβ⟩ := π.independent A (x.comp (algebraMap B T)) hUnivGtGood
    refine ⟨β, ?_⟩
    convert hβ using 1
    funext b ⟨E, j, l⟩
    exact congrArg x (hform R K g F B T π 𝒟 μ hstdImpl hmarkImpl _ _
      ((hmarkImpl.1 (β b)).trans (coordEqIteratedPreimage (β b))) E j l)

end Arithmetic.AbelianHeights.MinorPatches
