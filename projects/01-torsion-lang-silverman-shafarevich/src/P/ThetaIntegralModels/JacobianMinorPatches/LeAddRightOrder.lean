module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.MinorPatches

open MvPolynomial Arithmetic.CharZeroOpensCondition TensorProduct PDerivationLifts

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : OpenFrameMemberRedData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : GenData F B} {𝒟 : OrderCoordCarrier F B T}

private theorem orderIffLinearMap (hT : OriginOrderCondition F B T) (hMinpolyIdentity_4 : π.BaseAlgebraMapCondition 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] submoduleLeSum B F.coord) :
    z ∈ 𝒟.specialisesLeLogHeight m ↔ z ∈ LinearMap.range (iteratedPreimageCoord F B T m) := by
  obtain ⟨-, -, -, hchart, valuationWithZero_4, -⟩ := hMinpolyIdentity_4
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.chartImpl c) ↔ _
  simp only [hchart, valuationWithZero_4]
  exact (hT.2.2.2.2 m hm).2 z

private def iteratedPreimageCoord_3 (hT : OriginOrderCondition F B T) (hMinpolyIdentity_4 : π.BaseAlgebraMapCondition 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] iteratedPreimage B F.coord m ≃ₗ[T] 𝒟.specialisesLeLogHeight m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (orderIffLinearMap hT hMinpolyIdentity_4 hm z).symm))

private theorem coordMemOrder (hT : OriginOrderCondition F B T) (hMinpolyIdentity_4 : π.BaseAlgebraMapCondition 𝒟)
    (β : Fin F.order → F.carrierInProof_3) :
    ∏ i, (coordInProof_4 F B T (β i) : T ⊗[B] submoduleLeSum B F.coord) ∈ 𝒟.specialisesLeLogHeight F.order := by
  refine (orderIffLinearMap hT hMinpolyIdentity_4 le_rfl _).2
    ⟨1 ⊗ₜ ⟨depInProof_12 F.coord β, depMemIteratedPreimage _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [coordInProof_4, unitsTensorProduct, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [iteratedPreimage_2, depInProof_12, valInvSubtype, Finset.prod_div_distrib]

variable (π 𝒟) in
private def formsOrder (E : Fin g → F.carrierInProof_4) (j : Fin g) :
    𝒟.formsImpl →ₗ[T] 𝒟.specialisesLeLogHeight (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.isUnitDenCoord.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.aevalEqZero_4 E j i) • (LinearMap.proj i ∘ₗ 𝒟.formsImpl.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem leAddRightOrder : OrderCarrierCondition_2 := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT hMinpolyIdentity_4
  let e := iteratedPreimageCoord_3 hT hMinpolyIdentity_4 (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, coordMemOrder hT hMinpolyIdentity_4 β⟩, fun q =>
    algebraTensorModuleRid B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ formsOrder π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change algebraTensorModuleRid B T (π.form l) (e.symm (formsOrder π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = iteratedPreimageCoord F B T _ t
  simp only [formsOrder, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end Arithmetic.AbelianHeights.MinorPatches
