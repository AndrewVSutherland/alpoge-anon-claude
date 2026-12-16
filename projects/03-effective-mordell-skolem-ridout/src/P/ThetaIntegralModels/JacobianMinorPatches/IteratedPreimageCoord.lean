module
public import P.ThetaIntegralModels.JacobianMinorPatches.ArithmeticAbelianHeightsCondition2

@[expose] public section

namespace Arithmetic.AbelianHeights.MinorPatches

open Arithmetic.CharZeroOpensCondition TensorProduct

theorem iteratedPreimageCoord_2 : ArithmeticAbelianHeightsCondition_269 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ hMinpolyIdentity_4 hμ s z hz E j l
  set v := iteratedPreimage_2 B F.coord F.origin F.order s
  set p : iteratedPreimage B F.coord (F.order + 2) :=
    ⟨_, π.denCoord.fieldMemIteratedPreimage F.valueNeZero_16 E j F.origin s.2⟩
  have hvImpl : ((v : submoduleLeSum B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.denCoord.minor π.base • iteratedPreimage_2 B F.coord F.origin _ p =
      ∑ i, π.aevalEqZero_4 E j i • 𝒟.derivationInProof_7 i v := by
    apply Subtype.ext
    have hw := hMinpolyIdentity_4.2.2.2.2.2.2
    simp only [Algebra.smul_def, GenData.aevalEqZero_4, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.denCoord π.injective).1 π.base E j]
    simp [iteratedPreimage_2, p, hvImpl, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.valueNeZero_16 _))]
  rw [hμ.2 E j l (𝒟.formsInProof z) ((1 : T) ⊗ₜ[B] p)]
  · simp [algebraTensorModuleRid, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.formsInProof z : Fin g → T ⊗[B] submoduleLeSum B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.derivationInProof_7 i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← hMinpolyIdentity_4.2.1, 𝒟.hFieldEqRed, hMinpolyIdentity_4.2.1]
    simp only [hd, iteratedPreimageCoord, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end Arithmetic.AbelianHeights.MinorPatches
