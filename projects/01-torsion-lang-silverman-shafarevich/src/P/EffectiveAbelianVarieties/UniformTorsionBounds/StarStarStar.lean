import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.snocLast
open Module
open SiegelModularVarieties.MumfordTateBounds (snocLast)

abbrev cjImpl : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem starRingEndIdentity_2 (z : ℂ) : cjImpl z = star z := rfl

theorem zIdentity_13 (z : ℂ) : cjImpl (cjImpl z) = z := by simp

theorem adjoinLeSubmodule (K : snocLast) : ∀ x ∈ K ⊔ K.map cjImpl, cjImpl x ∈ K ⊔ K.map cjImpl := by
  have h : (K ⊔ K.map cjImpl).map cjImpl ≤ K ⊔ K.map cjImpl := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [zIdentity_13]
    exact (le_sup_left : K ≤ K ⊔ K.map cjImpl) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem iffMemFixingSubgroupIffRingAut {k : snocLast} {τ : RingAut ℂ} : τ ∈ subgroupRingAut k ↔ ∀ y ∈ k, τ y = y := by
  simp only [subgroupRingAut, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def prodGt (k : snocLast) (hk : ∀ x ∈ k, cjImpl x ∈ k) : subgroupRingAut k →* subgroupRingAut k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), iffMemFixingSubgroupIffRingAut.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := iffMemFixingSubgroupIffRingAut.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end TorsionPoints.P.snocLast

open TorsionPoints.P.snocLast in
theorem TorsionPoints.P.detIdentity_2 : TorsionPoints.ContainsSpecialLinearNcardCondition := by
  intro k₁ k₂ h₁ h₂
  let K : SiegelModularVarieties.MumfordTateBounds.snocLast := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map cjImpl) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K cjImpl).toLinearEquiv
  have hm : Module.finrank ℚ (K.map cjImpl) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K cjImpl).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map cjImpl, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, prodGt _ (adjoinLeSubmodule K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map cjImpl) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map cjImpl) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2
