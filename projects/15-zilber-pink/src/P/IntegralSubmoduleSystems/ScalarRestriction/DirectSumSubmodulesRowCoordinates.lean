module
public import P.IntegralSubmoduleSystems.ScalarRestriction.RowCoordinates

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

attribute [local instance 2000] Pi.Function.module SubmoduleSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O)
  (W : Type) [AddCommGroup W] [Module ℤ W] {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem arithmeticActionRowCoordinates (t : Matrix κ' κ ℤ) (A : Submodule ℤ (κ → LstSubgroupCondition ω W)) :
    (A.map (arithmeticAction (LstSubgroupCondition ω W) t)).map (rowCoordinates ω W κ' : (κ' → LstSubgroupCondition ω W) →ₗ[ℤ] (κ' × D → W)) =
      (A.map (rowCoordinates ω W κ : (κ → LstSubgroupCondition ω W) →ₗ[ℤ] (κ × D → W))).map
        (arithmeticAction W (idealMemAdjoin ω (toidealMvPowerSeries t : Matrix κ' κ O))) := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, ← arithmeticActionIdentity_75,
    rowCoordinatesEqArithmeticAction]

theorem comapArithmeticAction_2 (t : Matrix κ' κ ℤ) (B : Submodule ℤ (κ' → LstSubgroupCondition ω W)) :
    (B.comap (arithmeticAction (LstSubgroupCondition ω W) t)).map (rowCoordinates ω W κ : (κ → LstSubgroupCondition ω W) →ₗ[ℤ] (κ × D → W)) =
      (B.map (rowCoordinates ω W κ' : (κ' → LstSubgroupCondition ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (arithmeticAction W (idealMemAdjoin ω (toidealMvPowerSeries t : Matrix κ' κ O))) := by
  ext y
  have h : (rowCoordinates ω W κ').symm (arithmeticAction W (idealMemAdjoin ω (toidealMvPowerSeries t : Matrix κ' κ O)) y) =
      arithmeticAction (LstSubgroupCondition ω W) t ((rowCoordinates ω W κ).symm y) := by
    apply (rowCoordinates ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, ← arithmeticActionIdentity_75, rowCoordinatesEqArithmeticAction, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, h]

theorem arithmeticActionRestrictScalars (t : Matrix κ' κ O) (S : Submodule O (κ → LstSubgroupCondition ω W)) :
    ((S.map (arithmeticAction (LstSubgroupCondition ω W) t)).restrictScalars ℤ).map (rowCoordinates ω W κ' : (κ' → LstSubgroupCondition ω W) →ₗ[ℤ] (κ' × D → W)) =
      ((S.restrictScalars ℤ).map (rowCoordinates ω W κ : (κ → LstSubgroupCondition ω W) →ₗ[ℤ] (κ × D → W))).map (arithmeticAction W (idealMemAdjoin ω t)) := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [Submodule.restrictScalars_mem] at hz
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨rowCoordinates ω W κ x, Submodule.mem_map.mpr ⟨x, hx, rfl⟩, (rowCoordinatesEqArithmeticAction ω W t x).symm⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    refine Submodule.mem_map.mpr ⟨arithmeticAction (LstSubgroupCondition ω W) t x, ?_, rowCoordinatesEqArithmeticAction ω W t x⟩
    rw [Submodule.restrictScalars_mem]
    exact Submodule.mem_map_of_mem hx

theorem comapArithmeticAction (t : Matrix κ' κ O) (S : Submodule O (κ' → LstSubgroupCondition ω W)) :
    ((S.comap (arithmeticAction (LstSubgroupCondition ω W) t)).restrictScalars ℤ).map (rowCoordinates ω W κ : (κ → LstSubgroupCondition ω W) →ₗ[ℤ] (κ × D → W)) =
      ((S.restrictScalars ℤ).map (rowCoordinates ω W κ' : (κ' → LstSubgroupCondition ω W) →ₗ[ℤ] (κ' × D → W))).comap
        (arithmeticAction W (idealMemAdjoin ω t)) := by
  ext y
  have h : (rowCoordinates ω W κ').symm (arithmeticAction W (idealMemAdjoin ω t) y) = arithmeticAction (LstSubgroupCondition ω W) t ((rowCoordinates ω W κ).symm y) := by
    apply (rowCoordinates ω W κ').injective
    rw [LinearEquiv.apply_symm_apply, rowCoordinatesEqArithmeticAction, LinearEquiv.apply_symm_apply]
  simp only [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.restrictScalars_mem, h]

theorem arithmeticActionEqEquiv [DecidableEq ((κ ⊕ κ') × D)] (y : (κ × D) ⊕ (κ' × D) → W) :
    arithmeticAction W (matrixInProof_337 (Equiv.sumProdDistrib κ κ' D).symm) y = y ∘ Equiv.sumProdDistrib κ κ' D := by
  funext b
  rw [arithmeticActionEqSum, Function.comp_apply, Fintype.sum_eq_single (Equiv.sumProdDistrib κ κ' D b)]
  · rw [matrixInProof_337, if_pos (Equiv.symm_apply_apply _ _)]
    exact (‹Module ℤ W›).one_smul _
  · intro a ha
    rw [matrixInProof_337, if_neg]
    · exact (‹Module ℤ W›).zero_smul _
    intro h
    exact ha (by rw [← h, Equiv.apply_symm_apply])

theorem directSumSubmodulesRowCoordinates [DecidableEq ((κ ⊕ κ') × D)] (A : Submodule ℤ (κ → LstSubgroupCondition ω W))
    (B : Submodule ℤ (κ' → LstSubgroupCondition ω W)) :
    (ArithmeticProofFramework.directSum A B).map (rowCoordinates ω W (κ ⊕ κ') : (κ ⊕ κ' → LstSubgroupCondition ω W) →ₗ[ℤ] ((κ ⊕ κ') × D → W)) =
      (ArithmeticProofFramework.directSum (A.map (rowCoordinates ω W κ : (κ → LstSubgroupCondition ω W) →ₗ[ℤ] (κ × D → W)))
        (B.map (rowCoordinates ω W κ' : (κ' → LstSubgroupCondition ω W) →ₗ[ℤ] (κ' × D → W)))).map
          (arithmeticAction W (matrixInProof_337 (Equiv.sumProdDistrib κ κ' D).symm)) := by
  ext y
  constructor
  · intro hy
    rw [Submodule.mem_map_equiv] at hy
    refine Submodule.mem_map.mpr ⟨y ∘ (Equiv.sumProdDistrib κ κ' D).symm, ?_, ?_⟩
    · simp only [ArithmeticProofFramework.directSum, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
        Submodule.mem_map_equiv] at hy ⊢
      exact hy
    · rw [arithmeticActionEqEquiv]
      funext b
      simp
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [arithmeticActionEqEquiv, Submodule.mem_map_equiv]
    simp only [ArithmeticProofFramework.directSum, Submodule.mem_inf, Submodule.mem_comap, LinearMap.funLeft_apply,
      Submodule.mem_map_equiv] at hz ⊢
    exact hz

end ZeroFreeHalfPlane.Field
