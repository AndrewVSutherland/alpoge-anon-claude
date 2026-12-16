module
public import P.IntegralSubmoduleSystems.ScalarRestriction.DirectSumSubmodulesRowCoordinates

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

attribute [local instance 2000] Pi.Function.module SubmoduleSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubmoduleSystem)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def submoduleInProof_369 (κ : Type) : Set (Submodule ℤ (κ → LstSubgroupCondition ω T.W)) :=
  {A | A.map (rowCoordinates ω T.W κ : (κ → LstSubgroupCondition ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) ∧
    ∀ a : O, ∀ x ∈ A, a • x ∈ A}

theorem submoduleInProof_488 : SubmoduleBotMemInfMemBotMemData ℤ (LstSubgroupCondition ω T.W) (submoduleInProof_369 ω T) where
  bot_mem ι _ := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_bot]
      exact T.bot_mem (ι × D)
    · rw [(Submodule.mem_bot ℤ).mp hx, smul_zero]
      exact Submodule.zero_mem _
  inf_mem hA hB := by
    refine ⟨?_, fun a x hx => ⟨hA.2 a x hx.1, hB.2 a x hx.2⟩⟩
    rw [Submodule.map_inf _ (rowCoordinates ω T.W _).injective]
    exact T.inf_mem hA.1 hB.1
  sup_mem hA hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [Submodule.map_sup]
      exact T.sup_mem hA.1 hB.1
    · obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      rw [smul_add]
      exact Submodule.add_mem_sup (hA.2 a y hy) (hB.2 a z hz)
  map_mem t A hA := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [arithmeticActionRowCoordinates]
      exact T.map_mem _ hA.1
    · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      rw [arithmeticActionIdentity_84]
      exact Submodule.mem_map_of_mem (hA.2 a y hy)
  aMemComap t B hB := by
    refine ⟨?_, fun a x hx => ?_⟩
    · rw [comapArithmeticAction_2]
      exact T.comap_mem _ hB.1
    · rw [Submodule.mem_comap, ← arithmeticActionIdentity_84]
      exact hB.2 a _ hx

def submoduleSystem_14 : SubmoduleSystem ℤ := SubmoduleSystem.subringLinearMap (LstSubgroupCondition ω T.W) (submoduleInProof_369 ω T) (submoduleInProof_488 ω T)

def subInProof_114 (κ : Type) [Fintype κ] (A : (submoduleSystem_14 ω T).Sub κ) : T.Sub (κ × D) :=
  ⟨A.1.map (rowCoordinates ω T.W κ : (κ → LstSubgroupCondition ω T.W) →ₗ[ℤ] (κ × D → T.W)), A.2.1⟩

theorem iffSubmoduleMapLeMapIffOfInjective {A B : (submoduleSystem_14 ω T).Sub κ} : subInProof_114 ω T κ A ≤ subInProof_114 ω T κ B ↔ A ≤ B :=
  Submodule.map_le_map_iff_of_injective (rowCoordinates ω T.W κ).injective _ _

theorem subtypeSubmoduleEq_3 (A B : (submoduleSystem_14 ω T).Sub κ) : subInProof_114 ω T κ (A ⊓ B) = subInProof_114 ω T κ A ⊓ subInProof_114 ω T κ B :=
  Subtype.ext (Submodule.map_inf _ (rowCoordinates ω T.W κ).injective)

theorem subtypeSubmoduleEq_2 (A B : (submoduleSystem_14 ω T).Sub κ) : subInProof_114 ω T κ (A ⊔ B) = subInProof_114 ω T κ A ⊔ subInProof_114 ω T κ B :=
  Subtype.ext (Submodule.map_sup _ _ _)

theorem subtypeEqInProof_2 (t : Matrix κ' κ ℤ) (A : (submoduleSystem_14 ω T).Sub κ) :
    subInProof_114 ω T κ' (A.map t) = subInProof_33 T ω (toidealMvPowerSeries t) (subInProof_114 ω T κ A) :=
  Subtype.ext (arithmeticActionRowCoordinates ω T.W t A.1)

theorem comapSubmoduleIdentity_48 (t : Matrix κ' κ ℤ) (B : (submoduleSystem_14 ω T).Sub κ') :
    subInProof_114 ω T κ (B.comap t) = subInProof_70 T ω (toidealMvPowerSeries t) (subInProof_114 ω T κ' B) :=
  Subtype.ext (comapArithmeticAction_2 ω T.W t B.1)

theorem directSumSubmodulesIdentity_17 [DecidableEq ((κ ⊕ κ') × D)] (A : (submoduleSystem_14 ω T).Sub κ) (B : (submoduleSystem_14 ω T).Sub κ') :
    subInProof_114 ω T (κ ⊕ κ') (A.directSum B) =
      ((subInProof_114 ω T κ A).directSum (subInProof_114 ω T κ' B)).map (matrixInProof_337 (Equiv.sumProdDistrib κ κ' D).symm) :=
  Subtype.ext (directSumSubmodulesRowCoordinates ω T.W A.1 B.1)

theorem rangeIff_12 [DecidableEq κ] (S : T.Sub (κ × D)) : S ∈ Set.range (subInProof_114 ω T κ) ↔ SubCondition_2 T ω S := by
  constructor
  · rintro ⟨A, rfl⟩ a y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_map.mpr ⟨a • x, A.2.2 a x hx, rowCoordinatesEqArithmeticAction_2 ω T.W a x⟩
  · intro hS
    have hA : (S.1.map ((rowCoordinates ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → LstSubgroupCondition ω T.W))).map
        (rowCoordinates ω T.W κ : (κ → LstSubgroupCondition ω T.W) →ₗ[ℤ] (κ × D → T.W)) = S.1 := by
      ext y
      rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
    refine ⟨⟨S.1.map ((rowCoordinates ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → LstSubgroupCondition ω T.W)), ⟨?_, fun a x hx => ?_⟩⟩,
      Subtype.ext hA⟩
    · have h2 := S.2
      rw [← hA] at h2
      exact h2
    · obtain ⟨y, hy, rfl⟩ :=
        (Submodule.mem_map (f := ((rowCoordinates ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → LstSubgroupCondition ω T.W)))).mp hx
      refine (Submodule.mem_map (f := ((rowCoordinates ω T.W κ).symm : (κ × D → T.W) →ₗ[ℤ] (κ → LstSubgroupCondition ω T.W)))).mpr
        ⟨arithmeticAction T.W (idealMemAdjoin ω (a • (1 : Matrix κ κ O))) y, hS a (Submodule.mem_map_of_mem hy), ?_⟩
      apply (rowCoordinates ω T.W κ).injective
      rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, rowCoordinatesEqArithmeticAction_2, LinearEquiv.apply_symm_apply]

end ZeroFreeHalfPlane.Field
