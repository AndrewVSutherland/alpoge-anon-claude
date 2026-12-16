module
public import P.IntegralSubmoduleSystems.ScalarRestriction.RelStrict

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

attribute [local instance 2000] Pi.Function.module SubmoduleSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubmoduleSystem)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def submoduleInProof_675 (κ : Type) : Set (Submodule O (κ → LstSubgroupCondition ω T.W)) :=
  {S | S.restrictScalars ℤ ∈ submoduleInProof_369 ω T κ}

theorem iffSubmoduleRestrictScalars {S : Submodule O (κ → LstSubgroupCondition ω T.W)} :
    S ∈ submoduleInProof_675 ω T κ ↔
      (S.restrictScalars ℤ).map (rowCoordinates ω T.W κ : (κ → LstSubgroupCondition ω T.W) →ₗ[ℤ] (κ × D → T.W)) ∈ T.D (κ × D) :=
  ⟨fun h => h.1, fun h => ⟨h, fun a _ hx => S.smul_mem a hx⟩⟩

theorem submoduleInProof_677 : SubmoduleBotMemInfMemBotMemData O (LstSubgroupCondition ω T.W) (submoduleInProof_675 ω T) where
  bot_mem ι _ := by
    change (⊥ : Submodule O (ι → LstSubgroupCondition ω T.W)).restrictScalars ℤ ∈ submoduleInProof_369 ω T ι
    rw [Submodule.restrictScalars_bot]
    exact (submoduleInProof_488 ω T).bot_mem ι
  inf_mem {ι} _ S S' hS hS' := by
    change (S ⊓ S').restrictScalars ℤ ∈ submoduleInProof_369 ω T ι
    have e : (S ⊓ S').restrictScalars ℤ = S.restrictScalars ℤ ⊓ S'.restrictScalars ℤ :=
      Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact (submoduleInProof_488 ω T).inf_mem hS hS'
  sup_mem {ι} _ S S' hS hS' := by
    change (S ⊔ S').restrictScalars ℤ ∈ submoduleInProof_369 ω T ι
    have e : (S ⊔ S').restrictScalars ℤ = S.restrictScalars ℤ ⊔ S'.restrictScalars ℤ := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_sup]
    rw [e]
    exact (submoduleInProof_488 ω T).sup_mem hS hS'
  map_mem t S hS := by
    rw [iffSubmoduleRestrictScalars, arithmeticActionRestrictScalars]
    exact T.map_mem _ ((iffSubmoduleRestrictScalars ω T).mp hS)
  aMemComap t S hS := by
    rw [iffSubmoduleRestrictScalars, comapArithmeticAction]
    exact T.comap_mem _ ((iffSubmoduleRestrictScalars ω T).mp hS)

def submoduleSystem_25 : SubmoduleSystem O := SubmoduleSystem.subringLinearMap (LstSubgroupCondition ω T.W) (submoduleInProof_675 ω T) (submoduleInProof_677 ω T)

def submoduleInProof_564 (A : (submoduleSystem_14 ω T).Sub κ) : Submodule O (κ → LstSubgroupCondition ω T.W) where
  carrier := ((A.1 : Submodule ℤ (κ → (submoduleSystem_14 ω T).W)) : Set (κ → (submoduleSystem_14 ω T).W))
  add_mem' hx hy := A.1.add_mem hx hy
  zero_mem' := A.1.zero_mem
  smul_mem' a x hx := A.2.2 a x hx

def submoduleSystemSub_27 (κ : Type) [Fintype κ] : (submoduleSystem_25 ω T).Sub κ ≃o (submoduleSystem_14 ω T).Sub κ where
  toFun S := ⟨S.1.restrictScalars ℤ, S.2⟩
  invFun A := ⟨submoduleInProof_564 ω T A, by
    change (submoduleInProof_564 ω T A).restrictScalars ℤ ∈ submoduleInProof_369 ω T κ
    have e : (submoduleInProof_564 ω T A).restrictScalars ℤ = A.1 := Submodule.ext fun _ => Iff.rfl
    rw [e]
    exact A.2⟩
  left_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  right_inv _ := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

def relInProof_16 (f : ℕ) {κ : Type} [Fintype κ] (A B : (submoduleSystem_25 ω T).Sub κ) : ℝ≥0∞ :=
  relInProof_9 ω T f (submoduleSystemSub_27 ω T κ A) (submoduleSystemSub_27 ω T κ B)

theorem subtypeEqInProof_5 (t : Matrix κ' κ O) (A : (submoduleSystem_25 ω T).Sub κ) :
    subInProof_114 ω T κ' (submoduleSystemSub_27 ω T κ' (A.map t)) = subInProof_33 T ω t (subInProof_114 ω T κ (submoduleSystemSub_27 ω T κ A)) :=
  Subtype.ext (arithmeticActionRestrictScalars ω T.W t A.1)

theorem comapSubmoduleIdentity_66 (t : Matrix κ' κ O) (B : (submoduleSystem_25 ω T).Sub κ') :
    subInProof_114 ω T κ (submoduleSystemSub_27 ω T κ (B.comap t)) = subInProof_70 T ω t (subInProof_114 ω T κ' (submoduleSystemSub_27 ω T κ' B)) :=
  Subtype.ext (comapArithmeticAction ω T.W t B.1)

theorem submoduleSystemRel_8 (f : ℕ) : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_25 ω T) (relInProof_16 ω T f) where
  relEqZero h := (relInProof_8 ω T f).relEqZero ((submoduleSystemSub_27 ω T _).monotone h)
  hRelIdentity A B := by
    rw [relInProof_16, relInProof_16, map_inf]
    exact (relInProof_8 ω T f).hRelIdentity _ _
  rel_add hCB hBA := (relInProof_8 ω T f).rel_add ((submoduleSystemSub_27 ω T _).monotone hCB) ((submoduleSystemSub_27 ω T _).monotone hBA)
  rel_map t A B := by
    rw [relInProof_16, relInProof_16, relInProof_9, relInProof_9, map_sup, subtypeSubmoduleEq_2, subtypeEqInProof_5, comapSubmoduleIdentity_66, subInProof_33, subInProof_70, T.rel_map]

def submoduleSystemRel_4 (f : ℕ) : MeasuredSubmoduleSystem O := MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_25 ω T) (relInProof_16 ω T f) (submoduleSystemRel_8 ω T f)

theorem arithmeticActionEqRestrictScalars_2 (t : Matrix κ' κ ℤ) (S : Submodule O (κ → LstSubgroupCondition ω T.W)) :
    (S.map (arithmeticAction (LstSubgroupCondition ω T.W) (toidealMvPowerSeries t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).map (arithmeticAction (LstSubgroupCondition ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_map, arithmeticActionIdentity_75]

theorem comapEqRestrictScalars_4 (t : Matrix κ' κ ℤ) (S : Submodule O (κ' → LstSubgroupCondition ω T.W)) :
    (S.comap (arithmeticAction (LstSubgroupCondition ω T.W) (toidealMvPowerSeries t : Matrix κ' κ O))).restrictScalars ℤ =
      (S.restrictScalars ℤ).comap (arithmeticAction (LstSubgroupCondition ω T.W) t) := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, arithmeticActionIdentity_75]

theorem subtypeEqInProof_6 (t : Matrix κ' κ ℤ) (A : (submoduleSystem_25 ω T).Sub κ) :
    submoduleSystemSub_27 ω T κ' (A.map (toidealMvPowerSeries t)) = (submoduleSystemSub_27 ω T κ A).map t :=
  Subtype.ext (arithmeticActionEqRestrictScalars_2 ω T t A.1)

theorem comapSubmoduleIdentity_65 (t : Matrix κ' κ ℤ) (B : (submoduleSystem_25 ω T).Sub κ') :
    submoduleSystemSub_27 ω T κ (B.comap (toidealMvPowerSeries t)) = (submoduleSystemSub_27 ω T κ' B).comap t :=
  Subtype.ext (comapEqRestrictScalars_4 ω T t B.1)

theorem directSumSubmodulesIdentity_20 (A : (submoduleSystem_25 ω T).Sub κ) (B : (submoduleSystem_25 ω T).Sub κ') :
    submoduleSystemSub_27 ω T (κ ⊕ κ') (A.directSum B) = (submoduleSystemSub_27 ω T κ A).directSum (submoduleSystemSub_27 ω T κ' B) :=
  Subtype.ext (Submodule.ext fun _ => Iff.rfl)

end ZeroFreeHalfPlane.Field
