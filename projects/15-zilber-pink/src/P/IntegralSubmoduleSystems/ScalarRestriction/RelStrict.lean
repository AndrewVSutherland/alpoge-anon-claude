module
public import P.IntegralSubmoduleSystems.ScalarRestriction.MapMemBotMem

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

attribute [local instance 2000] Pi.Function.module SubmoduleSystem.mod

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ O) (T : ClosedSubmoduleSystem)
  {κ : Type} [Fintype κ]

def relInProof_9 (f : ℕ) {κ : Type} [Fintype κ] (A B : (submoduleSystem_14 ω T).Sub κ) : ℝ≥0∞ :=
  T.rel (subInProof_114 ω T κ A) (subInProof_114 ω T κ B) / f

theorem relInProof_8 (f : ℕ) : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_14 ω T) (relInProof_9 ω T f) where
  relEqZero h := by
    rw [relInProof_9, T.rel_eq_zero_of_le ((iffSubmoduleMapLeMapIffOfInjective ω T).mpr h), ENNReal.zero_div]
  hRelIdentity A B := by
    rw [relInProof_9, relInProof_9, subtypeSubmoduleEq_3, T.rel_inf]
  rel_add hCB hBA := by
    rw [relInProof_9, relInProof_9, relInProof_9, T.rel_add ((iffSubmoduleMapLeMapIffOfInjective ω T).mpr hCB) ((iffSubmoduleMapLeMapIffOfInjective ω T).mpr hBA), ENNReal.add_div]
  rel_map t A B := by
    rw [relInProof_9, relInProof_9, subtypeSubmoduleEq_2, subtypeEqInProof_2, comapSubmoduleIdentity_48, subInProof_33, subInProof_70, T.rel_map]

def relInProof_18 (f : ℕ) : MeasuredSubmoduleSystem ℤ := MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_14 ω T) (relInProof_9 ω T f) (relInProof_8 ω T f)

theorem strictLeAntisymm [DecidableEq κ] {S : T.Sub (κ × D)} (A : ℕ → T.Sub (κ × D))
    (hA : ∀ n, SubCondition_2 T ω (A n))
    (h : Tendsto (fun n => T.rel S (A n) + T.rel (A n) S) atTop (𝓝 0)) : SubCondition_2 T ω S := by
  intro a
  apply T.strict
  refine le_antisymm (ge_of_tendsto' h fun n => ?_) (zero_le)
  calc T.rel (subInProof_36 T ω a S) S
      ≤ T.rel (subInProof_36 T ω a S) (subInProof_36 T ω a (A n)) + T.rel (subInProof_36 T ω a (A n)) S :=
        MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ ≤ T.rel S (A n) + (T.rel (subInProof_36 T ω a (A n)) (A n) + T.rel (A n) S) :=
        add_le_add (MeasuredSubmoduleSystem.relBound_5 _ _ _ _) (MeasuredSubmoduleSystem.relBound_2 _ _ _ _)
    _ = T.rel S (A n) + T.rel (A n) S := by
        rw [T.rel_eq_zero_of_le (hA n a), zero_add]

theorem relIdentity_70 {f : ℕ} (hf : 0 < f) (A B : (submoduleSystem_14 ω T).Sub κ) :
    T.rel (subInProof_114 ω T κ A) (subInProof_114 ω T κ B) = f * relInProof_9 ω T f A B :=
  (ENNReal.mul_div_cancel (by exact_mod_cast hf.ne') (ENNReal.natCast_ne_top f)).symm

theorem aLeB_31 {f : ℕ} (hf : 0 < f) {A B : (submoduleSystem_14 ω T).Sub κ} (h : relInProof_9 ω T f A B = 0) : A ≤ B := by
  rw [relInProof_9, ENNReal.div_eq_zero_iff] at h
  rcases h with h | h
  · exact (iffSubmoduleMapLeMapIffOfInjective ω T).mp (T.strict h)
  · exact absurd h (ENNReal.natCast_ne_top f)

theorem relInProof_14 {f : ℕ} (hf : 0 < f) : (relInProof_18 ω T f).IsComplete where
  up {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.up (fun n => subInProof_114 ω T κ (A n))
      (fun m n h => (iffSubmoduleMapLeMapIffOfInjective ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => relIdentity_70 ω T hf (A n) (A 0), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (rangeIff_12 ω T S).mpr (strictLeAntisymm ω T _
      (fun n => (rangeIff_12 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this
  down {κ} _ A hA hb := by
    classical
    obtain ⟨S, h0, hl⟩ := T.complete.down (fun n => subInProof_114 ω T κ (A n))
      (fun m n h => (iffSubmoduleMapLeMapIffOfInjective ω T).mpr (hA h)) (by
        rw [iSup_congr fun n => relIdentity_70 ω T hf (A 0) (A n), ← ENNReal.mul_iSup]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) hb)
    obtain ⟨B, rfl⟩ := (rangeIff_12 ω T S).mpr (strictLeAntisymm ω T _
      (fun n => (rangeIff_12 ω T _).mp ⟨A n, rfl⟩) (by simpa [h0] using hl))
    refine ⟨B, fun n => ?_, ?_⟩
    · change T.rel _ _ / f = 0
      rw [h0 n, ENNReal.zero_div]
    · have := ENNReal.Tendsto.div_const hl (b := (f : ℝ≥0∞)) (Or.inr (by exact_mod_cast hf.ne'))
      rwa [ENNReal.zero_div] at this

def relStrict (f : ℕ) (hf : 0 < f) : CompleteMeasuredSubmoduleSystem.{0} ℤ where
  toMeasuredSubmoduleSystem := relInProof_18 ω T f
  strict h := aLeB_31 ω T hf h
  complete := relInProof_14 ω T hf

end ZeroFreeHalfPlane.Field
