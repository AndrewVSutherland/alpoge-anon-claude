module
public import P.GaloisGeometryBaseChange.RestrictionOfScalars.SubmoduleSystemSub

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace BasisRestrictScalarsLatticeHomTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D ℚ L)

variable (A : ArithmeticGaussianGeometry)

def rel {κ : Type} [Fintype κ] (S T : (submoduleSystem_9 b A).Sub κ) : ℝ≥0∞ :=
  A.M.rel (subInProof_108 b A S) (subInProof_108 b A T) / (Fintype.card D : ℝ≥0∞)

include b in
theorem cardNeZero_6 : (Fintype.card D : ℝ≥0∞) ≠ 0 := by
  haveI := b.index_nonempty
  exact_mod_cast Fintype.card_ne_zero

theorem submoduleSystemRel_6 : SubmoduleSystemRelSubRelMapData_2 (submoduleSystem_9 b A) (rel b A) where
  relEqZero h := by
    rw [rel, A.M.rel_eq_zero_of_le (iffSubmoduleIff.2 h), ENNReal.zero_div]
  hRelIdentity S T := by
    rw [rel, rel, subtypeSubmoduleIdentityEq_4, A.M.rel_inf]
  rel_add hCB hBA := by
    rw [rel, rel, rel, A.M.rel_add (iffSubmoduleIff.2 hCB) (iffSubmoduleIff.2 hBA), ENNReal.add_div]
  rel_map t S T := by
    rw [rel, rel, subtypeSubmoduleIdentityEq_5, subtypeSubmoduleIdentityEq, comapSubmoduleIdentity_21, A.M.rel_map]

def submoduleSystemRel_7 : MeasuredSubmoduleSystem.{0} L := MeasuredSubmoduleSystem.subringLinearMap (submoduleSystem_9 b A) (rel b A) (submoduleSystemRel_6 b A)

variable {b A}

theorem relIff_2 {κ : Type} [Fintype κ] {S T : (submoduleSystem_9 b A).Sub κ} :
    rel b A S T = 0 ↔ A.M.rel (subInProof_108 b A S) (subInProof_108 b A T) = 0 := by
  rw [rel, ENNReal.div_eq_zero_iff]
  simp [ENNReal.natCast_ne_top]

theorem relDistinct_18 {κ : Type} [Fintype κ] (f g : ℕ → (submoduleSystem_9 b A).Sub κ)
    (h : (⨆ n, rel b A (f n) (g n)) ≠ ∞) : (⨆ n, A.M.rel (subInProof_108 b A (f n)) (subInProof_108 b A (g n))) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (Fintype.card D)) h) ?_
  refine iSup_le fun n => ?_
  calc A.M.rel (subInProof_108 b A (f n)) (subInProof_108 b A (g n))
      = (Fintype.card D : ℝ≥0∞) * rel b A (f n) (g n) := by
        rw [rel, ENNReal.mul_div_cancel (cardNeZero_6 b) (ENNReal.natCast_ne_top _)]
    _ ≤ (Fintype.card D : ℝ≥0∞) * ⨆ n, rel b A (f n) (g n) := by
        gcongr
        exact le_iSup (fun n => rel b A (f n) (g n)) n

theorem strictLeAntisymm {κ : Type} [Fintype κ] [DecidableEq κ] (B : A.M.Sub (κ × D))
    (X : ℕ → (submoduleSystem_9 b A).Sub κ) (u : ℕ → ℝ≥0∞) (hu : Tendsto u atTop (𝓝 0))
    (hle : ∀ n, A.M.rel B (subInProof_108 b A (X n)) + A.M.rel (subInProof_108 b A (X n)) B ≤ u n) : DerivationIntermediateFieldCondition b A B := by
  intro a
  have hX : ∀ n, (subInProof_108 b A (X n)).map (idealMemAdjoin b (a • (1 : Matrix κ κ L))) ≤ subInProof_108 b A (X n) := fun n => by
    rw [← subtypeSubmoduleIdentityEq]; exact iffSubmoduleIff.2 (matrixLeV a (X n))
  have hb : ∀ n, A.M.rel (B.map (idealMemAdjoin b (a • (1 : Matrix κ κ L)))) B ≤ u n := fun n => by
    set t := idealMemAdjoin b (a • (1 : Matrix κ κ L))
    calc A.M.rel (B.map t) B
        ≤ A.M.rel (B.map t) ((subInProof_108 b A (X n)).map t) + A.M.rel ((subInProof_108 b A (X n)).map t) B :=
          MeasuredSubmoduleSystem.relBound_2 _ _ _ _
      _ ≤ A.M.rel B (subInProof_108 b A (X n)) + (A.M.rel ((subInProof_108 b A (X n)).map t) (subInProof_108 b A (X n)) +
            A.M.rel (subInProof_108 b A (X n)) B) := by
          gcongr
          · exact MeasuredSubmoduleSystem.relBound_5 _ _ _ _
          · exact MeasuredSubmoduleSystem.relBound_2 _ _ _ _
      _ = A.M.rel B (subInProof_108 b A (X n)) + A.M.rel (subInProof_108 b A (X n)) B := by
          rw [A.M.rel_eq_zero_of_le (hX n), zero_add]
      _ ≤ u n := hle n
  exact A.M.strict (le_antisymm (ge_of_tendsto' hu hb) (by simp))

include b in
theorem tendstoIff {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n / (Fintype.card D : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.div_const hu (Or.inr (cardNeZero_6 b))
  rwa [ENNReal.zero_div] at h

theorem completeRelDistinct : (submoduleSystemRel_7 b A).IsComplete where
  up := by
    intro κ _ X hX hbdImpl
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.up (fun n => subInProof_108 b A (X n))
      (fun m n h => iffSubmoduleIff.2 (hX h)) (relDistinct_18 X (fun _ => X 0) hbdImpl)
    have hs : DerivationIntermediateFieldCondition b A B := strictLeAntisymm B X _ hBt fun n => le_of_eq (by rw [hB0 n, add_zero])
    refine ⟨submoduleSystemSub_8 B hs, fun n => ?_, ?_⟩
    · show rel b A (X n) (submoduleSystemSub_8 B hs) = 0
      refine relIff_2.2 ?_
      rw [sIdentity_20]; exact hB0 n
    · show Tendsto (fun n => rel b A (submoduleSystemSub_8 B hs) (X n)) atTop (𝓝 0)
      simp only [rel, sIdentity_20]
      exact tendstoIff (b := b) hBt
  down := by
    intro κ _ X hX hbdImpl
    classical
    obtain ⟨B, hB0, hBt⟩ := A.M.complete.down (fun n => subInProof_108 b A (X n))
      (fun m n h => iffSubmoduleIff.2 (hX h)) (relDistinct_18 (fun _ => X 0) X hbdImpl)
    have hs : DerivationIntermediateFieldCondition b A B := strictLeAntisymm B X _ hBt fun n => le_of_eq (by rw [hB0 n, zero_add])
    refine ⟨submoduleSystemSub_8 B hs, fun n => ?_, ?_⟩
    · show rel b A (submoduleSystemSub_8 B hs) (X n) = 0
      refine relIff_2.2 ?_
      rw [sIdentity_20]; exact hB0 n
    · show Tendsto (fun n => rel b A (X n) (submoduleSystemSub_8 B hs)) atTop (𝓝 0)
      simp only [rel, sIdentity_20]
      exact tendstoIff (b := b) hBt

theorem strictRelIff : StrictSubRelRelMapData_2 (submoduleSystemRel_7 b A) where
  strict h := iffSubmoduleIff.1 (A.M.strict (relIff_2.1 h))
  complete := completeRelDistinct
  fin := (ENNReal.div_lt_top (FiniteMassSubmoduleSystem.relDistinct _ _) (cardNeZero_6 b)).ne

variable (b A) in
def relInProof_4 : FiniteMassSubmoduleSystem.{0} L := FiniteMassSubmoduleSystem.subringLinearMap (submoduleSystemRel_7 b A) strictRelIff

def boundedLatticeHomSub_3 (κ : Type) [Fintype κ] : BoundedLatticeHom ((relInProof_4 b A).Sub κ) (A.M.Sub (κ × D)) where
  toFun := subInProof_108 b A
  map_sup' := subtypeSubmoduleIdentityEq_5
  map_inf' := subtypeSubmoduleIdentityEq_4
  map_top' := submoduleSystemEqTop
  map_bot' := submoduleSystemEqBot_2

include b in
theorem cardNeZero_11 : (Fintype.card D : ℝ) ≠ 0 := by
  haveI := b.index_nonempty
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

theorem cardIdentity_40 {κ : Type} [Fintype κ] (S : (relInProof_4 b A).Sub κ) :
    FiniteMassSubmoduleSystem.rank (subInProof_108 b A S) = Fintype.card D * FiniteMassSubmoduleSystem.rank S := by
  show (A.M.rel (subInProof_108 b A S) ⊥).toReal = Fintype.card D *
    (A.M.rel (subInProof_108 b A S) (subInProof_108 b A ⊥) / (Fintype.card D : ℝ≥0∞)).toReal
  rw [submoduleSystemEqBot_2, ENNReal.toReal_div, ENNReal.toReal_natCast,
    mul_div_assoc', mul_div_cancel_left₀ _ (cardNeZero_11 (b := b))]

theorem oneIdentity_64 : (relInProof_4 b A).mass = 1 := by
  have h := cardIdentity_40 (⊤ : (relInProof_4 b A).Sub Unit)
  have ht : subInProof_108 b A (⊤ : (relInProof_4 b A).Sub Unit) = ⊤ := submoduleSystemEqTop
  rw [ht, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.mass, Fintype.card_prod, Fintype.card_unit, one_mul] at h
  exact (mul_left_cancel₀ (cardNeZero_11 (b := b)) h).symm

end BasisRestrictScalarsLatticeHomTheory

end ZeroFreeHalfPlane.Field
