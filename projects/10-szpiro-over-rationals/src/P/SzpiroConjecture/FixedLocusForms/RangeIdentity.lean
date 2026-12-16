module
public import P.SzpiroConjecture.FixedLocusForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma modularGroupEqAdd_4 (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).re = τ.re + j := by
  rw [← zpow_natCast, ModularGroup.re_T_zpow_smul]
  simp

private lemma modularGroupIdentity_14 (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).im = τ.im := by
  rw [← zpow_natCast, ModularGroup.im_T_zpow_smul]

private lemma modularGroupEqAdd_2 (j : ℕ) (Y : ℝ) :
    (fun τ ↦ (ModularGroup.T ^ j) • τ) '' toExtLeMatrix 1 Y =
      {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} := by
  ext τ
  constructor
  · rintro ⟨σ, ⟨h0, h1, h2⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, modularGroupEqAdd_4, modularGroupIdentity_14]
    exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨ModularGroup.T ^ (-(j : ℤ)) • τ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rwa [ModularGroup.im_T_zpow_smul]
    · simp only [smul_smul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

private lemma rangeIdentity_203 (M : ℕ) (Y : ℝ) :
    toExtLeMatrix M Y = ⋃ j ∈ Finset.range M, (fun τ ↦ (ModularGroup.T ^ j) • τ) '' toExtLeMatrix 1 Y := by
  simp only [modularGroupEqAdd_2]
  ext τ
  simp only [toExtLeMatrix, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⌊τ.re⌋₊, (Nat.floor_lt h0).2 h1, Nat.floor_le h0, Nat.lt_floor_add_one _, h2⟩
  · rintro ⟨j, hj, h0, h1, h2⟩
    have hM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    exact ⟨(Nat.cast_nonneg j).trans h0, by linarith, h2⟩

private lemma measurableSetModularGroup_4 (j : ℕ) (Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' toExtLeMatrix 1 Y)) := by
  have e : ((↑) : ℍ → ℂ) '' {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} =
      {z : ℂ | 0 < z.im ∧ (j : ℝ) ≤ z.re ∧ z.re < j + 1 ∧ Y ≤ z.im} := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ.im_pos, hτ⟩
    · rintro ⟨hz, hp⟩
      exact ⟨⟨z, hz⟩, hp, rfl⟩
  rw [modularGroupEqAdd_2, e]
  exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

private lemma pairwiseDisjointRange (M : ℕ) (Y : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.range M))
      (fun j : ℕ ↦ ((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' toExtLeMatrix 1 Y)) := by
  intro i _ j _ hij
  refine (Set.disjoint_image_iff UpperHalfPlane.coe_injective).2 ?_
  rw [modularGroupEqAdd_2, modularGroupEqAdd_2, Set.disjoint_left]
  rintro τ ⟨hi0Impl, hi1, -⟩ ⟨hj0, hj1, -⟩
  have a : (i : ℝ) < j + 1 := hi0Impl.trans_lt hj1
  have b : (j : ℝ) < i + 1 := hj0.trans_lt hi1
  have a' : i < j + 1 := by exact_mod_cast a
  have b' : j < i + 1 := by exact_mod_cast b
  exact hij (by omega)

theorem rangeIdentity_110 (g : ℍ → ℂ) (M : ℕ) (Y : ℝ) :
    ofComplexInProof_3 g (toExtLeMatrix M Y) =
      ∑ j ∈ Finset.range M, ofComplexInProof_3 g ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' toExtLeMatrix 1 Y) := by
  unfold ofComplexInProof_3
  rw [rangeIdentity_203, Set.image_iUnion₂]
  exact lintegral_biUnion_finset (pairwiseDisjointRange M Y)
    (fun j _ ↦ measurableSetModularGroup_4 j Y) _

end Corollaries
