module
public import P.SzpiroConjecture.DiscriminantVolumes.CorollariesCondition

@[expose] public section

namespace Corollaries.ConductorCountBounds

private lemma iccInclusion_3 (σ : ℤ) (X Z : ℝ) :
    corollariesInProof_20 σ X Z ⊆
      Set.Icc (-(⌈Z⌉₊ : ℤ)) ⌈Z⌉₊ ×ˢ Set.Icc (-(⌈X + 4 * Z⌉₊ : ℤ)) ⌈X + 4 * Z⌉₊ := by
  rintro ⟨A, B⟩ ⟨hpos, hX, hZImpl⟩
  have hσ : σ ≠ 0 := by rintro rfl; simp at hpos
  have hD : |negCubicDiscr A B| ≤ σ * negCubicDiscr A B :=
    calc |negCubicDiscr A B| ≤ |σ| * |negCubicDiscr A B| :=
          le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs hσ)
      _ = σ * negCubicDiscr A B := by rw [← abs_mul, abs_of_pos hpos]
  have hA : |A| ≤ |A| ^ 3 := by
    rcases eq_or_ne A 0 with rfl | h
    · simp
    · exact le_self_pow₀ (Int.one_le_abs h) (by norm_num)
  have hB : |B| ≤ |negCubicDiscr A B| + 4 * |A| ^ 3 := by
    have memComplSingletonIff_3 : 27 * B ^ 2 = negCubicDiscr A B - 4 * A ^ 3 := by unfold negCubicDiscr; ring
    have hsq : |B| ≤ B ^ 2 := by rw [← sq_abs]; exact Int.le_self_sq _
    have toIntegerInProof : -(4 * A ^ 3) ≤ 4 * |A| ^ 3 := by
      have := neg_abs_le (A ^ 3); rw [abs_pow] at this; linarith
    have := le_abs_self (negCubicDiscr A B)
    linarith [sq_nonneg B]
  have hA' : ((|A| : ℤ) : ℝ) ≤ ⌈Z⌉₊ :=
    ((Int.cast_le.mpr hA).trans (by exact_mod_cast hZImpl)).trans (Nat.le_ceil Z)
  have hB' : ((|B| : ℤ) : ℝ) ≤ ⌈X + 4 * Z⌉₊ := by
    refine le_trans ?_ (Nat.le_ceil _)
    have h1 : ((|negCubicDiscr A B| : ℤ) : ℝ) ≤ X := (Int.cast_le.mpr hD).trans hX
    have h2 : ((|A| ^ 3 : ℤ) : ℝ) ≤ Z := by exact_mod_cast hZImpl
    have h3 : ((|B| : ℤ) : ℝ) ≤ ((|negCubicDiscr A B| + 4 * |A| ^ 3 : ℤ) : ℝ) := Int.cast_le.mpr hB
    push_cast at h1 h2 h3 ⊢
    linarith
  exact ⟨abs_le.mp (by exact_mod_cast hA'), abs_le.mp (by exact_mod_cast hB')⟩

theorem finiteIccProd : CorollariesCondition_30 := fun σ X Z =>
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).subset (iccInclusion_3 σ X Z)

end Corollaries.ConductorCountBounds
