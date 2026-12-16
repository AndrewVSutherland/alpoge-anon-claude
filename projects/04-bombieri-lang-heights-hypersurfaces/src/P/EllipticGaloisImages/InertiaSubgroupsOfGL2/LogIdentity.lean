module
public import P.EllipticGaloisImages.FrickeFunctions.IsInertiaAt

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem finitePlaceEqIdeal_2 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-vAdd v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [vAdd, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem heightOneSpectrumDistinct_9 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | vAdd v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [vAdd]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v hvImpl => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [finitePlaceEqIdeal_2 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact hvImpl

private theorem heightOneSpectrumSubsetVAdd (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | VAddCondition_2 v j} ⊆
      {v | vAdd v j ≠ 0} ∪ {v | vAdd v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem unionSubset_2 (M p : ℕ) (j : F) : (heightOneSpectrum_19 M p j).Finite := by
  refine ((heightOneSpectrumDistinct_9 j).union (heightOneSpectrumDistinct_9 (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem logIdentity_39 (M p : ℕ) (j : F) :
    heightOneSpectrumVAdd_2 M p j = (∑ᶠ v ∈ heightOneSpectrum_19 M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem unionSubset (M p : ℕ) (j₁ j₂ : F) : (heightOneSpectrum_17 M p j₁ j₂).Finite := by
  refine (((heightOneSpectrumDistinct_9 j₁).union (heightOneSpectrumDistinct_9 (j₁ - 1728))).union
    ((heightOneSpectrumDistinct_9 j₂).union (heightOneSpectrumDistinct_9 (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (heightOneSpectrumSubsetVAdd j₁ h)
  · exact Or.inr (heightOneSpectrumSubsetVAdd j₂ h)

theorem logIdentity_47 (M p : ℕ) (j₁ j₂ : F) :
    heightOneSpectrumVAdd M p j₁ j₂ =
      (∑ᶠ v ∈ heightOneSpectrum_17 M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end Corollaries
