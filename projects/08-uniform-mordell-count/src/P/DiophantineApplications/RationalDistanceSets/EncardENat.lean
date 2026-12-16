module
public import P.DiophantineApplications.RationalDistanceSets.RationalDistanceNearLineOrCircle2

@[expose] public section

namespace Corollaries.RationalDistanceSets

private theorem divSubDivSameSubSubSubCancelRight {S : Set ℂ} (hS : CorollariesCondition_6 S)
    {O U : ℂ} (hO : O ∈ S) (hU : U ∈ S) :
    CorollariesCondition_6 ((fun z ↦ (z - O) / (U - O)) '' S) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  obtain ⟨q, hq⟩ := hS z hz w hw
  obtain ⟨r, hr⟩ := hS U hU O hO
  exact ⟨q / r, by rw [div_sub_div_same, sub_sub_sub_cancel_right, norm_div, hq, hr, Rat.cast_div]⟩

private theorem subEqZero_19 {T : Set ℂ} (hT : Collinear ℝ T) {O U z : ℂ}
    (hO : O ∈ T) (hU : U ∈ T) (hOU : O ≠ U) (hz : z ∈ T) : ((z - O) / (U - O)).im = 0 := by
  obtain ⟨v, hvImpl⟩ := (collinear_iff_of_mem hO).1 hT
  obtain ⟨r, hr⟩ := hvImpl z hz
  obtain ⟨s, hs⟩ := hvImpl U hU
  have hsvImpl : (s : ℂ) * v ≠ 0 := by
    have hd := sub_ne_zero.2 hOU.symm
    rwa [hs, vadd_eq_add, add_sub_cancel_right, Complex.real_smul] at hd
  have hv0Impl : v ≠ 0 := right_ne_zero_of_mul hsvImpl
  rw [hr, hs, vadd_eq_add, vadd_eq_add, add_sub_cancel_right, add_sub_cancel_right,
    Complex.real_smul, Complex.real_smul, mul_div_mul_right _ _ hv0Impl, ← Complex.ofReal_div,
    Complex.ofReal_im]

private theorem zEqAdd_2 {O U z : ℂ} (hOU : O ≠ U)
    (hz : ((z - O) / (U - O)).im = 0) : z = ((z - O) / (U - O)).re • (U - O) + O := by
  have hd : U - O ≠ 0 := sub_ne_zero.2 hOU.symm
  have hreImpl : (((z - O) / (U - O)).re : ℂ) = (z - O) / (U - O) :=
    Complex.ext (by simp) (by simp [hz])
  rw [Complex.real_smul, hreImpl, div_mul_cancel₀ _ hd, sub_add_cancel]

theorem encardENat : EncardConditionCondition := by
  intro B liftCondition_217 S T hS hTS hB hT
  have hMulLeT_2 : (B : ℕ∞) < T.encard := (ENat.natCast_lt_natCast.2 B.lt_succ_self).trans hB
  have hEncardEqLtOfLeOfLt : 1 < T.encard := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left 1 B) hB
  obtain ⟨O, hOT, U, hUT, hOU⟩ := Set.one_lt_encard_iff_nontrivial.1 hEncardEqLtOfLeOfLt
  have hd : U - O ≠ 0 := sub_ne_zero.2 hOU.symm
  set φ : ℂ → ℂ := fun z ↦ (z - O) / (U - O) with hφ
  have hinj : Function.Injective φ := fun z w h ↦ by
    simpa [hφ, div_left_inj' hd] using h
  refine ⟨{z ∈ S | (φ z).im = 0}, Set.sep_subset _ _, ?_, ?_⟩
  · have hRealEqTrue : (B : ℕ∞) < {w ∈ φ '' S | w.im = 0}.encard := by
      refine hMulLeT_2.trans_le ((hinj.injOn.encard_image).symm.le.trans (Set.encard_le_encard ?_))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨z, hTS hz, rfl⟩, subEqZero_19 hT hOT hUT hOU hz⟩
    have h0 : (0 : ℂ) ∈ φ '' S := ⟨O, hTS hOT, by simp [hφ]⟩
    have h1 : (1 : ℂ) ∈ φ '' S := ⟨U, hTS hUT, div_self hd⟩
    calc (S \ {z ∈ S | (φ z).im = 0}).encard
        = (φ '' (S \ {z ∈ S | (φ z).im = 0})).encard := (hinj.injOn.encard_image).symm
      _ ≤ {w ∈ φ '' S | w.im ≠ 0}.encard := by
          refine Set.encard_le_encard ?_
          rintro _ ⟨z, ⟨hCoeffMemS, hz⟩, rfl⟩
          exact ⟨⟨z, hCoeffMemS, rfl⟩, fun h ↦ hz ⟨hCoeffMemS, h⟩⟩
      _ ≤ 4 := liftCondition_217 _ (divSubDivSameSubSubSubCancelRight hS (hTS hOT) (hTS hUT)) h0 h1 hRealEqTrue
  · refine collinear_iff_exists_forall_eq_smul_vadd _ |>.2 ⟨O, U - O, fun z hz ↦ ?_⟩
    exact ⟨(φ z).re, zEqAdd_2 hOU hz.2⟩

end Corollaries.RationalDistanceSets
