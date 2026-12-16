import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition
import P.NumberFieldHouses.RestrictionOfScalars.MixedSpace
import P.NumberFieldHouses.RestrictionOfScalars.FractionalIdealLeFinrank

open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module

namespace Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

theorem resolveLeftMapZero {J : FractionalIdeal (𝓞 F)⁰ F} {x : mixedSpace F} {ε : ℝ} (hε : 0 < ε)
    (hD : √|(discr F : ℝ)| ≤ (6 / ε) ^ finrank ℚ F) (hx : x ∉ mixedSpaceInProof J ε) : InfinitePlaceDiscrCondition x ε J := by
  intro a ha b hb hab
  by_cases ha0 : a = 0
  · subst ha0
    have hb0Impl : b ≠ 0 := hab.resolve_left (by simp)
    obtain ⟨w, hw⟩ := fractionalIdealLeFinrank hb hb0Impl
    refine ⟨w, ?_⟩
    simp only [map_zero, mul_zero, add_zero, normAtPlace_apply]
    calc √|(discr F : ℝ)| * ((FractionalIdeal.absNorm J : ℚ) : ℝ) ≤ (6 / ε) ^ finrank ℚ F * w b ^ finrank ℚ F :=
          mul_le_mul hD hw (by exact_mod_cast FractionalIdeal.absNorm_nonneg J) (by positivity)
      _ = (6 * (w b / ε)) ^ finrank ℚ F := by rw [← mul_pow]; ring_nf
      _ ≤ (6 * max 0 (w b / ε)) ^ finrank ℚ F := by gcongr; exact le_max_right _ _
  · by_contra h
    push Not at h
    exact hx ⟨a, ha, ha0, b, hb, h⟩

theorem hIDiscr : NumberFieldFractionalIdealCondition_4 := by
  intro F _ _ I I' hI hI'
  obtain ⟨ε₁, hε₁, h₁⟩ := volumeBound_3 hI
  obtain ⟨ε₂, hε₂, h₂⟩ := volumeBound_3 hI'
  set s := √|(discr F : ℝ)|
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  set ε := min ε₁ (min ε₂ (6 / (s + 1)))
  have hε : 0 < ε := lt_min hε₁ (lt_min hε₂ (by positivity))
  have hD : s ≤ (6 / ε) ^ finrank ℚ F := by
    have h6Impl : s + 1 ≤ 6 / ε := by
      rw [le_div_iff₀ hε]
      calc (s + 1) * ε ≤ (s + 1) * (6 / (s + 1)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = 6 := by field_simp
    calc s ≤ 6 / ε := by linarith
      _ ≤ (6 / ε) ^ finrank ℚ F := le_self_pow₀ (by linarith) finrank_pos.ne'
  set D := fundamentalDomain (latticeBasis F)
  have hA := h₁ ε hε (min_le_left _ _)
  have hB := h₂ ε hε ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : volume ((mixedSpaceInProof I ε ∪ mixedSpaceInProof I' ε) ∩ D) < volume D := by
    have hle : volume ((mixedSpaceInProof I ε ∪ mixedSpaceInProof I' ε) ∩ D) ≤
        volume (mixedSpaceInProof I ε ∩ D) + volume (mixedSpaceInProof I' ε ∩ D) := by
      rw [Set.union_inter_distrib_right]; exact measure_union_le _ _
    refine hle.trans_lt ?_
    have hDt : volume D ≠ ⊤ := (fundamentalDomain_isBounded (latticeBasis F)).measure_lt_top.ne
    have hA' : volume (mixedSpaceInProof I ε ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    have hB' : volume (mixedSpaceInProof I' ε ∩ D) ≠ ⊤ := ne_top_of_le_ne_top hDt (measure_mono Set.inter_subset_right)
    rw [← ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨hA', hB'⟩) hDt, ENNReal.toReal_add hA' hB']
    rw [← ENNReal.toReal_lt_toReal (by finiteness) hDt, ENNReal.toReal_mul] at hA hB
    norm_num at hA hB
    linarith
  obtain ⟨x, hxD, hx⟩ : ∃ x ∈ D, x ∉ mixedSpaceInProof I ε ∪ mixedSpaceInProof I' ε := by
    by_contra h
    push Not at h
    exact (lt_irrefl _) (hlt.trans_le (measure_mono fun y hy => ⟨h y hy, hy⟩))
  rw [Set.mem_union, not_or] at hx
  exact ⟨x, ε, hε, resolveLeftMapZero hε hD hx.1, resolveLeftMapZero hε hD hx.2⟩

end Arithmetic.AllDegreesForm
