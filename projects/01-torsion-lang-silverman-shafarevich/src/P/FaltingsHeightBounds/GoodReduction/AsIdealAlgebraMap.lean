module
public import P.FaltingsHeightBounds.GoodReduction.IsCompositumAlgebraMapCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_2

open NumberField IsDedekindDomain

public theorem asIdealAlgebraMap : NumberFieldHeightOneSpectrum_56 := by
  intro L _ _ w V hint hw c
  have hinv : ∀ d : 𝓞 L, d ∉ w.asIdeal → (algebraMap (𝓞 L) L d)⁻¹ ∈ V := by
    intro d hd
    by_contra hCombEqSubMem
    have hdle : V.valuation (algebraMap (𝓞 L) L d) ≤ 1 := (V.valuation_le_one_iff _).mpr (hint d)
    have hdltImpl : V.valuation (algebraMap (𝓞 L) L d) < 1 := by
      refine lt_of_le_of_ne hdle fun h => hCombEqSubMem ?_
      rw [← V.valuation_le_one_iff, map_inv₀, h, inv_one]
    obtain ⟨t, r, hr, htrImpl⟩ := Ideal.IsMaximal.exists_inv w.isMaximal hd
    have hr' : algebraMap (𝓞 L) L r = 1 - algebraMap (𝓞 L) L t * algebraMap (𝓞 L) L d := by
      have h := congrArg (algebraMap (𝓞 L) L) htrImpl
      rw [map_add, map_mul, map_one] at h
      rw [← h]
      ring
    have htd : V.valuation (algebraMap (𝓞 L) L t * algebraMap (𝓞 L) L d) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (hint t))) hdltImpl
    have hr1 : V.valuation (algebraMap (𝓞 L) L r) = 1 := by
      rw [hr']
      exact Valuation.map_one_sub_of_lt _ htd
    have hr0 : algebraMap (𝓞 L) L r ≠ 0 := fun h => by
      rw [h, map_zero] at hr1
      exact zero_ne_one hr1
    refine hw r hr (algebraMap (𝓞 L) L r)⁻¹ ?_ (mul_inv_cancel₀ hr0)
    rw [← V.valuation_le_one_iff, map_inv₀, hr1, inv_one]
  have hd0Impl : ∀ d : w.asIdeal.primeCompl, algebraMap (𝓞 L) L (d : 𝓞 L) ≠ 0 := by
    intro d h
    apply d.2
    rw [(IsFractionRing.injective (𝓞 L) L) (h.trans (map_zero _).symm)]
    exact w.asIdeal.zero_mem
  have hle : ∀ x : L, w.valuation L x ≤ 1 → x ∈ V := by
    intro x hx
    obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
    have hx' : x = algebraMap (𝓞 L) L n * (algebraMap (𝓞 L) L (d : 𝓞 L))⁻¹ := by
      rw [← hnd, mul_inv_cancel_right₀ (hd0Impl d)]
    rw [hx']
    exact mul_mem (hint n) (hinv d d.2)
  refine ⟨fun hc => ?_, hle c⟩
  by_contra hgt
  push_neg at hgt
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hgt
  have hValuationEqBy_52 : w.valuation L c⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w c⁻¹ hValuationEqBy_52.le
  have hn : n ∈ w.asIdeal := by
    have h : w.valuation L (algebraMap (𝓞 L) L n) < 1 := by
      rw [← hnd, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (w.valuation_le_one _)) hValuationEqBy_52
    exact (w.valuation_lt_one_iff_mem (K := L) n).mp h
  refine hw n hn (c * (algebraMap (𝓞 L) L (d : 𝓞 L))⁻¹) (mul_mem hc (hinv d d.2)) ?_
  change algebraMap (𝓞 L) L n * _ = 1
  rw [← hnd, mul_mul_mul_comm, inv_mul_cancel₀ hc0, mul_inv_cancel₀ (hd0Impl d), one_mul]

end Arithmetic.AbelianHeights.Neron.NumberFieldSubalgebraCondition_2
