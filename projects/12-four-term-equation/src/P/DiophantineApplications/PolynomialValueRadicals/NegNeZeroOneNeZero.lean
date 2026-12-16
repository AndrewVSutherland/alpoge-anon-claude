module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition
public import P.DiophantineApplications.PolynomialValueRadicals.HeightOneSpectrumAsIdeal

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

private theorem logarithmicRadicalLeLog_2 (F : Type) [Field F] [NumberField F] (hP : NumberFieldHeightOneSpectrum_30) :
    logarithmicRadical (-1 : F) ≤ log 2 := by
  have hsetImpl : ∀ v : HeightOneSpectrum (𝓞 F),
      (v.valuation F (-1 : F) ≠ 1 ∨ v.valuation F ((-1 : F) - 1) ≠ 1) ↔ ((2 : ℕ) : 𝓞 F) ∈ v.asIdeal := by
    intro v
    have h1 : v.valuation F (-1 : F) = 1 := by simp
    have h2 : v.valuation F ((-1 : F) - 1) = v.valuation F (((2 : ℕ) : 𝓞 F) : F) := by
      rw [show (-1 : F) - 1 = -(((2 : ℕ) : 𝓞 F) : F) by simp; norm_num; rfl, Valuation.map_neg]
    rw [h2, h1]
    have hle := HeightOneSpectrum.valuation_le_one (K := F) v ((2 : ℕ) : 𝓞 F)
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F)]
    constructor
    · rintro (h | h)
      · exact absurd rfl h
      · exact lt_of_le_of_ne hle h
    · exact fun h => Or.inr h.ne
  have h := hP F 2 two_ne_zero
  simp only [Nat.cast_ofNat] at h ⊢
  unfold logarithmicRadical
  convert h using 2
  refine finsum_congr fun v => ?_
  have := hsetImpl v
  simp only [Nat.cast_ofNat] at this
  rw [propext this]

theorem negNeZeroOneNeZero : NumberFieldLogCondition_32 := by
  intro F _ _ δ B hδ hCompInProof_11
  have hne0 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hne1 : (-1 : F) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : F) = 0 := by push_cast; linear_combination -h
    exact two_ne_zero (Nat.cast_eq_zero.mp h2)
  have hh := hCompInProof_11 (-1) hne0 hne1
  have hFinrankIdentity : ht (-1 : F) = 0 := by
    simp [ht, Height.logHeight₁_neg, Height.logHeight₁_one]
  have hn := logarithmicRadicalLeLog_2 F heightOneSpectrumAsIdeal
  rw [hFinrankIdentity] at hh
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have : 0 ≤ logarithmicRadical (-1 : F) + B := nonneg_of_mul_nonneg_right hh hpos
  linarith

end Corollaries
