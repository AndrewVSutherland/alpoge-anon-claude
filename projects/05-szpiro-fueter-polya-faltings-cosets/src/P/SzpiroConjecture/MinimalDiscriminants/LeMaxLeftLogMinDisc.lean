module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

namespace Corollaries

open AbcStatement Real

private lemma addPos_5 {δ : ℝ} (hδ : 0 < δ) : 0 < δ / (36 + 5 * δ) := by
  positivity

private lemma addStrictBound_5 {δ : ℝ} (hδ : 0 < δ) : δ / (36 + 5 * δ) < 1 / 5 := by
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma mLeAdd_4 {δ M Z c : ℝ} (hδ : 0 < δ)
    (h : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M ≤ (1 + δ / (36 + 5 * δ)) * Z + c) :
    M ≤ (6 + δ) * Z + (36 + 5 * δ) / 6 * c := by
  have ht : 0 < 36 + 5 * δ := by positivity
  have hl : (1 - 5 * (δ / (36 + 5 * δ))) / 6 * M = 6 * M / (36 + 5 * δ) := by
    field_simp
    ring
  have hr : (1 + δ / (36 + 5 * δ)) * Z = (36 + 6 * δ) * Z / (36 + 5 * δ) := by
    field_simp
    ring
  rw [hl, hr, div_le_iff₀ ht] at h
  · rw [add_mul, div_mul_cancel₀ _ ht.ne'] at h
    nlinarith

public theorem leMaxLeftLogMinDisc : CorollariesCondition_109 := by
  intro h
  constructor
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (addPos_5 hδ) (addStrictBound_5 hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C, fun F _ _ hF W hW => ?_⟩
    have hb := mLeAdd_4 hδ (hC F hF W hW)
    have hm := le_max_left (logMinDisc W) (ht (jInv W) - log 1728)
    linarith
  · intro δ hδ d
    obtain ⟨C, hC⟩ := h _ (addPos_5 hδ) (addStrictBound_5 hδ) d
    refine ⟨(6 + δ) * 8 + (36 + 5 * δ) / 6 * C + log 1728, fun F _ _ hF W hW => ?_⟩
    have hb := mLeAdd_4 hδ (hC F hF W hW)
    have hm := le_max_right (logMinDisc W) (ht (jInv W) - log 1728)
    linarith

end Corollaries
