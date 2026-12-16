module
public import P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum

@[expose] public section

namespace Corollaries

theorem leTransMax : CorollariesCondition_162 := by
  intro h δ hδ
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun W hΔ hminImpl => le_trans ?_ (hC W hΔ hminImpl)⟩
  have hle : |W.Δ| ≤ max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| := le_max_right _ _
  exact_mod_cast hle

end Corollaries
