module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition3

@[expose] public section

namespace Corollaries

theorem corollariesInProof_264 (hr : NumberFieldWeierstrassCurveCondition_77) (ho : NumberFieldWeierstrassCurveCondition_43) (he : NumberFieldWeierstrassCurveCondition_112)
    (hc : NumberFieldPrimeCondition_30) : NumberFieldWeierstrassCurveCondition_93 := by
  obtain ⟨B, hB⟩ := he
  obtain ⟨C, hC⟩ := hc B
  refine ⟨C, fun F _ _ W p T hΔ hp h3 hT hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hC F p _ ρ hp h3 h0 hw (hB F W p T ρ hΔ hp h3 hT hρ)

theorem corollariesInProof_248 (ho : NumberFieldWeierstrassCurveCondition_78) (hc : NumberFieldPrimeCondition_19) : NumberFieldWeierstrassCurveCondition_88 := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
    hC F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)⟩

end Corollaries
