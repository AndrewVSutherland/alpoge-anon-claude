import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem fullPole : HeightTransferCondition := by
  intro hC hK pderivInProof_11 L Ω F _ _ _ _ _ _ b S V hb hV X B f hT π hπ β
  have ch := pderivInProof_11 L Ω F b S V hb hV f hT.full
  obtain ⟨p, hp, hA⟩ := hT.pole
  have hx : ∀ c, X.x - algebraMap Ω F c ≠ 0 := fun c h => by
    have := X.hD
    rw [sub_eq_zero.1 h] at this
    simp at this
  have hc : π.2 - π.1 ≠ 0 := sub_ne_zero.2 (Finset.mem_offDiag.1 hπ).2.2.symm
  have hbc : 0 < b (π.2 - π.1) := by simpa [pos_iff_ne_zero] using hc
  have hc' : algebraMap Ω F (π.2 - π.1) ≠ 0 := (_root_.map_ne_zero _).2 hc
  set c := π.2 - π.1 with hCEqAdd
  set h := algebraMapInProof_19 X.x p π with hh
  have submoduleSubfield_5 : h ∈ V.A Ω f := hA π hπ
  have listHeightLog : h ≠ 0 := div_ne_zero hc' (hx _)
  have hr : ∀ γ, V.CoeffEvalCondition f γ → V.v γ.1 h ≤ 1 ∧ V.CoeffEvalCondition h γ := fun γ hγ => ⟨submoduleSubfield_5.2 _, ch.reg h submoduleSubfield_5 γ hγ⟩
  have key : ∀ e, metricStrictBound X.x e (e + π.2 - π.1) * h = 1 - algebraMap Ω F ((e - p π) / c) * h := fun e => by
    have : e + π.2 - π.1 - e = c := by rw [hCEqAdd]; ring
    simp only [metricStrictBound, this, hh, algebraMapInProof_19, ← hCEqAdd, map_div₀, map_sub (algebraMap Ω F) e]
    field_simp [hx (p π)]
    ring
  have hκ : ∀ e, b (e - π.1) ≤ b c → b ((e - p π) / c) ≤ 1 := fun e he => by
    rw [map_div₀, div_le_one₀ hbc]
    simpa using b.map_sub_le he (hp.ofRealEqZero π hπ).le
  have withLpEqStar : ∀ γ, V.CoeffEvalCondition f γ → ∀ e, b (e - π.1) ≤ b c → (V.AevalNormCondition γ (metricStrictBound X.x e (e + π.2 - π.1)) ↔
      b (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) < 1) := fun γ hγ e he => by
    have h1 := algebraMapInProof_31 hC hV (logBound_187 hC hb hV (hr γ hγ)) (algebraMapBound_6 hC hb hV (hκ e he)).1
      (algebraMapBound_6 hC hb hV (hκ e he)).2
    rw [← algebraMapIff_9 (β := γ) hC hb hV]
    have e1 : algebraMap Ω F (1 - (e - p π) / c * algebraMap L Ω (V.ev γ h)) = metricStrictBound X.x e (e + π.2 - π.1) * h +
        (h - coeffEqSupport Ω (V.ev γ h)) * algebraMap Ω F ((e - p π) / c) := by
      rw [key, map_sub, map_mul, map_one]; ring
    rw [e1]
    refine ⟨fun h2 => arithmeticInProof_229 hC hV (algebraMapInProof_31 hC hV h2 (hr γ hγ).1 (hr γ hγ).2) h1, fun h2 => ?_⟩
    have h3 : V.AevalNormCondition γ (metricStrictBound X.x e (e + π.2 - π.1) * h) := by simpa using redIdentityUnfoldVAdd hC hV h2 h1
    have h4 : ¬V.AevalNormCondition γ h := fun h4 => notNotInProof_2 (β := γ) hC hb hV (by
      have := arithmeticInProof_229 hC hV h3 (algebraMapInProof_31 hC hV h4 (algebraMapBound_6 hC hb hV (hκ e he)).1 (algebraMapBound_6 hC hb hV (hκ e he)).2)
      rw [key] at this
      simpa [mul_comm] using this)
    have h5 := addDistinct hC hV (hr γ hγ) h4
    simpa [listHeightLog] using algebraMapInProof_31 hC hV h3 h5.2.2.1 h5.2.2.2
  have out : ∀ γ, V.CoeffEvalCondition f γ → (V.AevalNormCondition γ (metricStrictBound X.x π.1 π.2)⁻¹ ↔ V.ev γ h = 0) := fun γ hγ => by
    have mvPolynomialInProof := key π.1
    rw [add_sub_cancel_left] at mvPolynomialInProof
    have hd : metricStrictBound X.x π.1 π.2 ≠ 0 := div_ne_zero (hx _) hc'
    have hk := hκ π.1 (by simp)
    have r1 : V.v γ.1 (metricStrictBound X.x π.1 π.2 * h) ≤ 1 ∧ V.CoeffEvalCondition (metricStrictBound X.x π.1 π.2 * h) γ := by
      have := dimInProof_7 hC hV (algebraMapBound_6 (β := γ) (c := 1) hC hb hV (by simp))
        (polynomialIdentity_5 hC hV (algebraMapBound_6 (c := -((π.1 - p π) / c)) hC hb hV (by rwa [Valuation.map_neg])) (hr γ hγ))
      rw [mvPolynomialInProof]
      simpa only [map_one, map_neg, neg_mul, ← sub_eq_add_neg] using this
    refine ⟨fun h2 => ((aevalIff_9 hC).1 ?_).2.2, fun h2 => ?_⟩
    · simpa [hd] using algebraMapInProof_31 hC hV h2 r1.1 r1.2
    · have h3 : V.AevalNormCondition γ h := (aevalIff_9 hC).2 ⟨(hr γ hγ).1, (hr γ hγ).2, h2⟩
      have h4 : ¬V.AevalNormCondition γ (metricStrictBound X.x π.1 π.2 * h) := fun h4 => notNotInProof_2 (β := γ) hC hb hV (by
        have := arithmeticInProof_229 hC hV h4 (algebraMapInProof_31 hC hV h3 (algebraMapBound_6 hC hb hV hk).1 (algebraMapBound_6 hC hb hV hk).2)
        rw [mvPolynomialInProof] at this
        simpa [mul_comm] using this)
      have h5 := addDistinct hC hV r1 h4
      have := algebraMapInProof_31 hC hV h3 h5.2.2.1 h5.2.2.2
      rwa [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ listHeightLog, mul_one] at this
  refine ⟨fun β' hg => ⟨?_, fun e he => ?_⟩, fun y e hy hyx hyeImpl heB he => ?_⟩
  · rw [out β hg.1, out β' hg.2.1, hg.2.2 h submoduleSubfield_5]; exact id
  · rw [withLpEqStar β hg.1 e he, withLpEqStar β' hg.2.1 e he, hg.2.2 h submoduleSubfield_5]; exact id
  · rw [withLpEqStar β hy.1 e he]
    have hyh : y.oneLeFinrank 0 h := submoduleSubfield_5.1 y hy.2.1
    have e2 : h * (X.x - algebraMap Ω F (p π)) = algebraMap Ω F c := div_mul_cancel₀ _ (hx _)
    have e3Impl : y.val h * (e - p π) = c := by
      have := congrArg y.val e2
      rwa [y.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 hyh
        (y.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop hyx (y.algebraMapInProof_4 hC.ratFunc _)), y.valuationBound_11 hC hyx (y.algebraMapInProof_4 hC.ratFunc _),
        y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2,
        hyeImpl] at this
    have e4 : 1 - (e - p π) / c * algebraMap L Ω (V.ev β h) =
        (y.val h - algebraMap L Ω (V.ev β h)) * ((e - p π) / c) := by
      rw [sub_mul, ← mul_div_assoc, e3Impl, div_self hc, mul_comm]
    rw [e4, map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hy.2.2 h submoduleSubfield_5) (hκ e he)

end Arithmetic.FunctionFieldCurves.NodalReduction
