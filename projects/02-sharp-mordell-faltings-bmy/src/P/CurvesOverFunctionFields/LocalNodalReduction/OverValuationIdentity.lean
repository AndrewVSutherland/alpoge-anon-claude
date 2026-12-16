import P.CurvesOverFunctionFields.LocalNodalReduction.Ground
import P.CurvesOverFunctionFields.LocalNodalReduction.RedHa
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.LocalImpl

open Module
open scoped NNReal Classical

theorem overValuationIdentity : GroundAvoidsCentersCondition_4 := by
  intro G hS hAnalyticAtLeMax hClosureMembership hR hVx
  have cl := G.aevalEqAlgebraMap
  suffices h : FrameConditionEtaleCoordinates fun _ _ _ _ _ _ _ _ _ X _ S M => ∀ β, (∀ x, M.Over x β → x.valuationIdentity (M.gen X β) = X.K x) ∧
      M.mvPolynomialEqEval_2 X (-1) β.1 (M.gen X β) = 1 ∧ β.2.valuationIdentity (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β) = 0 ∧
      (β ∈ S.rangeBound → M.gen X (S.topInProof β) = -M.gen X β ∧ β.2.oneLeFinrank 1 (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β - 1)) by
    refine ⟨fun L Ω F _ _ _ _ _ _ t hB X b S M hM β => ?_, fun L Ω F _ _ _ _ _ _ t hB X b S M hM β =>
      (h L Ω F t hB X b S M hM β).2.2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := h L Ω F t hB X b S M hM β
    refine ⟨h1, h2, ?_, h3⟩
    by_cases hβ : β ∈ S.rangeBound
    · have := (h L Ω F t hB X b S M hM (S.topInProof β)).2.1
      rwa [(h4 hβ).1, EtaleCoordinates.mvPolynomialEqEval_2, neg_div, Valuation.map_neg] at this
    · rwa [S.rangeBoundIffTop.1 hβ]
  intro L Ω F _ _ _ _ _ _ t hB X b S M hM β
  have hV := hM.toValuationAlgebraMapInjRedData
  have basic : ∀ γ : S.endInProof, M.v γ.1 (X.D (M.par γ) / X.D (M.z γ.1)) = 1 := fun γ => by
    obtain ⟨h1, -, h2⟩ := hVx L Ω F t hB X b S M hM γ.1
    rw [map_div₀, (h1 _ (hM.par γ).1.2.1 fun c hc => ?_).2, div_self (by simpa using h2)]
    exact ((S.X γ.1).valueNeZero_19 cl.ratFunc cl.frameCondition cl.derivationCondition γ.2 (hM.par γ).2.1) (by simp [hc])
  have hD : ∀ γ : S.endInProof, X.D (M.par γ) ≠ 0 := fun γ h => by simpa [h] using basic γ
  obtain ⟨co, -, v1, -⟩ := hAnalyticAtLeMax L Ω F t hB X b S M hM β
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at v1
  have hn : M.v β.1 (if β ∈ S.rangeBound then M.par β else 1) = 1 := by split_ifs <;> simp [v1]
  have e : M.gen X β / X.D (M.z β.1) ^ (-1 : ℤ) =
      (if β ∈ S.rangeBound then M.par β else 1) / (X.D (M.par β) / X.D (M.z β.1)) := by
    rw [EtaleCoordinates.gen, zpow_neg_one, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
  have ho := (hM.par β).2.1
  have hu := β.2.evalIdentity_6 cl.ratFunc_3
  have hu0 := β.2.aevalIffNeZero cl.ratFunc_3
  have hr0 : M.red β.1 (M.par β) ≠ 0 := (hV.redIff v1.le).1 v1
  obtain ⟨d1, k1Impl⟩ := (S.X β.1).valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 β.2 ho
  have hrf : M.ratFuncEqTop X (-1) (M.gen X β) β.1 =
      (if β ∈ S.rangeBound then M.red β.1 (M.par β) else 1) / (S.X β.1).D (M.red β.1 (M.par β)) := by
    rw [EtaleCoordinates.ratFuncEqTop, e, hV.redIdentity_3 hn.le (basic β), ← hR L Ω F t hB X b S M hM β.1 _ v1.le, EtaleCoordinates.ratFuncEqTop, zpow_one]
    split_ifs <;> simp [hV.redEqOne]
  obtain ⟨-, hcusp, hgen, -⟩ := hS L S
  have hNeInProof : M.ratFuncEqTop X (-1) (M.gen X β) β.1 ≠ 0 := by
    rw [hrf]
    split_ifs <;> simp [hr0, d1]
  have hordImpl : β.2.valuationIdentity (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β) = 0 := by
    rw [β.2.valuationIdentityIdentity_2 cl.unfoldVAdd hNeInProof (hgen β).1, (hgen β).2, hcusp, hrf, k1Impl]
    split_ifs
    · rw [β.2.valuationIdentityIdentity_2 cl.unfoldVAdd hr0 d1, ho]
      ring
    · rw [one_div, β.2.orderIdentity cl.unfoldVAdd d1]
      ring
  refine ⟨fun x hx => ?_, by rw [EtaleCoordinates.mvPolynomialEqEval_2, e, map_div₀, hn, basic, div_one], hordImpl, fun hβ => ⟨?_, ?_⟩⟩
  · have := cl.ratFunc_9 Ω F X x _ (co x hx).2
    rw [map_sub, Derivation.map_algebraMap, sub_zero] at this
    rw [this, EtaleCoordinates.gen]
    split_ifs with hβ
    · rw [x.valuationIdentityIdentity_2 cl.unfoldVAdd hx0 (hD β), (hClosureMembership L Ω F t hB X b S M hM β).2.1 hβ x hx, zero_sub]
    · rw [one_div, x.orderIdentity cl.unfoldVAdd (hD β)]
  · obtain ⟨c, -, -, hc⟩ := (hM.par β).2.2 hβ
    have := congrArg X.D hc
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul] at this
    rw [EtaleCoordinates.gen, EtaleCoordinates.gen, if_pos hβ, if_pos (S.topMemRangeBound.2 hβ), ← neg_div, div_eq_div_iff (hD _) (hD _)]
    linear_combination this
  · have h1 := cl.ratFunc_27 L _ (S.X β.1) β.2 _ hr0
    rw [cl.ratFunc_18 L _ (S.X β.1) β.2 _ _ hu (Or.inr (by rw [β.2.valuationIdentityIdentity_2 cl.unfoldVAdd d1 hr0, ho, k1Impl]; omega)), ho] at h1
    have h2 : (M.ratFuncEqTop X (-1) (M.gen X β) β.1 / S.gen β)⁻¹ = (S.X β.1).D (M.red β.1 (M.par β)) / M.red β.1 (M.par β) *
        β.2.aevalIff_4 / (S.X β.1).D β.2.aevalIff_4 := by
      rw [hrf, FintFieldAlgRedData.gen, if_pos hβ, if_pos hβ, inv_div, div_eq_mul_inv, inv_div]
      ring
    have h3 := β.2.algebraMapInProof_11 cl (β.2.inrOrderIdentity cl (div_ne_zero hNeInProof (hgen β).1) hordImpl)
    rw [congrArg β.2.val h2, h1, Int.cast_one, map_one] at h3
    simpa only [inv_inv] using β.2.fieldSimpAlgebraMap cl h3

end Arithmetic.FunctionFieldCurves.LocalImpl
