import P.VojtaSharpForm.GermDepthBounds.SizeDepthCondition

noncomputable section
namespace Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
open MvPolynomial NumberField Module Matrix Arithmetic.V.SharpForm

theorem fIdentityHmult (dim : GermCardCondition) (coord : GermInjectiveCondition) (basis : CharZeroGermCondition_9) (ext : CharZeroGermCondition_8)
    (val : GermMvPolynomialCondition_2) (rootInProof : MvPolynomialBoundedDegreeCondition_6) (ready : GermDepthCondition_2) (lift : NumberFieldGermCondition_8) (level : NumberFieldGermCondition_6)
    (short : GermDepthCondition) (rangeMemNonunits : NumberFieldGermCondition_9) (reindex : CharZeroMatrixCondition_4) (mono : NumberFieldMatrixCondition_38) (topEqLam : SizeDepthCondition_4) :
    LangConditionCondition := by
  intro hreg fIdentity hmult hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard algebraMapInProof_156 hT hc hsurj hunits halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := algebraMapInProof_156.2.2.2.1
  have hCoeffMemL : arithmeticExplicitInequalities_2 a β ≤ L := algebraMapInProof_156.2.1
  obtain ⟨m, hm, -⟩ := algebraMapInProof_156.2.2.2.2
  obtain ⟨hJImpl, hLogBound_38, hΛ⟩ := topEqLam hmult a β X L m (finrank ℚ F) J ha (by omega) hX hCoeffMemL hm
  obtain ⟨hReadyHmult, hLeRflIdentity_16⟩ := ready hreg hmult 𝒢 a β X L J hs algebraMapInProof_156
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg fIdentity coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    hReadyHmult hT (fun k => (hc k).1) hsurj hunits halg
  obtain ⟨hlevel, hHlevelHrows, hvalImpl, hrows⟩ := level hreg rootInProof ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph hJImpl hs hγ hCoeffMemL
    hLeRflIdentity_16 hc hτ hU hli
  obtain ⟨e₀, hdetImpl, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs algebraMapInProof_156 hlevel hHlevelHrows
  obtain ⟨e, hSeminorm_2, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.mvPolynomialIffEval 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ hdetImpl
  refine ⟨e, hSeminorm_2, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + dimInProof (arithmeticExplicitInequalities_2 a β) 1 + dimInProof (arithmeticExplicitInequalities_2 a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', differentiableOnEqExp, valuationWithZero_4⟩ := rangeMemNonunits hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (arithmeticExplicitInequalities_2 a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(hlevel.1.2 l).2, hvalImpl l⟩) hrows hball s I₀
  refine ⟨N', hN', differentiableOnEqExp.trans hLogBound_38, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ valuationWithZero_4

end Arithmetic.V.SharpForm.GermDepthTheory_2.GermDepthTheory
