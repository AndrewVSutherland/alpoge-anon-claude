import P.FixedDegreeWittMethod.InfinitePlaceShapes.NumberFieldFactorialCondition

noncomputable section
namespace Arithmetic.FixedDegree
open NumberField Arithmetic.V.GrowthSteps Arithmetic.RelativeForm
open Arithmetic.One (AbsoluteValueMatrixCondition)

theorem infinitePlaceHbalanced (hz : NumberFieldMatrixCondition_11) (hh : NumberFieldRelativeInequalityAt_2)
    (hb : NumberFieldFactorialCondition) (hfc : NumberFieldMatrixCondition_19) (hn : CardBoundCondition) (hfi : CardBoundCondition_4)
    (hu : CardBoundCondition_3) (he : CardBoundCondition_2) (hrel : NumberFieldFinitePlaceCondition_12) (hinf : InfinitePlaceCardBoundCondition)
    (hfin : FinitePlaceCardBoundCondition) (heightOneSpectrum_6 : FinrankCondition_3) (hg : FinrankSizeCondition) (hm : SizeLogCondition)
    (hx : NumberFieldInfinitePlaceCondition_9) (hend : FinrankCondition_4) (hMulEqZero_10 : NumberFieldInfinitePlaceCondition_7) : ArithmeticFixedDegreeCondition_6 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infinitePlaceInProof κ₁ S ν L hk hs hK hbalanced
    hTSubsetIcc hKW hθ hT hTotalDegreeLeG hL isIntegralInProof_181 hJImpl hxJ hsvImpl hAevalIdentity_26 hUnivEqCardLeUniv hminImpl hPowBound_81
  obtain ⟨hKLeG, hsg, hJ0Impl⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK hTSubsetIcc hKW hT hTotalDegreeLeG hJImpl
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg hJ0Impl (Nat.cast_nonneg _)) isIntegralInProof_181.ne_zero isIntegralInProof_181.dual)
      hsvImpl
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs hKLeG hsg isIntegralInProof_181 hAevalIdentity_26 hJImpl hsvImpl
  let d : NumberFieldMatrixInfinitePlaceData F s r := ⟨K, D, W, T, y, existsLogCard 0 2 g, J, x, ν, L, u, infinitePlaceInProof, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V isIntegralInProof_181.ne_zero isIntegralInProof_181.dual hminImpl.1
  obtain ⟨φ, hφ, κ, τ, hcard, hValueNeZero_21, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have hInlIdentity_17 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : DepTauCardDepData (Fin s ⊕ Fin r)).ShiftCondition W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have hNeInProof : Nonempty φ := ⟨(hsurj _ hInlIdentity_17 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : DepTauCardDepData (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.ShiftCondition W then (hsurj κ' h τ').choose else Classical.choice hNeInProof
  let ch : ShapeOrderClsShapeData s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : FactorialRelativeInequalityAt d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, hbalanced, hTSubsetIcc, hKW, hθ, hT, hTotalDegreeLeG, hL, isIntegralInProof_181, hJImpl, hxJ, hsvImpl, hAevalIdentity_26, hUnivEqCardLeUniv, hminImpl, hPowBound_81,
      rfl⟩
  have hc : ShapeClsCondition d g ch := by
    refine ⟨hValueNeZero_21, fun κ' h τ' => ?_, hπ, hl₁⟩
    have hAevalIdentity_7 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.ShiftCondition W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [hAevalIdentity_7]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.cardBound_3 ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.finrankEqLogHeight ch e, d.clsInfinitePlace ch, d.clsMatrix ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact hend hMulEqZero_10 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact heightOneSpectrum_6 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end Arithmetic.FixedDegree
