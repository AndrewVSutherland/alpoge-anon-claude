module
public import P.ThetaIntegralModels.GenericSmoothness.AwayLocalization
public import P.ThetaIntegralModels.SiegelModularForms.HeightBound
public import P.ThetaIntegralModels.GenericSmoothness.ExpNeAlgebraMap
public import P.ThetaIntegralModels.SiegelModularForms.InfG

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem existsLeRflAIdentity (hN : SubringCarrier.IdealMvPolynomialCondition_33) (hN2 : SubringCarrier.InfiniteIsDomainCondition_2)
    (hB : SubringCarrier.IsDomainFiniteTypeCondition_4) (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : FactorialConditionCondition g c M) (hF : ∀ g' ≤ g, ArithmeticAbelianHeightsCondition_25 g' M) : ∃ T : ConeConeFrameData g M, T.PolynomialCyclotomicExpConeData := by
  obtain ⟨hfin, htrImpl, hgr, -, logHeightLeNum⟩ := hF g le_rfl
  have hradImpl := aIdentityLeRfl hL hF
  obtain ⟨P⟩ := rangeMemCoe hN hfin hgr
  obtain ⟨σ₀, n₂, hValuationGt, hn₂, h₀, h₂', hreg⟩ :=
    P.expNeAlgebraMap hN2 hradImpl (GenRootAlgebraMapWeightedData.heightBound_13 hB hg hL hF P)
  exact P.existsMvPolynomial_5 hRP hL.aIdentity hL.mDivisibility hfin htrImpl logHeightLeNum hradImpl σ₀ n₂ hValuationGt hn₂ h₀ h₂' hreg

theorem arithmeticAbelianHeights_291 (hN : SubringCarrier.IdealMvPolynomialCondition_33) (hN2 : SubringCarrier.InfiniteIsDomainCondition_2)
    (hB : SubringCarrier.IsDomainFiniteTypeCondition_4) (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : FactorialConditionCondition g c M) (hF : ∀ g' ≤ g, ArithmeticAbelianHeightsCondition_25 g' M) : Nonempty (ConeConeFrameData g M) :=
  let ⟨T, _⟩ := existsLeRflAIdentity hN hN2 hB hRP hg hL hF
  ⟨T⟩

theorem maxRange_5 (hN : SubringCarrier.IdealMvPolynomialCondition_33) (hN2 : SubringCarrier.InfiniteIsDomainCondition_2)
    (hB : SubringCarrier.IsDomainFiniteTypeCondition_4) (hRP : SubringCarrier.IsDomainIsNoetherianRingCondition_2) (hr : ArithmeticAbelianHeightsCondition_7) (hf : ArithmeticAbelianHeightsCondition_20) :
    ConeCondition_9 := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := existsRangeMemRange hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine arithmeticAbelianHeights_291 hN hN2 hB hRP hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end Arithmetic.AbelianHeights
