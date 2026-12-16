module
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.LeAddRightGood
public import P.ResidueBoxFamilies.RationalPointProperty.Choice
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.RampProfiles

open Classical

theorem dimGen (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) (hT : CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce →
    ∀ C₀ β : ℝ, 0 < C₀ → 0 < β → β ≤ 1 / 20 → ∃ realInProof_101 : ℝ, 0 < realInProof_101 ∧ ∀ PosLinMonLinData : ℝ,
    ∃ C C' : ℝ, PosLinMonLinData ≤ C ∧ 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ N eq eq₁ : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧
      (PosLinMonLinData + 2 * realInProof_101) * n * Real.log n ≤ eq₁ * Real.log 2 ∧ (eq : ℝ) * Real.log 2 ≤ C * n * Real.log n ∧
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h U : ℝ), RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → n ≤ sc.n → sc.n ≤ 2000 * n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (NeZeroMatrixToNNRealData w sc h η β n (Fin ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ × Fin N) (2 ^ eq) (2 ^ eq₁)
        (matrixInProof_355 η n) ⌊Real.log ((n : ℝ) ^ (-realInProof_101)) / η⌋
        (C' * h * Fintype.card (ArtinLSeriesBaseCarrier ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (ArtinLSeriesBaseCarrier ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (ArtinLSeriesBaseCarrier ⌈((n : ℝ) ^ (-realInProof_101))⁻¹ ^ 2⌉₊ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  obtain ⟨naturalInProof_34, hW⟩ := leAddRightGood hH hT
  refine ⟨max naturalInProof_34 20, fun ce hce C₀ β hC₀ hβ hβ' => ?_⟩
  obtain ⟨realInProof_101, hValueNonneg_48, hW⟩ := hW ce (le_trans (le_max_left _ _) hce) C₀ β hC₀ hβ hβ'
  refine ⟨realInProof_101, hValueNonneg_48, fun PosLinMonLinData => ?_⟩
  obtain ⟨C, addSubgroupLam, hValueNonneg_47, pderivInProof_11⟩ := choice realInProof_101 hValueNonneg_48 PosLinMonLinData
  obtain ⟨C', hC', hW⟩ := hW addSubgroupLam
  refine ⟨C, C', hValueNonneg_47, hC', fun ϑ A hValuePos_4 => ?_⟩
  obtain ⟨h₀, hh₀, C₁, K, c₀, hW⟩ := hW ϑ A hValuePos_4
  refine ⟨h₀, hh₀, fun a => ?_⟩
  obtain ⟨a', c, -, pderivInProof_11⟩ := pderivInProof_11 ϑ h₀ a hValuePos_4 hh₀ C₁ K c₀
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, pderivInProof_11⟩ := pderivInProof_11 ce (le_trans (le_max_right _ _) hce) B
  obtain ⟨x₁, hW⟩ := hW B
  refine ⟨max x₀ x₁, fun x hx η hη₁ hη₂ n hn₁ hn₂ => ?_⟩
  obtain ⟨N, eq, eq₁, hN₁, hNa, heq, hEqBound_3, hLogEqMulNonneg_10, pderivInProof_11⟩ :=
    pderivInProof_11 x (le_trans (le_max_left _ _) hx) η hη₁ hη₂ n hn₁ hn₂
  refine ⟨N, eq, eq₁, hN₁, hNa, heq, hEqBound_3, hLogEqMulNonneg_10, fun w sc h U hS hn₃ hn₄ hU₁ hU₂ => ?_⟩
  obtain ⟨Θ, kl, hMap, subringInProof_13, R, W, hSt, hXBound, hR, hLogBound, hq₁, hq, hPolynomialMonicIntegral, hWDvdN, hY, hK₁, hK₂⟩ :=
    pderivInProof_11 sc h hS hn₃ hn₄
  exact hW x w sc h η _ Θ U n _ kl hMap subringInProof_13 R W N (2 ^ eq) (2 ^ eq₁) (le_trans (le_max_right _ _) hx) hSt rfl
    hn₁ hn₂ hn₃ hn₄ hη₂ hXBound hR hLogBound hq₁ hq hPolynomialMonicIntegral hWDvdN hY hU₁ hU₂ hN₁ hK₁ hK₂

end ArtinLSeries.Base
