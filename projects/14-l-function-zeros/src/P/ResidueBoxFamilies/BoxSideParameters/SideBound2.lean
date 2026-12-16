module

public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroMatrixToNNRealData
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.EntropyEstimates.ScaleWindowEstimates.LogCondition
public import P.ResidueBoxFamilies.BoxSideParameters.LogBound
public import P.ResidueBoxFamilies.BoxSideParameters.SideN
public import P.ResidueBoxFamilies.BoxSideParameters.MulNonneg
public import P.ResidueBoxFamilies.BoxSideParameters.PowBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem sideBound_3 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) (hF : ArtinLSeries.Filter.LogCondition_11) :
    ∃ (naturalInProof_34 : ℕ) (C₁ : ℝ), ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → AddMonoidAlgebraCondition η f → ExpCondition_14 cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h E ρ o ε U δ : ℝ), RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      ArtinLSeriesCondition_4 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : NeZeroMatrixToNNRealData w sc h η β ⌊cp * m / 2⌋₊ (DerivationParCondition m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (matrixInProof_353 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * matrixMatrix_8 η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ N₁, NeZeroFamZModCellData w sc (2 ^ eq) ((matrixInProof_353 f α).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition S.y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (ArtinLSeriesCarrier_3 m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨hMulNonneg_8, hW⟩ := NSideTheory.mulNonneg_8 hH hT
  refine ⟨hMulNonneg_8, 2, fun ce hce β cp hβ hAddBound_15 hcp => ?_⟩
  obtain ⟨maxInProof_13, smoothCurve_4, hW⟩ := hW ce hce cp hcp
  obtain ⟨subringMvPolynomial_2, hCf, hN⟩ := NSideTheory.sideLeLog maxInProof_13 smoothCurve_4 cp hcp
  refine ⟨subringMvPolynomial_2, hCf, fun ϑ A₁ hValuePos_4 hA₁ => ?_⟩
  obtain ⟨cW, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ hValuePos_4 hA₁ cW a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η hOneBound_22 hLe_52 n hn1 hn2 m hm1 hm2Impl Λ _ _ _ f e₀ side hΛ sizesInProof_7 sideInProof_9 hfm hs1 hs2Impl he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, carrierInProof_14, hOneNeZero, hOrder_17, nEq_2, hN1, isIntegralInProof_183, hNEq, hByIdentity_71, hNEq_2, hNEq_3, hN⟩ :=
    hN x hx η hOneBound_22 hLe_52 n hn1 hn2 m hm1 hm2Impl (Fintype.card Λ) Fintype.card_pos hΛ side hs1 hs2Impl
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, isIntegralInProof_183, hNEq, hByIdentity_71, hNEq_2, hNEq_3, ?_⟩
  intro w sc h E ρ o ε U δ hS hn hE0 hE hρ extInProof hU2Impl hONonneg_2 ho hε0 hε hValueNonneg _ psumInProof
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.tEqLeSelfPowLe hS.hPowLeH (logBound_201 hS (by linarith)) hS.hLogBound_5 (NSideTheory.oneBound_40 hS) hE0 hE hρ
    hONonneg_2 ho hε0 hε hValueNonneg extInProof hU2Impl
  exact hW c subringMvPolynomial_2 A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' carrierInProof_14 hOneNeZero hOrder_17 nEq_2 w sc h E ρ o ε U δ hcc hS
    hn hβ hAddBound_15 sizesInProof_7 sideInProof_9 hfm he₀ hE0 hε0 hValueNonneg hONonneg_2 hnum psumInProof

end ArtinLSeries.RampProfiles
