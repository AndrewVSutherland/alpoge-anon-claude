module
public import P.ResidueBoxFamilies.CoefficientNets.ArtinLSeriesCondition
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.ResidueBoxFamilies.CoefficientNets.LogIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def ArtinLSeriesCondition : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c₀ sc g →
    SubringOrderExponentTestData c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (matrixInProof_47 𝓔 N) ∧
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (FamilyOperations.distDistBound (5 * m : ℝ≥0) id (mulNotMemNonunits 𝓔 N ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) ∧
        FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
              (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
              (C * m ^ 3 * √(ε * κ) + ResidueFamilyEstimates.oneInProof sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : ArtinLSeriesCarrier_2 G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : SpecAlgebraicClosureCarrier → FamImpl w (∀ α, ZMod (q α))) (ρ : SpecAlgebraicClosureCarrier → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, FamilyOperations.distLeAdd (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (zMod_51 𝓔 N) (x v)
            (FamImpl.productSubmodules fun _ : G => FamilyOperations.distDistBound (ρ v : ℝ≥0) id (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (δ' * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : ArtinLSeriesCarrier_2 G κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_3 g i₀ kl hMap (α.1.2, α.2)), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le (zMod_2 (q := fun _ => N₁)) (famInProof_3 ϖ Rx x)
              (FamilyOperations.add (FamImpl.filterLocal (5 * m + sumInProof_4 fun v => (ρ v : ℝ≥0))) (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + ResidueFamilyEstimates.oneInProof sc 7) * √(Fintype.card (ArtinLSeriesCarrier_2 G κ m)))

private theorem logBound_563 {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem hcomapLogIdentity (hF : LogCondition_11) (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ArtinLSeriesCondition := by
  obtain ⟨c₀, polynomialPadicAlgCl_2⟩ := submoduleExtMatrix hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, hcomapImpl, hc1, hc⟩ := polynomialPadicAlgCl_2 ce hce
  obtain ⟨C₀, hu⟩ := logIdentity_82 c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR hWEqPolynomial hG hPowEqPowLePowRight he hT ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51 hLe_78 hY hΘ realInProof_72 hPowBound_3 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ hLogIdentity_39
    hKlEqLog N _ hN hLogBound_38
  obtain ⟨𝓔, toNatInProof_18, hinj, heightLeFinrank, hallImpl⟩ := hc w sc g hR hWEqPolynomial hG hPowEqPowLePowRight he hT ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51 hLe_78 hY hΘ
    realInProof_72 hPowBound_3 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ hLogIdentity_39 hKlEqLog N hN hLogBound_38
  refine ⟨𝓔, toNatInProof_18, hinj, heightLeFinrank, fun R hR1 hR2Impl => ?_⟩
  obtain ⟨hs, hmodImpl, finiteIndexInProof_17⟩ := hallImpl R hR1 hR2Impl
  exact ⟨hs, hmodImpl, finiteIndexInProof_17, hu C c hcomapImpl hc1 w sc g hR hWEqPolynomial hG hPowEqPowLePowRight he hT ε Θ m κ hε hSubMemPow hη hκ hm hmn hMBound_6 hLe_51 hLe_78 (logBound_563 (hm.trans hmn) hΘ hY) hΘ realInProof_72
    hPowBound_3 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ hLogIdentity_39 hKlEqLog N hN hLogBound_38 𝓔 toNatInProof_18 hinj heightLeFinrank R hR1 hR2Impl hs hmodImpl finiteIndexInProof_17⟩

end ArtinLSeries.CoefficientNets
