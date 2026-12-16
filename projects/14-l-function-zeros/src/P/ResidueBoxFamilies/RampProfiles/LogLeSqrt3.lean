module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition2
public import P.ResidueBoxFamilies.RampProfiles.LogLePow6
public import P.ResidueBoxFamilies.RampProfiles.LogLePow3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition

open Classical

theorem logLeSqrt_3 (hH : NeZeroMeasurableConditionCondition) (hT : ArtinLSeries.CoefficientNets.ArtinLSeriesCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ C : ℝ, 1 ≤ C ∧
    ∀ A : ℝ, ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (unpairPair : ℕ) (D R o ε U δ : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → ExpCondition_2 η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ unpairPair →
    (unpairPair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : NeZeroMvPolynomialMatrixBoxData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      (∃ ζ : ∀ α : σ₀ × Fin (r + 1), NeZeroFamZModCellData w sc q' ((matrixInProof_103 r (g α.1) α.2).of_applyInProof h η),
        (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) ∧
        CondSuccCondition (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))))) ∧
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun α : σ₀ × Fin (r + 1) => (matrixInProof_103 r (g α.1) α.2).of_applyInProof h η)
        (famBox_10 r S.st.y q' (Real.toNNReal (2 / 5 * h)) unpairPair) (3 * sc.n * Real.log sc.Y) (U - C * sc.n - c * Real.log sc.T)
        (C * δ + C * r ^ 2 * o + Θ ^ (-A)) := by
  obtain ⟨hMaxInProof_3, hN⟩ := PowLeRpowNegOneTheory.logLePow_78 hH hT
  obtain ⟨hSide_7, hA⟩ := PowLeRpowNegOneTheory.logLePow_53 hH hT
  refine ⟨max hMaxInProof_3 hSide_7, fun ce hce => ?_⟩
  obtain ⟨subringConditionYPairCondition, hN⟩ := hN ce (le_of_max_le_left hce)
  obtain ⟨CA, hA⟩ := hA ce (le_of_max_le_right hce)
  refine ⟨max (max subringConditionYPairCondition CA) 1, le_max_right _ _, fun A => ?_⟩
  obtain ⟨cN, hN⟩ := hN (max (max subringConditionYPairCondition CA) 1) ((le_max_left subringConditionYPairCondition CA).trans (le_max_left _ _)) A
  obtain ⟨isAdicCompleteIdeal_2, hA⟩ := hA (max (max subringConditionYPairCondition CA) 1) ((le_max_right subringConditionYPairCondition CA).trans (le_max_left _ _)) A
  refine ⟨max cN isAdicCompleteIdeal_2, ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ unpairPair D R o ε U δ h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 expInProof_148 depInProof_132 memComplSingletonIff_4 memComplSingletonIff_6 memComplSingletonIff h21 memComplSingletonIff_2 h23 zModCastHom_3 S
  exact ⟨hN (max cN isAdicCompleteIdeal_2) (le_max_left _ _) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 expInProof_148 depInProof_132 memComplSingletonIff_4 memComplSingletonIff_6 memComplSingletonIff h21 memComplSingletonIff_2 h23 zModCastHom_3 S,
    hA (max cN isAdicCompleteIdeal_2) (le_max_right _ _) Θ B x w sc h η m r σ₀ g q q' unpairPair D R o ε U δ h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 expInProof_148 depInProof_132 memComplSingletonIff_4 memComplSingletonIff_6 memComplSingletonIff h21 memComplSingletonIff_2 h23 zModCastHom_3 S⟩

end ArtinLSeries.RampProfiles
