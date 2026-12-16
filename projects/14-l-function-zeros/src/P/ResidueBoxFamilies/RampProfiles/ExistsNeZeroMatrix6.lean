module

public import P.ResidueBoxFamilies.RampProfiles.NeZeroMatrixSubringBoxData
public import P.ResidueBoxFamilies.RampProfiles.MatrixGt2
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.RampProfiles.AddBoundThinThinData
public import P.ResidueBoxFamilies.RampProfiles.Quantitative
public import P.ResidueBoxFamilies.RampProfiles.ArtinLSeriesCondition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RampProfiles.NEqSqrtTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates ArtinLSeries.FilterExpCondition ArtinLSeries.RampProfiles

open Classical

theorem existsNeZeroMatrix_10 (hH : NeZeroMeasurableConditionCondition) : ∃ (naturalInProof_34 : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (n m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (N' eq eq₂ : ℕ) (q₃ : ℕ) [NeZero q₃] (k₀ : ℤ) (a b : σ₀ × Fin (r + 1) → MatrixInProof)
      (D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em : ℝ),
    RpowLeRpowOfExponentLeRpowOneTheory.AddBoundThinThinData ce c B x sc h → sc.n = n → PowLeNamesEtaBoxData c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    Θ ^ 25 ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → N' * D ≤ h * sc.T / 2 → (m : ℝ) ≤ n → 0 < η → η ≤ 1 / 10000 →
    (∀ α, (a α).SubringLamCondition m 0 (logInProof_3 η)) → (∀ α, (b α).SubringLamCondition r k₀ ⌈Real.log 2 / η⌉) → k₀ ≤ 0 →
    c * Real.log (h * sc.T) ≤ n → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ eq₂ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    Real.exp (-(k₀ * η)) ≤ Θ → ((2 : ℝ) ^ eq₂) * sc.T ^ 10 ≤ 2 ^ eq → (q₃ : ℝ) * sc.T ^ 10 ≤ 2 ^ eq₂ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q₃ → eq * Real.log 2 ≤ Θ → 1 ≤ R → R ≤ Θ → Nonempty σ₀ → (r : ℝ) ≤ sc.n → subringInProof_5 = sc.T ^ (1 / 1000 : ℝ) → 0 ≤ D → D ≤ h * sc.T →
    0 ≤ e → e ≤ 1 / 2 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ δ₁ → 0 ≤ em → 0 ≤ neZeroSubring → neZeroSubring ≤ sc.T ^ (1 / 100 : ℝ) →
    NeZeroMatrixSubringBoxData_2 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ eq₂) q₃ a b (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ subringInProof_5 neZeroSubring
      em →
    Nonempty (NeZeroMatrixSubringBoxData w sc h η ((σ₀ × Fin (r + 1)) × Fin N') (2 ^ eq₂) q₃ (fun α => matrixInProof_111 (a α.1) (1 / 2))
      (fun α => b α.1) 0 (1 / 2)
      (N' * (D - h * (∑ α, MatrixInProof.wt (matrixInProof_146 (a α) (1 / 2)) η m 0 (logInProof_3 η)) * (eq * Real.log 2)) +
        C * h * Fintype.card (σ₀ × Fin (r + 1)) * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N') (Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ))) (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * e + ResidueFamilyEstimates.oneInProof sc 9) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T) (C * δ + ResidueFamilyEstimates.oneInProof sc 9)
      (δ₁ + ResidueFamilyEstimates.oneInProof sc 9) subringInProof_5 (C * N' * (neZeroSubring + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨naturalInProof_34, C, hC, hc⟩ := matrixGt_51 hH
  refine ⟨naturalInProof_34, C, hC, fun ce hce => ?_⟩
  obtain ⟨c, hc'⟩ := hc ce hce
  refine ⟨c, ?_⟩
  intro Θ B x w sc h η n m r σ₀ _ _ N' eq eq₂ q₃ _ k₀ a b D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em
    h01Impl hAddSubgroupBound hAddNeZero_2 hBijectiveKerEqBy hLogEqBy_73 hHcases_3 sqrtInProof_31 hPowEqBy_34 hPowEqRpowNonneg_6 h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 expInProof_148 depInProof_132 memComplSingletonIff_4 memComplSingletonIff_6 memComplSingletonIff
    h21 memComplSingletonIff_2 h23 zModCastHom_3 memComplSingletonIff_5 memComplSingletonIff_7 memComplSingletonIff_3 pointsInProof_14 pointsInProof_17 hPowBound_74 h31 h32 famCondition_2 ltTransPolynomialIdentityLt dualCondition_5 pointsInProof_13 pointsInProof_16 coreCondition_54 s
  have hcard : (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) =
      Fintype.card ((σ₀ × Fin (r + 1)) × Fin N') := by
    simp only [Fintype.card_prod]
    push_cast
    ring
  rw [hcard]
  exact hc' Θ B x w sc h η n m r (σ₀ × Fin (r + 1)) N' eq eq₂ q₃ k₀ a b D R o ν e U δ δ₁ subringInProof_5 neZeroSubring em
    ⟨h01Impl, hAddSubgroupBound, hAddNeZero_2, hBijectiveKerEqBy, hLogEqBy_73, hHcases_3, sqrtInProof_31, hPowEqBy_34, hPowEqRpowNonneg_6, h10Impl, h11Impl, h12, h13, depCondition_6, depInProof_131, expInProof_148, depInProof_132, memComplSingletonIff_4, memComplSingletonIff_6, memComplSingletonIff, h21, memComplSingletonIff_2,
      ⟨(h23.some, 0)⟩, zModCastHom_3, memComplSingletonIff_5, memComplSingletonIff_7, memComplSingletonIff_3, pointsInProof_14, pointsInProof_17, hPowBound_74, h31, h32, famCondition_2, ltTransPolynomialIdentityLt, dualCondition_5, pointsInProof_13, pointsInProof_16, coreCondition_54⟩ s

end ArtinLSeries.RampProfiles.NEqSqrtTheory
