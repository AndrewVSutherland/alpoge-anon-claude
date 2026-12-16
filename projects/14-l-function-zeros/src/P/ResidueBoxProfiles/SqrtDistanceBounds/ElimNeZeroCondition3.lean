module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.BoxGtElim
public import P.ResidueBoxProfiles.SqrtDistanceBounds.LogBound2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def ElimNeZeroCondition_10 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US → zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
        ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
          IsUniformLocal (fun o => (B' o, Z o)) →
            radius ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z) ^ 2 ≤ radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y (fun o => zMod_2 (B' o) (Z o))) ^ 2 + C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)

theorem logBoundMax_2 : ElimNeZeroCondition_10 := by
  obtain ⟨prodMapInProof, hU⟩ := DivEqMulOneDivSetIntegralNonnegTheory.boxGtElim
  obtain ⟨c, IsDomainHenselianLocalRingCondition, hL⟩ := MulNegOfNegOfPosEnvTheory.logBound_356
  refine ⟨c, max prodMapInProof 0 + max IsDomainHenselianLocalRingCondition 0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl J ζ hζ
    v B' Z hBZ
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 3)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.subfieldIdentity_2.1)
  have hq : sc.T ^ IsDomainHenselianLocalRingCondition * elimInProof_9 ≤ Q := le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (le_trans (le_max_left _ _) (le_add_of_nonneg_left (le_max_right _ _))))
    (Nat.cast_nonneg _)) h3
  have hZImpl : IsUniformLocal Z := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap _ hBZ
  have hupImpl := hU hR.env.subfieldIdentity_2 hR.env.hCardLePow ζ hζ (some (onePointZMod_3 v)) Z hZImpl
  have hlowImpl := hL hN hR h1 h2 hq h4 h5 h6Impl h7 h8Impl h9Impl h10Impl J v B' Z hBZ
  have he : (0 : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by positivity
  have hCUImpl : prodMapInProof * (ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)) ≤
      max prodMapInProof 0 * (ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  have extInProof_5 : IsDomainHenselianLocalRingCondition * (ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)) ≤
      max IsDomainHenselianLocalRingCondition 0 * (ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) he
  nlinarith [hupImpl, hlowImpl, hCUImpl, extInProof_5]

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory
