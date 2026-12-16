module
public import P.ResidueBoxProfiles.RationalPointProperty.NeZeroMatrixCondition
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroMatrixCondition4
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroMatrixCondition3
public import P.ResidueBoxProfiles.RampProfileBounds.NeZeroMatrixCondition5
public import P.ResidueBoxProfiles.RampProfileBounds.HrUnfold

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones

def NeZeroMatrixCondition_8 : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ} {R₀ : ℕ} {Θ envInProof US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → Real.log q ≤ z → 1 ≤ z →
    artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) + C * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ → artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ artinLSeriesCutOutInWeight β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (RationalPointInProof (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (R₀ / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + C₁ * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39 + 1))
      ((∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) * D + C₁ * artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + C₁ * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * S₁ ^ 6 * Real.log mvPolynomialIdeal_2)
      (C₁ * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39 + 1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)))) ∧
    distLeAdd (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) S 2 (2 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r)) ∧
    (ResidueFamilyEstimates.AlgebraMapCondition_2 sc (fun x : SubringOrderExponentTestData Φ β r => (matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η)
      (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * artinLSeriesCutOutInWeight β r)
      (δ + C₂ * ResidueFamilyEstimates.oneInProof sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C₂ * realInProof_39)) ∧
    (envInProof ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.AtTopMeasureCondition sc q ((finiteIndexInProof_18 α).of_applyInProof h η),
      CondSuccCondition s.y (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc q' ((matrixInProof_144 (β := β) h η finiteIndexInProof_18 x).of_applyInProof h η),
        CondSuccCondition (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (FamImpl.productSubmodules fun x => (J' x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
          ((C₃ * ε + C₃ * ResidueFamilyEstimates.oneInProof sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C₃ * realInProof_39) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) + C₃ * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + realInProof_39) + 1 / (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) + ResidueFamilyEstimates.oneInProof sc 7))) ∧
    (∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₂ ((matrixInProof_145 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
      Le zMod_2 (famBox_3 h q' R₀ (valuationSubringInProof_9 (β := β) s.y)) (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)
        ((8 * δ₁ + C₄ * ResidueFamilyEstimates.oneInProof sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + C₄ * realInProof_39 +
          C₄ * (artinLSeriesCutOutInWeight β r + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))))

theorem maxInProof_70 : NeZeroMatrixCondition_8 := by
  obtain ⟨C₁, h₁⟩ := artinLSeriesCutOutInWeight_8
  obtain ⟨c₂, C₂, h₂⟩ := matrixInProof_646
  obtain ⟨c₃, C₃, h₃⟩ := maxInProof_65
  obtain ⟨c₄, C₄, h₄⟩ := maxAlgebraMap
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e mvPolynomialIdeal_2 S₁ realInProof_39 z R₀ Θ envInProof US zc q₂ _ ε
    hN hT s hq hPowEqLeTrans_14 invLeInv hz hz1Impl hR₀ hMulBound_38 hS₁ hD hR0Impl hS1 isLtInProof_6 hU2Impl hzcImpl hq₂ hGrpOverIdentity_8 hSqImpl hLogEqBy_53
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r + 1 := by positivity
  have ha : 0 ≤ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    have := hN.h_pos
    unfold artinLSeriesCutOutInWeight_3
    positivity
  have key : ∀ Ci : ℝ, Ci ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ Ci ≤ (q' : ℝ) ∧ artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * (Ci * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) +
          Ci * Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        Ci * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ := by
    intro Ci indepInProof_40
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right indepInProof_40 hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right indepInProof_40 (Nat.cast_nonneg (artinLSeriesCutOutInWeight_2 β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof indepInProof_40) hPowEqLeTrans_14, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right indepInProof_40 (Real.sqrt_nonneg (artinLSeriesCutOutInWeight β r + 1)))
      (by linarith [isLtInProof_6.hONonneg] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have dirInProof_14 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ coefficientNormInProof) isLtInProof_6.env.maxBound
  have hc4Impl : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ coefficientNormInProof (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have hPowEqLeTrans_64 : 4 ^ artinLSeriesCutOutInWeight β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT dirInProof_14 s hq k₁.1 invLeInv hz hz1Impl k₁.2.1 hMulBound_38 k₁.2.2 hD hR0Impl isLtInProof_6.hONonneg,
    hrUnfold hN.h_pos hN.hOneLeR R₀ _ hSqImpl,
    h₂ hN hT s hq k₂.1 invLeInv hz hz1Impl k₂.2.1 hMulBound_38 k₂.2.2 hD (isLtInProof_6.mono (le_max_left _ _)) hU2Impl,
    fun hLogIdentity_92 hYDvdQ => h₃ (ε := ε) hN hT s hq k₃.1 invLeInv hz hLogIdentity_92 hz1Impl k₃.2.1 hMulBound_38 k₃.2.2 hD
      (isLtInProof_6.mono (le_trans (le_max_left _ _) (le_max_right _ _))) hYDvdQ,
    h₄ hN hT s hq k₄.1 invLeInv hz hz1Impl k₄.2.1 hMulBound_38 k₄.2.2 hD
      (isLtInProof_6.mono (le_trans (le_max_right _ _) (le_max_right _ _))) hzcImpl hPowEqLeTrans_64 hGrpOverIdentity_8 hSqImpl hLogEqBy_53⟩

end ArtinLSeries.CutOutInWeightImpl
