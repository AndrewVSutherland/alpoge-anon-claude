module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.SqrtDistanceBounds.LogBound
public import P.ResidueBoxProfiles.SqrtDistanceBounds.OfApplyFam
public import P.ResidueBoxProfiles.SqrtDistanceBounds.ElimNeZeroCondition5
public import P.BoxTileEstimates.TiledBoxFamilies.SubmoduleZMod2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.MulNegOfNegOfPosEnvTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

theorem logBoundMax_3 : SqrtBoxTheory.ElimNeZeroCondition := by
  obtain ⟨toXInProof, hK⟩ := HcLeDsimpTheory.logBound_143
  refine ⟨max toXInProof 4000, 2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR hOneLeMul_3 subschemeInProof_2 elimInProof_185 hY hLogIdentity_145 elimInProof_181 _h₁ _h₂
    _h₃ envInProof_5 J v B' Z hBZ
  have hscImpl : ResidueFamilyEstimates.TendstoNhdsCondition sc := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hT0Impl.le _
  have hn : 0 ≤ radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
      (fun o => zMod_2 (B' o) (Z o))) := dist_nonneg
  rcases isEmpty_or_nonempty Φ with hΦ | hΦ
  ·
    have hW : IsEmpty (SubringOrderExponentTestData Φ β r) := by unfold SubringOrderExponentTestData; infer_instance
    have hsum : (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
        ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) = 0 := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hsum, Real.sqrt_zero]
    linarith
  have hLogLePow_14 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hCardLePow
  have hLogEqLogLeLog_4 : Real.log FixMemMvPolynomialSymplecticGroup ≤ sc.T ^ (1 / 1000 : ℝ) := elimInProof_181.trans hR.hUSLePow
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hy | hy
    · have hTT : sc.T ≤ sc.T ^ 2 := by nlinarith
      have h2 : 10 * sc.Y ^ sc.n * sc.T     ≤ 10 * sc.Y ^ sc.n * sc.T ^ 2 :=
        mul_le_mul_of_nonneg_left hTT (by linarith)
      linarith
    · have h2 : sc.Y ^ sc.n * sc.T < 0 := mul_neg_of_neg_of_pos hy hT0Impl
      have h3 : 0 < sc.τ * Q := mul_pos sc.valuePos_2 hAevalGtElim
      linarith
  obtain ⟨labOfApply, hMatrixConditionGt⟩ := hK hN (hR.mono (le_max_left toXInProof 4000)) hLogIdentity_145 elimInProof_181 J
  have hX : IsUniformLocal (fun o => zMod_2 (B' o) (Z o)) := FamilyOperations.comapGt BoxTileEstimates.boxGtZMod _ hBZ
  have hl := SqrtBoxTheory.ofApplyFam hN hscImpl hLogLePow_14 J labOfApply hMatrixConditionGt hOneLeMul_3 hQ' hLogEqLogLeLog_4 v _ hX
  have algebraMapInProof_148 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) := by
    have := SqrtBoxTheory.oneBound_111 hN
    unfold artinLSeriesCutOutInWeight_2
    exact_mod_cast (by omega : 1 ≤ artinLSeriesCutOutInWeight β r + 2 * r)
  have kInProof : (0 : ℝ) < (artinLSeriesCutOutInWeight_2 β r : ℝ) := by linarith
  have hδ : (artinLSeriesCutOutInWeight_2 β r : ℝ) * ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) / (artinLSeriesCutOutInWeight_2 β r : ℝ) =
      ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
    rw [mul_assoc]
    exact mul_div_cancel_left₀ _ kInProof.ne'
  rw [hδ] at hl
  have hsq : Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    calc Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ Real.sqrt (sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hLogLePow_14
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0Impl.le]
        norm_num
  have he1 : ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    have hpos : 0 ≤ ResidueFamilyEstimates.oneInProof sc 1 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hT0Impl.le _
    calc ResidueFamilyEstimates.oneInProof sc 1 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hpos
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by
          unfold ResidueFamilyEstimates.oneInProof
          rw [Real.rpow_add hT0Impl]
      _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; rfl
  have hDivLeSelfIdentity_4 : ResidueFamilyEstimates.oneInProof sc 5 / (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := div_le_self hExpIdentity_6 algebraMapInProof_148
  linarith

theorem logBound_356 : ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q ≤ FixMemMvPolynomialSymplecticGroup → 4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * elimInProof_9 ≤ q₁ →
    sc.T ^ C * elimInProof_9 ≤ Q → 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q → envInProof ≤ Real.log FixMemMvPolynomialSymplecticGroup → Real.log FixMemMvPolynomialSymplecticGroup ≤ US →
    zc ≤ Real.log q₁ → zc ≤ Real.log elimInProof_9 → envInProof ≤ Real.log Q → Real.log q₁ ≤ z →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ (v : Fin 3) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q) (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9),
        IsUniformLocal (fun o => (B' o, Z o)) →
          ∑ x : SubringOrderExponentTestData Φ β r, ZeroFreeHalfPlane.rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ≤
            radius ((setoidInProof (some (onePointZMod_3 v)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y
                    (fun o => zMod_2 (B' o) (Z o))) ^ 2 + C * ResidueFamilyEstimates.oneInProof sc 6 ^ 2 * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
  obtain ⟨c, C, hC⟩ := SqrtBoxTheory.maxElim logBoundMax_3
  refine ⟨c, C, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ hN hR hOneLeMul_3 hq₁ placeInProof_29 hY h₁ h₂ h₃ h₄ h₅ h₆
    J v B' Z hU
  have h := hC hN hR hOneLeMul_3 hq₁ placeInProof_29 hY h₁ h₂ h₃ h₄ h₅ h₆ J v B' Z hU
  linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.MulNegOfNegOfPosEnvTheory
