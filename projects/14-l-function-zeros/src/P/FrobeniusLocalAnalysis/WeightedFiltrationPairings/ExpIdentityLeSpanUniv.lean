module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExistsLocalResolutionDataArtin
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExpIdentityLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityLeSpanUniv (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : MixedSampleSpace → expIdentity E.w.D F.q,
      IsUniformLocal (fun ω => (X₀ ω, fun k => F.elimInProof_4 k ω)) →
      E.S.b (spanUniv_25 F X₀) (E.mLeN_2 (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (spanUniv_25 F X₀) (E.mLeN_2 (residueFieldInProof F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := IsGaloisMeasureTheoryTheory.existsLocalResolutionDataArtin (L := L)
  obtain ⟨c₂, hc₂⟩ := IsGaloisMeasureTheoryTheory.expIdentityLePow_5 (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.matrixInProof_11 := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.hOneLeM
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have logInProof_151 : radius (spanUniv_25 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have hValuationIdentity_3 : IsUniformLocal X₀ := ExportDependsOnTheory.submoduleSubmoduleHA (E := X₀) (E' := fun ω k => F.elimInProof_4 k ω) hU
  have hXs : IsUniformLocal (fun ω k => F.elimInProof_4 k ω) := ExportDependsOnTheory.submoduleHASubmodule (E := X₀) (E' := fun ω k => F.elimInProof_4 k ω) hU
  have overIndep_2 := (indepIff (E := X₀) (E' := fun ω k => F.elimInProof_4 k ω)).mp hU |>.2.2
  have hBoundedDegreeIdentity : ∀ k', IsUniformLocal (F.elimInProof_4 k') := (iffCardSubmoduleIndep (E := F.elimInProof_4)).mp hXs |>.1
  have powDvdIdeal : ∀ a : MeasurableBddAboveCarrier L, MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a → ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, h⟩
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hA0Impl : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have hPowEqPolynomial_2 : F.residueIdentity = F.polynomialMvPolynomial + F.c := IsGaloisMeasureTheoryTheory.residueIdentityEqPow F
  have hSubringEqBy_9 : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m F.residueIdentity := by
    refine AntitoneCoeToNNRealTheory.ToNNRealOneIntegrableFinsetSumTheory.subringInProof_53 E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [LocalResolutionData.logToNNReal]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one hA0Impl).mpr (F.hMulBound k'))
      · exact zero_le
    · simp only [LocalResolutionData.logToNNReal]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.antitoneInProof (Nat.le_succ k')) hA0Impl.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [LocalResolutionData.logToNNReal]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have intermediateFieldInProof_131 := powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_147 F)
  have isPreconnectedInProof_12 := powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_91 F)
  have hTs := powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_113 F)
  have submoduleMatrix_216 : ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (F.polynomialMvPolynomial + F.c) := hPowEqPolynomial_2 ▸ powDvdIdeal _ hSubringEqBy_9
  have hd : dist (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀) (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q X₀ ⊞₂ E.ℛ.fractionRingAlgebraMap F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [hPowEqPolynomial_2]
    exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_4 E.ℛ (by omega) intermediateFieldInProof_131 isPreconnectedInProof_12 submoduleMatrix_216 F.adm hValuationIdentity_3
  have : E.w.W.IsDense := E.w.toExt.isDense
  have hsN : IsPolarToInvariants (spanUniv_13 F) :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixConditionSpan hXs _ (fun k' => E.ℛ.topInProof_2 _ hTs hq₁ (hBoundedDegreeIdentity k')) (fun k' => E.ℛ.fix _ hTs hq₁ (hBoundedDegreeIdentity k'))
  have hsF : IsFixedByStabilizer (fun ω k' => F.elimInProof_4 k' ω) (spanUniv_13 F) :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.submoduleMatrixGtSpan hXs _ (fun k' => E.ℛ.topInProof_2 _ hTs hq₁ (hBoundedDegreeIdentity k')) (fun k' => E.ℛ.fix _ hTs hq₁ (hBoundedDegreeIdentity k'))
  have haF : IsFixedByStabilizer X₀ (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q X₀) := E.ℛ.fix X₀ intermediateFieldInProof_131 F.adm hValuationIdentity_3
  have hcF : IsFixedByStabilizer X₀ (E.ℛ.fractionRingAlgebraMap F.c F.q X₀) := E.ℛ.fix X₀ isPreconnectedInProof_12 F.adm hValuationIdentity_3
  have hreImpl := (distIdentity_3 overIndep_2.symm hsN hsF haF hcF).2
  have hptImpl : residueFieldInProof F X₀ = spanUniv_13 F ⊞₂ (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q X₀ ⊞₂ E.ℛ.fractionRingAlgebraMap F.c F.q X₀) := by
    unfold residueFieldInProof
    rw [RadialMetricAction.boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q X₀) (spanUniv_13 F), hreImpl]
  have hP : dist (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F) (residueFieldInProof F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [hptImpl, RadialMetricAction.boxMidIdentityEq (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀) (spanUniv_13 F)]
    calc _ ≤ dist (spanUniv_13 F) (spanUniv_13 F) + dist (E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀) (E.ℛ.fractionRingAlgebraMap F.polynomialMvPolynomial F.q X₀ ⊞₂ E.ℛ.fractionRingAlgebraMap F.c F.q X₀) :=
          RadialMetricAction.distBound _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have hENNRealGt : ArithmeticProofFramework.totalRank (E.w.toSubmoduleMaskElimMaskData.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact E.w.toSubmoduleMaskElimMaskData.W.mass
  set u₁ := E.ℛ.fractionRingAlgebraMap F.residueIdentity F.q X₀ ⊞₂ spanUniv_13 F with hu₁
  set lamSubmodule := residueFieldInProof F X₀ with hu₂
  have hv₁ : E.S.surjectiveIffValuation.integralIdentity (E.S.surjectiveIffValuation.isUnitIffEval (E.A • u₁)) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity _ 0).2.1
  have hv₂ : E.S.surjectiveIffValuation.integralIdentity (E.S.surjectiveIffValuation.isUnitIffEval (E.A • lamSubmodule)) = 0 := (E.S.surjectiveIffValuation.integralIdentityIdentity _ 0).2.1
  have hn : dist (E.S.surjectiveIffValuation.isUnitIffEval (E.A • u₁)) (E.S.surjectiveIffValuation.isUnitIffEval (E.A • lamSubmodule)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.surjectiveIffValuation.isUnitIffEval (E.A • u₁)) (E.S.surjectiveIffValuation.isUnitIffEval (E.A • lamSubmodule)) ≤ dist (E.A • u₁).shiftByNegFirstMoment (E.A • lamSubmodule).shiftByNegFirstMoment :=
          (E.S.surjectiveIffValuation.integralIdentityIdentity _ _).1
      _ ≤ dist (E.A • u₁) (E.A • lamSubmodule) := ArithmeticProofFramework.L2Filtration.distBound_2 hENNRealGt _ _
      _ = (E.A : ℝ) * dist u₁ lamSubmodule := RadialMetricAction.distIdentity _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := ZeroFreeHalfPlane.PrimesSubmoduleZModTopData.subLeDist_16 E.S.surjectiveIffValuation (spanUniv_25 F X₀) hv₁ hv₂
  have hctr : radius (spanUniv_25 F X₀).shiftByNegFirstMoment ≤ radius (spanUniv_25 F X₀) := ArithmeticProofFramework.L2Filtration.rBound_2 hENNRealGt (spanUniv_25 F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.valuePos.le
  have hPowEqPowAdd : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.matrixInProof_11 := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.matrixInProof_11 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have hmainImpl : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hPowEqPowAdd]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.matrixInProof_11 * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : radius (spanUniv_25 F X₀).shiftByNegFirstMoment * dist (E.S.surjectiveIffValuation.isUnitIffEval (E.A • u₁)) (E.S.surjectiveIffValuation.isUnitIffEval (E.A • lamSubmodule)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc radius (spanUniv_25 F X₀).shiftByNegFirstMoment * dist (E.S.surjectiveIffValuation.isUnitIffEval (E.A • u₁)) (E.S.surjectiveIffValuation.isUnitIffEval (E.A • lamSubmodule))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (hctr.trans logInProof_151) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hmainImpl filterInProof_54.le
  have hb' := (abs_le.mp hb).2
  show E.S.surjectiveIffValuation.b (spanUniv_25 F X₀) (E.S.surjectiveIffValuation.isUnitIffEval (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.surjectiveIffValuation.b (spanUniv_25 F X₀) (E.S.surjectiveIffValuation.isUnitIffEval (E.A • lamSubmodule))
  linarith

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory

end
