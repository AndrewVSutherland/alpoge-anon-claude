module
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.SpanUniv
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardBound
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixIdentity
public import P.GaloisPrimeEstimates.TelescopingSums.DistLeAdd
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.HUTCardFunTheory.HUTToExtTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cNePolynomial : ∀ infinitePlaceInProof : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ≥0), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → s ≤ 1 →
    ∀ f : κ → MvPolynomialSubringCondition L, (∀ b τ j, LocalResolutionData.univFilter_19 detEqFromCols f b τ j ≤ m) →
      (E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb).firstMoment = 0 ∧
      radius (E.spanUniv_21 detEqFromCols f q' Xb ⊞₂ E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ (infinitePlaceInProof + 2) ∧
      (E.spanUniv Θ (fun _ => q') Xb ⊞₂ s • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb).firstMoment = 0 ∧
      radius (E.spanUniv Θ (fun _ => q') Xb ⊞₂ s • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ (infinitePlaceInProof + 2) := by
  intro infinitePlaceInProof
  obtain ⟨cn, hn⟩ := powBoundInProof_42 (L := L) infinitePlaceInProof
  refine ⟨cn, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF Θ s hdiscInProof_2 hs1 f hAddBound_18
  have hU := (ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF).1
  obtain ⟨hm1, realInProof_34, -, hAddBound_27, -, hPowerSeries_11, -, -, hHnormal, -, -, -⟩ := id hF
  have hUp : IsUniformLocal (pairVariables (fun o b => Xb b o) (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o)) := hU
  have hUT := IsUniformLocal.computableGt hUp
  have hUT' := IsUniformLocal.snd hUp
  have hUbImpl : ∀ b, IsUniformLocal (Xb b) := fun b => IsUniformLocal.ackMembership hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have hIdealInclusionIdentity_5 : ∀ b, E.MatrixPosCardBitsData m (E.idealInclusion (LocalResolutionData.univFilter_19 detEqFromCols f b)) q' := fun b =>
    idealInclusion_3 (E := E) (LocalResolutionData.univFilter_19 detEqFromCols f b) (hAddBound_18 b) hm1 hmn realInProof_34 hHnormal
  have hTB : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (E.idealInclusion (LocalResolutionData.univFilter_19 detEqFromCols f b)) := fun b =>
    ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, (hIdealInclusionIdentity_5 b).2.2.2.1⟩
  have hExpBound_12 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hdiscInProof_2 b⟩
  have hloc : Loc (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) := hUT'.1
  have hNoetherian : IsPolarToInvariants (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := matrixCondition hloc
  have hNB : IsPolarToInvariants (E.spanUniv_21 detEqFromCols f q' Xb) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.ModModOfDvdNatCastModTheory.matrixConditionSpan E.w Finset.univ _ fun b => E.ℛ.topInProof_2 (Xb b) (hTB b) hHnormal (hUbImpl b)
  have hLogBound_64 : IsPolarToInvariants (E.spanUniv Θ (fun _ => q') Xb) :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.ModModOfDvdNatCastModTheory.matrixConditionSpan E.w Finset.univ _ fun b => E.ℛ.topInProof_2 (Xb b) (hExpBound_12 b) hHnormal (hUbImpl b)
  have hmAImpl := ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.valueEqZero_194 E.w.toExt hNoetherian
  have hmBImpl := ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.valueEqZero_194 E.w.toExt hNB
  have hMBound_6 := ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.valueEqZero_194 E.w.toExt hLogBound_64
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hPowEqPowAdd : (1 : ℝ) ≤ E.Z ^ infinitePlaceInProof := one_le_pow₀ hZ1
  have hSubalgebraEqCardSubalgebra : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ^ 2 = E.cardLog κ q := by
    rw [show E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = entropyFiltration E.w.W (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) from rfl,
      powEqLog E _ hUT', LocalResolutionData.cardLog, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have analyticAtInProof_74 : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ infinitePlaceInProof := by
    have h2 : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ^ 2 ≤ (E.Z ^ infinitePlaceInProof) ^ 2 := by
      rw [hSubalgebraEqCardSubalgebra]; nlinarith
    nlinarith
  have hInfinitePlaceEqBy_3 : radius (s • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ E.Z ^ infinitePlaceInProof := by
    rw [RadialMetricAction.valuationIdentity_3]
    have h0 : 0 ≤ radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := valueNonneg _
    calc (s : ℝ) * radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ≤ 1 * radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hs1) h0
      _ ≤ E.Z ^ infinitePlaceInProof := by rw [one_mul]; exact analyticAtInProof_74
  have hnB : radius (E.spanUniv_21 detEqFromCols f q' Xb) ≤ E.Z ^ (infinitePlaceInProof + 1) :=
    hn E hE m (fun b => E.idealInclusion (LocalResolutionData.univFilter_19 detEqFromCols f b)) (fun _ => q') Xb hAddBound_27 hIdealInclusionIdentity_5 hUbImpl
  have hNBound_8 : radius (E.spanUniv Θ (fun _ => q') Xb) ≤ E.Z ^ (infinitePlaceInProof + 1) :=
    hn E hE m Θ (fun _ => q') Xb hAddBound_27 (fun b => ⟨hm1, hmn, realInProof_34, hdiscInProof_2 b, hHnormal⟩) hUbImpl
  have hsum : E.Z ^ (infinitePlaceInProof + 1) + E.Z ^ infinitePlaceInProof ≤ E.Z ^ (infinitePlaceInProof + 2) := by
    have e : E.Z ^ (infinitePlaceInProof + 2) - (E.Z ^ (infinitePlaceInProof + 1) + E.Z ^ infinitePlaceInProof) = E.Z ^ infinitePlaceInProof * (E.Z * (E.Z - 1) - 1) := by ring
    have hmarkedImpl : (100 : ℝ) ≤ E.Z := E.hZBound
    have : 0 ≤ E.Z ^ infinitePlaceInProof * (E.Z * (E.Z - 1) - 1) := mul_nonneg (by positivity) (by nlinarith)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [L2Filtration.addIdentity, hmBImpl, hmAImpl, add_zero]
  · exact (ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 _ _).trans ((add_le_add hnB analyticAtInProof_74).trans hsum)
  · rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hMBound_6, hmAImpl, mul_zero, add_zero]
  · exact (ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 _ _).trans ((add_le_add hNBound_8 hInfinitePlaceEqBy_3).trans hsum)

end ArtinLSeries.HUTCardFunTheory.HUTToExtTheory

end
