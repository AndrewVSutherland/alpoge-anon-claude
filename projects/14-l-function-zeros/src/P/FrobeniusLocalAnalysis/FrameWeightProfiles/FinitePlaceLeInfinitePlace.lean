module
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.CardInfinitePlaceCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.PiSplitAtProdProdProdComm
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.MatrixIdentity

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.HUTCardFunTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixEqMul_99 (E : LocalResolutionData L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (detEqFromCols : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q)
    (Xb : ι → MixedSampleSpace → expIdentity E.w.D q') (infinitePlaceInProof : ℕ) (hF : E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ)
    (hdiscInProof_2 : ∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) (hs : 0 ≤ s) :
    conePairing (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.spanUniv_23 detEqFromCols Θ s X Xb) = s * E.cardLog κ q := by
  have hU := (ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF).1
  obtain ⟨hm1, realInProof_34, -, -, -, -, -, -, hHnormal, -, -, -⟩ := hF
  set T : MixedSampleSpace → ι → expIdentity E.w.D q' := fun o b => Xb b o with hTdef
  set T' : MixedSampleSpace → κ → expIdentity E.w.D q := fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o with updateInProof_23
  have hUp : IsUniformLocal (pairVariables T T') := hU
  have hUT : IsUniformLocal T := IsUniformLocal.computableGt hUp
  have hUT' : IsUniformLocal T' := IsUniformLocal.snd hUp
  have hUbImpl : ∀ b, IsUniformLocal (Xb b) := fun b => IsUniformLocal.ackMembership hUT b
  have hmn : m ≤ E.sc.n := by exact_mod_cast realInProof_34.trans E.hZLeSc
  have initInProof_2 : ∀ b, lamInProof E.w E.sc E.matrixInProof_11 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hdiscInProof_2 b⟩
  have hPairIdentityIdentity_6 : ∀ b, IsFixedByStabilizer T (E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) := by
    intro b g hg
    refine E.ℛ.fix (Xb b) (initInProof_2 b) hHnormal (hUbImpl b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have hComplexEmbeddingEqBy : IsFixedByStabilizer T (boxSum Finset.univ fun b => E.A • E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) :=
    (submoduleMatrixIsClosed T).1.spanInProof fun b _ => (submoduleMatrixIsClosed T).1.smul _ _ (hPairIdentityIdentity_6 b)
  have hloc : Loc T' := hUT'.1
  have analyticAtInProof_74 : IsFixedByStabilizer T' (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := submoduleMatrix_3 hloc
  have hN : IsPolarToInvariants (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := matrixCondition hloc
  haveI := E.w.toExt.isDense
  have h0 : conePairing (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (boxSum Finset.univ fun b => E.A • E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) = 0 :=
    matrixEqZero_3 (IsUniformLocal.pEqZero hUp).symm hN analyticAtInProof_74 hComplexEmbeddingEqBy
  have hn : radius (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) ^ 2 = E.cardLog κ q := by
    rw [show E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb = entropyFiltration E.w.W T' from rfl, powEqLog E T' hUT', cardLog, Fintype.card_fun,
      Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have hu : E.spanUniv_23 detEqFromCols Θ s X Xb =
      s.toNNReal • E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb ⊞₂ boxSum Finset.univ (fun b => E.A • E.ℛ.fractionRingAlgebraMap (Θ b) q' (Xb b)) := by
    rw [spanUniv_23, boxMidIdentityEq]
  rw [hu, ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2.matrixIdentity_121, h0, hn, Real.coe_toNNReal _ hs, add_zero]

theorem finitePlaceLeInfinitePlace (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ infinitePlaceInProof k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (detEqFromCols : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → MixedSampleSpace → expIdentity E.w.D q) (Xb : ι → MixedSampleSpace → expIdentity E.w.D q'),
      E.CardInfinitePlaceCondition infinitePlaceInProof detEqFromCols m q q' X Xb →
    ∀ (r : ℕ) (Θ : ι → MeasurableBddAboveCarrier L) (s : ℝ), (∀ b, MeasurableBddAboveCarrier.subringInProof_3 E.g m (Θ b)) → (∀ b, E.NeZeroSubmoduleCondition m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' → (r : ℝ) ≤ E.Z ^ 3 → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s →
    ∀ f : κ → MvPolynomialSubringCondition L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → detEqFromCols k = detEqFromCols k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      s * E.cardLog κ q - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.S.isUnitIffEval (E.spanUniv_23 detEqFromCols Θ s X Xb)) := by

  intro infinitePlaceInProof k
  refine ⟨0, 0, ?_⟩
  intro E hE ι κ _ _ _ _ detEqFromCols m q q' _ _ X Xb hF r Θ s hdiscInProof_2 hInsertNotMem hS hS' hr hΘ hsA hβ f hf hd
  have hb := (E.S.surjectiveIffValuation.matrixEqDist (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) (E.spanUniv_23 detEqFromCols Θ s X Xb)).1
  have hloc : Loc (fun o k => E.submoduleExpIdentity_10 detEqFromCols X Xb k o) :=
    (ArtinLSeries.IsGaloisProdCongrTheory.liftInProof_4 E detEqFromCols m q q' X Xb infinitePlaceInProof hF).1.1.comp Prod.snd
  have hN : IsPolarToInvariants (E.artinLSeriesLocalResolutionData_2 detEqFromCols X Xb) := matrixCondition hloc
  have hm := ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.valueEqZero_194 E.w.toExt hN
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  rw [ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory.ExtIsGaloisTheory.matrixIdentity_278 E.w.toExt hm,
    matrixEqMul_99 E detEqFromCols m q q' X Xb infinitePlaceInProof hF Θ s hdiscInProof_2 (by linarith)] at hb
  have hz : (0 : ℝ) < E.Z := by linarith [E.hZBound]
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  linarith

end ArtinLSeries.HUTCardFunTheory

end
