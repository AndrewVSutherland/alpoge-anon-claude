module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ArtinLSeriesLocalResolutionData
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubring
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataIdealInclusion2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataSubring2
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LogPowPowPos
public import P.BoxTileEstimates.RationalApproximation.DistLeMul
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.FinrankBoundEqElim
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.IntegralIdentityEqDist
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ValueEqZero
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.LocalResolutionDataMatrix3
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ElimLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field DivMulCancelRightSumProductTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataSubring (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r₀ : ℕ) (v : PrimesResLargeErrData L) (f : MvPolynomialSubringCondition L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 →
      (∀ τ j, f τ j ≤ m) → MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v) → (∀ τ j μ, E.coneAckMembershipNe v τ j μ ≤ E.idealInclusion f τ j μ) →
      (∀ V, E.univRange f V ≤ r₀) → E.NeZeroSubmoduleCondition m r₀ (E.Z ^ k)⁻¹ (E.coneAckMembershipNe v) := by
  intro k
  obtain ⟨k₁, c₁, hA⟩ := localResolutionDataSubring_2 (L := L) k
  obtain ⟨c₂, hS⟩ := IsGaloisNeZeroTheory_2.distLePow_46 hH (k₁ + 3)
  obtain ⟨k₄, c₄, hL⟩ := localResolutionDataSubring_3 (L := L) (k₁ + 3)
  obtain ⟨diagonalInProof_6, hC⟩ := localResolutionDataIdealInclusion hH k₄
  obtain ⟨c₆, gam_3⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  refine ⟨c₁ + c₂ + c₄ + diagonalInProof_6 + c₆, fun E hE m r₀ v f hm1 realInProof_34 hmn hr hf hvImpl hvf htsImpl => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hPowEqLeTrans_7 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 := by have := pow_pos hZ0 3; linarith
  have nonnegativeLeMax : ∀ V, E.NeZeroSubmoduleCondition m r₀ (E.Z ^ (k₁ + 3))⁻¹ (E.coneAckMembershipNe (E.logInProof_41 v V)) := by
    intro V
    have hcmImpl : ∀ τ j, IsGaloisNeZeroTheory_2.logInProof_81 E f V τ j ≤ m := fun τ j => (unfoldLe_4 E f {V} τ j).trans (hf τ j)
    have hc0 : ∀ τ j, E.intermediateFieldAlgebraicClosure ≤ j → IsGaloisNeZeroTheory_2.logInProof_81 E f V τ j = 0 := fun τ j hj => valueEqZero_699 E f {V} τ hj
    have coeffInProof_52 : (E.disjointUnionImpl (IsGaloisNeZeroTheory_2.logInProof_81 E f V) : ℝ) ≤ E.Z ^ 3 :=
      (IsGaloisNeZeroTheory_2.disjointUnionBound E realInProof_34 hcmImpl).trans hPowEqLeTrans_7
    have hch := hC E (hE.mono (by omega)) m _ _ hm1 realInProof_34 hmn coeffInProof_52 (IsGaloisNeZeroTheory_2.disjointUnionInProof E hcmImpl hc0)
    have hr' : E.NeZeroSubmoduleCondition m r₀ (E.Z ^ k₄)⁻¹ (E.idealInclusion (IsGaloisNeZeroTheory_2.logInProof_81 E f V)) :=
      hch.mono le_rfl (by rw [IsGaloisNeZeroTheory_2.disjointUnionIdentity_4]; exact htsImpl V) le_rfl
    have hon : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logInProof_41 v V)) := by
      rw [← IsGaloisNeZeroTheory_2.localResolutionDataIfPosEq]
      exact IsGaloisNeZeroTheory_2.subringInProof_184 E hvImpl _
    have hle : ∀ τ j μ, E.coneAckMembershipNe (E.logInProof_41 v V) τ j μ ≤ E.idealInclusion (IsGaloisNeZeroTheory_2.logInProof_81 E f V) τ j μ := by
      intro τ j μ
      rw [← IsGaloisNeZeroTheory_2.localResolutionDataIfPosEq]
      exact IsGaloisNeZeroTheory_2.idealInclusionBound_2 E hvf _ τ j μ
    exact hL E (hE.mono (by omega)) m r₀ _ _ hm1 realInProof_34 hmn hon (IsGaloisNeZeroTheory_2.subringIdealInclusion E hcmImpl) hr hle hr'
  refine hA E (hE.mono (by omega)) m r₀ (E.coneAckMembershipNe v) hm1 realInProof_34 hmn hvImpl hr ?_
  intro hPosIdentity X H hMvPolynomialNeMulNeZero_2
  obtain ⟨hX, -, -⟩ := indepIff.1 (show IsUniformLocal (pairVariables X H) from hMvPolynomialNeMulNeZero_2)
  have hX' := IsGaloisNeZeroTheory_2.finrankBoundKey E hr X H hMvPolynomialNeMulNeZero_2
  have htf : (E.disjointUnionImpl f : ℝ) ≤ E.Z ^ 3 := (IsGaloisNeZeroTheory_2.disjointUnionBound E realInProof_34 hf).trans hPowEqLeTrans_7
  have hSt := IsGaloisNeZeroTheory_2.topInProof_18 E htf hPosIdentity.1
  have hAdm := gam_3 E (hE.mono (by omega)) m (E.disjointUnionImpl f) E.top hm1 realInProof_34 hmn htf hSt
  have h1 := hS E (hE.mono (by omega)) m E.top v f X hm1 realInProof_34 hmn hf hvImpl hvf hAdm hSt hX
  have h2 := hS E (hE.mono (by omega)) m E.top v f (E.zModIdentity_15 r₀ X H) hm1 realInProof_34 hmn hf hvImpl hvf hAdm hSt hX'
  have hres := IsGaloisNeZeroTheory_2.finrankBoundIdentity_45 E hr X H
  have h3 : dist (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top X)
      (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top (E.zModIdentity_15 r₀ X H)) ≤
        E.kernelInProof.card * (E.Z ^ (k₁ + 3))⁻¹ := by
    refine (ArtinLSeries.LeDivSelfDistTriangleRightTheory.distBound_60 _ _ _).trans ?_
    calc ∑ V ∈ E.kernelInProof, dist (E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top X)
          (E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top (E.zModIdentity_15 r₀ X H))
        ≤ ∑ _V ∈ E.kernelInProof, (E.Z ^ (k₁ + 3))⁻¹ := by
          refine Finset.sum_le_sum fun V _ => nonnegativeLeMax V E.top E.top X (E.zModIdentity_15 r₀ X H) hPosIdentity hPosIdentity hX hX' ?_
          rw [ExportDependsOnTheory.valueEqZero_26 (fun o ho => ho (by rw [hres]))]
          have := E.sc.valuePos_2
          positivity
      _ = E.kernelInProof.card * (E.Z ^ (k₁ + 3))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := IsGaloisNeZeroTheory_2.cardLePow_18 E
  have he : (E.Z ^ (k₁ + 3))⁻¹ = (E.Z ^ k₁)⁻¹ / E.Z ^ 3 := by
    rw [pow_add, mul_inv, div_eq_mul_inv]
  have hk : 0 < (E.Z ^ k₁)⁻¹ := by positivity
  have hPowIdentity_977 : 0 < E.Z ^ 3 := by positivity
  have hsum : (2 + (E.kernelInProof.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ ≤ (E.Z ^ k₁)⁻¹ := by
    rw [he, ← mul_div_assoc, div_le_iff₀ hPowIdentity_977]
    have hZ2 : 2 + (E.kernelInProof.card : ℝ) ≤ E.Z ^ 3 := by nlinarith
    nlinarith
  calc dist (E.rangeInclusion (E.coneAckMembershipNe v) E.top X) (E.rangeInclusion (E.coneAckMembershipNe v) E.top (E.zModIdentity_15 r₀ X H))
      ≤ dist (E.rangeInclusion (E.coneAckMembershipNe v) E.top X) (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top X) +
          dist (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top X)
            (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top (E.zModIdentity_15 r₀ X H)) +
          dist (boxSum E.kernelInProof fun V => E.rangeInclusion (E.coneAckMembershipNe (E.logInProof_41 v V)) E.top (E.zModIdentity_15 r₀ X H))
            (E.rangeInclusion (E.coneAckMembershipNe v) E.top (E.zModIdentity_15 r₀ X H)) := dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k₁ + 3))⁻¹ + E.kernelInProof.card * (E.Z ^ (k₁ + 3))⁻¹ + (E.Z ^ (k₁ + 3))⁻¹ := by
        rw [dist_comm _ (E.rangeInclusion (E.coneAckMembershipNe v) E.top (E.zModIdentity_15 r₀ X H))]
        gcongr
    _ = (2 + (E.kernelInProof.card : ℝ)) * (E.Z ^ (k₁ + 3))⁻¹ := by ring
    _ ≤ (E.Z ^ k₁)⁻¹ := hsum

theorem matrixGtIdealInclusion (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₀ : ℕ) (f f' : MvPolynomialSubringCondition L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z →
      m ≤ E.sc.n → (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.LogCondition_4 f f' →
      ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.univRange f V ≤ r₀) → (∀ V, E.univRange f' V ≤ r₀) →
      (∀ i, IntegralIdentityLogCondition E.w E.sc m (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r₀ (q i)) → E.LocalResolutionDataCondition X →
      conePairing (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := finrankBoundBound (L := L) κ (k + κ + 4)
  obtain ⟨c₂, hR⟩ := localResolutionDataSubring hH k₂
  obtain ⟨c₃, hO⟩ := supportIdentity hH κ (k + κ + 4)
  obtain ⟨c₄, liftInProof_39⟩ := IsGaloisNeZeroTheory_2.liftEqCastSucc (L := L)
  obtain ⟨diagonalInProof_6, gam_3⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  obtain ⟨c₆, hN⟩ := polynomialIdentityLeCard_3 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆, fun E hE ι _ _ m r₀ f f' q _ X hι hm1 realInProof_34 hmn hf hf' hap coeffInProof_52 htsImpl hts'
    hadm hCardBound_12 hX => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hCardIdentity_17 : ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 := coeffInProof_52
  set r₁ := min r₀ (E.disjointUnionImpl f + E.disjointUnionImpl f') with minDisjointUnion
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) hCardIdentity_17
  have hMinLeLeftIdentity_16 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r₁ (q i) := fun i => leTransMulLeMulRight E (hCardBound_12 i) (min_le_left _ _)
  have hUnivRangeIdentity_4 : ∀ V, E.univRange f V ≤ r₁ := fun V =>
    le_min (htsImpl V) ((disjointUnionBound_2 E f V).trans (Nat.le_add_right _ _))
  have hUnivRangeIdentity_3 : ∀ V, E.univRange f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((disjointUnionBound_2 E f' V).trans (Nat.le_add_left _ _))
  have flagInProof : ∀ g : MvPolynomialSubringCondition L, (∀ τ j, g τ j ≤ m) → (∀ V, E.univRange g V ≤ r₁) →
      E.NeZeroSubmoduleCondition m r₁ (E.Z ^ k₂)⁻¹ (E.idealInclusion g) := by
    intro g hg hgs
    have h := hR E (hE.mono (by omega)) m r₁ (artinLSeriesLocalResolutionData_8 g) g hm1 realInProof_34 hmn hr₁ hg
      (by rw [idealInclusionIdentity_21]; exact IsGaloisNeZeroTheory_2.subringIdealInclusion E hg) (by rw [idealInclusionIdentity_21]; exact fun _ _ _ => le_rfl) hgs
    rwa [idealInclusionIdentity_21] at h
  obtain ⟨elimInProof_4, hXs, hagImpl⟩ := liftInProof_39 E (hE.mono (by omega)) m r₁ q X hr₁ hMinLeLeftIdentity_16 hX
  have singleInProof_50 : ∀ i, IsUniformLocal (X i) := (iffCardSubmoduleIndep.1 hX).1
  have hElimIdentity_24 : ∀ i, IsUniformLocal (elimInProof_4 i) := (iffCardSubmoduleIndep.1 hXs).1
  have hY : ∀ i, E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := fun i => (hCardBound_12 i).1.trans (topBound_8 E (hCardBound_12 i))
  have hNeTopOfLeNeTopDistinct : ∀ i : ι, E.NumberFieldCloseLogHeightSetupData m r₁ E.top := fun i => IsGaloisNeZeroTheory_2.topInProof_18 E hr₁ (hY i)
  have hDisjointUnionEqTop : ∀ i : ι, E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') E.top := fun i => IsGaloisNeZeroTheory_2.topInProof_18 E hCardIdentity_17 (hY i)
  have hAtop : ∀ i : ι, IntegralIdentityLogCondition E.w E.sc m E.top := fun i =>
    gam_3 E (hE.mono (by omega)) m r₁ E.top hm1 realInProof_34 hmn hr₁ (hNeTopOfLeNeTopDistinct i)
  have hpr : ∀ i, eventProbability (fun o => E.finrankBound r₁ (X i) o ≠ E.finrankBound r₁ (elimInProof_4 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have := E.sc.valuePos_2
    refine le_trans (le_of_eq ?_) ((hagImpl i).trans (by linarith))
    exact ExportDependsOnTheory.propextSubmoduleEq fun o => ne_comm
  have homogeneousComponentMemMove : ∀ g : MvPolynomialSubringCondition L, (∀ τ j, g τ j ≤ m) → (∀ V, E.univRange g V ≤ r₁) →
      dist (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion g) q X)) (E.S.polynomialIdentity (E.spanUniv (fun _ => E.idealInclusion g) (fun _ => E.top) elimInProof_4)) ≤
        (E.Z ^ (k + κ + 4))⁻¹ := fun g hg hgs =>
    hM E (hE.mono (by omega)) m r₁ (fun _ => E.idealInclusion g) q (fun _ => E.top) X elimInProof_4 hι
      (fun i => ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E hg, hadm i⟩)
      (fun i => ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E hg, hAtop i⟩) (fun _ => flagInProof g hg hgs) hMinLeLeftIdentity_16 hNeTopOfLeNeTopDistinct hX hXs hpr
  have hd1Impl := homogeneousComponentMemMove f hf hUnivRangeIdentity_4
  have hd2Impl := homogeneousComponentMemMove f' hf' hUnivRangeIdentity_3
  have ho := hO E (hE.mono (by omega)) m f f' (fun _ => E.top) elimInProof_4 hι hm1 realInProof_34 hmn hf hf' hap coeffInProof_52 hAtop hDisjointUnionEqTop hXs
  have hn1 := hN E (hE.mono (by omega)) m (fun _ => E.idealInclusion f) q X
    (fun i => ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E hf, hadm i⟩) singleInProof_50
  have hn2 := hN E (hE.mono (by omega)) m (fun _ => E.idealInclusion f') (fun _ => E.top) elimInProof_4
    (fun i => ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E hf', hAtop i⟩) hElimIdentity_24
  exact matrixLePow_29 E hι _ _ _ _ hd1Impl hd2Impl hn1 hn2 ho

theorem localResolutionDataMatrix_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m r₀ : ℕ) (f f' : MvPolynomialSubringCondition L) (a c : Option μ → MeasurableBddAboveCarrier L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (W : ∀ i, MixedSampleSpace → expIdentity E.w.D (q' i)), G = 1 ∨ G = matrixInProof_183 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.LogCondition_4 f f' →
      ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ V, E.univRange f V ≤ r₀) → (∀ V, E.univRange f' V ≤ r₀) →
      (∀ i, E.MatrixPosCardBitsData m (a i) (q i)) → (∀ i, E.MatrixPosCardBitsData m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.idealInclusion f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.idealInclusion f' τ j μ') →
      (∀ i, E.NumberFieldCloseLogHeightSetupData m r₀ (q i)) → (∀ i, E.NumberFieldCloseLogHeightSetupData m r₀ (q' i)) → E.LocalResolutionDataCondition X → E.LocalResolutionDataCondition W →
      (∀ i, eventProbability (fun ω => E.finrankBound r₀ (W i) ω ≠ E.submoduleExpIdentity_6 G r₀ X i ω) ≤ E.sc.τ / 16) →
      conePairing (E.S.polynomialIdentity (E.spanUniv a q X)) (E.S.polynomialIdentity (E.spanUniv c q' W)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k₂, c₁, hM⟩ := finrankBoundBound (L := L) κ (k + κ + 4)
  obtain ⟨k₃, c₂, hLe⟩ := localResolutionDataSubring_3 (L := L) k₂
  obtain ⟨c₃, hR⟩ := localResolutionDataSubring hH k₃
  obtain ⟨c₄, hO⟩ := localResolutionDataMatrix_2 hH κ (k + κ + 4)
  obtain ⟨diagonalInProof_6, liftInProof_39⟩ := IsGaloisNeZeroTheory_2.liftEqCastSucc (L := L)
  obtain ⟨c₆, gam_3⟩ := IsGaloisNeZeroTheory_5.tEq_2 (L := L)
  obtain ⟨hComputableGt_3, hN⟩ := polynomialIdentityLeCard_3 (L := L)
  refine ⟨c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆ + hComputableGt_3, fun E hE μ _ _ m r₀ f f' a c G q q' _ _ X W hG hι hm1 realInProof_34 hmn hf hf'
    hap coeffInProof_52 htsImpl hts' hFa hFc hale hcle hCardBound_12 hByIdentity_75 hX hW hres => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hCardIdentity_17 : ((E.disjointUnionImpl f + E.disjointUnionImpl f' : ℕ) : ℝ) ≤ E.Z ^ 3 := coeffInProof_52
  set r₁ := min r₀ (E.disjointUnionImpl f + E.disjointUnionImpl f') with minDisjointUnion
  have hr₁ : (r₁ : ℝ) ≤ E.Z ^ 3 := le_trans (by exact_mod_cast min_le_right _ _) hCardIdentity_17
  have hMinLeLeftIdentity_16 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r₁ (q i) := fun i => leTransMulLeMulRight E (hCardBound_12 i) (min_le_left _ _)
  have hMinLeLeftIdentity_12 : ∀ i, E.NumberFieldCloseLogHeightSetupData m r₁ (q' i) := fun i => leTransMulLeMulRight E (hByIdentity_75 i) (min_le_left _ _)
  have hUnivRangeIdentity_4 : ∀ V, E.univRange f V ≤ r₁ := fun V =>
    le_min (htsImpl V) ((disjointUnionBound_2 E f V).trans (Nat.le_add_right _ _))
  have hUnivRangeIdentity_3 : ∀ V, E.univRange f' V ≤ r₁ := fun V =>
    le_min (hts' V) ((disjointUnionBound_2 E f' V).trans (Nat.le_add_left _ _))
  have flagInProof : ∀ g : MvPolynomialSubringCondition L, (∀ τ j, g τ j ≤ m) → (∀ V, E.univRange g V ≤ r₁) →
      ∀ b : MeasurableBddAboveCarrier L, MeasurableBddAboveCarrier.subringInProof_3 E.g m b → (∀ τ j μ', b τ j μ' ≤ E.idealInclusion g τ j μ') → E.NeZeroSubmoduleCondition m r₁ (E.Z ^ k₂)⁻¹ b := by
    intro g hg hgs b hb hbg
    have h := hR E (hE.mono (by omega)) m r₁ (artinLSeriesLocalResolutionData_8 g) g hm1 realInProof_34 hmn hr₁ hg
      (by rw [idealInclusionIdentity_21]; exact IsGaloisNeZeroTheory_2.subringIdealInclusion E hg) (by rw [idealInclusionIdentity_21]; exact fun _ _ _ => le_rfl) hgs
    rw [idealInclusionIdentity_21] at h
    exact hLe E (hE.mono (by omega)) m r₁ b (E.idealInclusion g) hm1 realInProof_34 hmn hb (IsGaloisNeZeroTheory_2.subringIdealInclusion E hg) hr₁ hbg h
  obtain ⟨elimInProof_4, hXs, hagImpl⟩ := liftInProof_39 E (hE.mono (by omega)) m r₁ q X hr₁ hMinLeLeftIdentity_16 hX
  obtain ⟨hWs, hInc⟩ := IsGaloisNeZeroTheory_2.finrankBoundEqElim E G elimInProof_4 hG hXs
  set submoduleInProof_90 : Option μ → MixedSampleSpace → expIdentity E.w.D E.top := fun i ω => ∑ j, G i j • elimInProof_4 j ω with submoduleExpIdentity_39
  have singleInProof_50 : ∀ i, IsUniformLocal (X i) := (iffCardSubmoduleIndep.1 hX).1
  have hSubmoduleIdentity_138 : ∀ i, IsUniformLocal (submoduleInProof_90 i) := (iffCardSubmoduleIndep.1 hWs).1
  have hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top := (hCardBound_12 none).1.trans (topBound_8 E (hCardBound_12 none))
  have hNeTopOfLeNeTopDistinct : E.NumberFieldCloseLogHeightSetupData m r₁ E.top := IsGaloisNeZeroTheory_2.topInProof_18 E hr₁ hY
  have hDisjointUnionEqTop : E.NumberFieldCloseLogHeightSetupData m (E.disjointUnionImpl f + E.disjointUnionImpl f') E.top := IsGaloisNeZeroTheory_2.topInProof_18 E hCardIdentity_17 hY
  have hAtop : IntegralIdentityLogCondition E.w E.sc m E.top := gam_3 E (hE.mono (by omega)) m r₁ E.top hm1 realInProof_34 hmn hr₁ hNeTopOfLeNeTopDistinct
  have hτ := E.sc.valuePos_2
  have hFinrankBoundIdentity : ∀ i, eventProbability (fun o => E.finrankBound r₁ (X i) o ≠ E.finrankBound r₁ (elimInProof_4 i) o) ≤ E.sc.τ / 32 := fun i =>
    le_trans (le_of_eq (ExportDependsOnTheory.propextSubmoduleEq fun o => ne_comm)) (hagImpl i)
  have hFinrankBoundEqBy_3 : ∀ i, eventProbability (fun o => E.finrankBound r₁ (W i) o ≠ E.finrankBound r₁ (submoduleInProof_90 i) o) ≤ E.sc.τ / 8 := by
    intro i
    have hlowImpl : eventProbability (fun o => E.finrankBound r₁ (W i) o ≠ E.submoduleExpIdentity_6 G r₁ X i o) ≤ E.sc.τ / 16 :=
      le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho h' =>
        ho (finrankBoundIdentity_38 E G (r := r₀) (r' := r₁) (min_le_left _ _) (W i) X i o h')) (hres i)
    have hmat : eventProbability (fun o => E.submoduleExpIdentity_6 G r₁ X i o ≠ E.submoduleExpIdentity_6 G r₁ elimInProof_4 i o) ≤ E.sc.τ / 16 := by
      refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5 (B := fun o => E.finrankBound r₁ (X i) o ≠ E.finrankBound r₁ (elimInProof_4 i) o)
        (C := fun o => E.finrankBound r₁ (X none) o ≠ E.finrankBound r₁ (elimInProof_4 none) o) fun o h1 h2 => ?_) ?_
      · push_neg at h1 h2
        refine not_not.2 (unfoldSumCongrEq_8 E G r₁ X elimInProof_4 i o fun j hj => ?_)
        rcases jIdentity_5 hG i j hj with rfl | rfl
        · exact h1
        · exact h2
      · linarith [hFinrankBoundIdentity i, hFinrankBoundIdentity none]
    have hWr : ∀ o, E.finrankBound r₁ (submoduleInProof_90 i) o = E.submoduleExpIdentity_6 G r₁ elimInProof_4 i o := fun o => by rw [hInc r₁ hr₁ i]
    refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.addBound_5
      (B := fun o => E.finrankBound r₁ (W i) o ≠ E.submoduleExpIdentity_6 G r₁ X i o)
      (C := fun o => E.submoduleExpIdentity_6 G r₁ X i o ≠ E.submoduleExpIdentity_6 G r₁ elimInProof_4 i o) fun o h1 h2 => ?_) ?_
    · push_neg at h1 h2
      push_neg
      rw [hWr o, h1, h2]
    · linarith
  have hTopEqHAtop : ∀ i, E.MatrixPosCardBitsData m (a i) E.top := fun i => ⟨hm1, hmn, realInProof_34, (hFa i).2.2.2.1, hAtop⟩
  have hTopEqLeRfl : ∀ i, E.MatrixPosCardBitsData m (c i) E.top := fun i => ⟨hm1, hmn, realInProof_34, (hFc i).2.2.2.1, hAtop⟩
  have hd1Impl := hM E (hE.mono (by omega)) m r₁ a q (fun _ => E.top) X elimInProof_4 hι hFa hTopEqHAtop
    (fun i => flagInProof f hf hUnivRangeIdentity_4 (a i) (hFa i).2.2.2.1 (hale i)) hMinLeLeftIdentity_16 (fun _ => hNeTopOfLeNeTopDistinct) hX hXs
    (fun i => le_trans (le_of_eq (ExportDependsOnTheory.propextSubmoduleEq fun o => Iff.rfl)) ((hFinrankBoundIdentity i).trans (by linarith)))
  have hd2Impl := hM E (hE.mono (by omega)) m r₁ c q' (fun _ => E.top) W submoduleInProof_90 hι hFc hTopEqLeRfl
    (fun i => flagInProof f' hf' hUnivRangeIdentity_3 (c i) (hFc i).2.2.2.1 (hcle i)) hMinLeLeftIdentity_12 (fun _ => hNeTopOfLeNeTopDistinct) hW hWs hFinrankBoundEqBy_3
  have ho := hO E (hE.mono (by omega)) m f f' a c G (fun _ => E.top) (fun _ => E.top) elimInProof_4 submoduleInProof_90 hG hι hm1 realInProof_34 hmn hf hf'
    hap coeffInProof_52 hTopEqHAtop hTopEqLeRfl hale hcle (fun _ => hDisjointUnionEqTop) (fun _ => hDisjointUnionEqTop) hXs hWs (fun i => by
      rw [ExportDependsOnTheory.valueEqZero_26 fun o h' => h' (by rw [hInc _ hCardIdentity_17 i])]
      positivity)
  have hn1 := hN E (hE.mono (by omega)) m a q X hFa singleInProof_50
  have hn2 := hN E (hE.mono (by omega)) m c (fun _ => E.top) submoduleInProof_90 hTopEqLeRfl hSubmoduleIdentity_138
  exact matrixLePow_29 E hι _ _ _ _ hd1Impl hd2Impl hn1 hn2 ho

theorem distLeSum_6 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r₀ q : ℕ) [NeZero q] (v : PrimesResLargeErrData L) (f : MvPolynomialSubringCondition L) (X : MixedSampleSpace → expIdentity E.w.D q) (n : E.S.X), 1 ≤ m →
      (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r₀ : ℝ) ≤ E.Z ^ 3 → (∀ τ j, f τ j ≤ m) → MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe v) →
      (∀ τ j μ, E.coneAckMembershipNe v τ j μ ≤ E.idealInclusion f τ j μ) → (∀ V, E.univRange f V ≤ r₀) → IntegralIdentityLogCondition E.w E.sc m q →
      E.NumberFieldCloseLogHeightSetupData m r₀ q → IsUniformLocal X → E.S.integralIdentity n = 0 → dist n L2Point.o ≤ E.A * E.Z ^ 2 →
      ∑ V ∈ E.kernelInProof, E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logInProof_41 v V)) q X) n - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe v) q X) n := by
  classical
  intro k
  obtain ⟨k', c₁, hG⟩ := IsGaloisNeZeroTheory_2.integralIdentityEqDist_3 (L := L) (k + 3)
  obtain ⟨c₂, hO⟩ := localResolutionDataMatrix_3 hH 0 k'
  refine ⟨c₁ + c₂ + k + 8, fun E hE m r₀ q _ v f X n hm1 realInProof_34 hmn hr hf hvImpl hvf htsImpl hadm hCardBound_12 hX hn hdn => ?_⟩
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hcR : k + 8 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + k + 8 ≠ 0)) hE.2.1
  have hβ : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hA : (E.A : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_nonneg (by linarith) (by linarith))
  set δ := E.g.β * (E.Z ^ (k + 3))⁻¹ with hδ
  have hb0Impl : E.S.b 0 n = 0 := by
    have h := E.S.surjectiveIffValuation.natAbsEqMul (0 : ℝ≥0) 0 (0 : E.w.W.M.F) n
    rw [L2Filtration.natAbsEqX, RadialMetricAction.valueEqZero_3] at h
    simpa using h
  have hPowEqLeTrans_7 : E.Z ^ 3 / 4 ≤ E.Z ^ 3 / 2 := by have := pow_pos hZ0 3; linarith
  have step : ∀ (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (V : (L ≃ₐ[ℚ] L) × ℕ), V ∉ A →
      E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (IsGaloisNeZeroTheory_2.logInProof_67 E v A)) q X) n +
          E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logInProof_41 v V)) q X) n - 2 * δ ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (IsGaloisNeZeroTheory_2.logInProof_67 E v (insert V A))) q X) n := by
    intro A V hV
    have hSubringEqBy_15 : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (E.logInProof_41 v V)) := by
      rw [← IsGaloisNeZeroTheory_2.localResolutionDataIfPosEq]; exact IsGaloisNeZeroTheory_2.subringInProof_184 E hvImpl _
    have hIdealInclusionIdentity_16 : ∀ τ j μ', E.coneAckMembershipNe (E.logInProof_41 v V) τ j μ' ≤ E.idealInclusion (IsGaloisNeZeroTheory_2.logInProof_81 E f V) τ j μ' :=
      fun τ j μ' => by
        rw [← IsGaloisNeZeroTheory_2.localResolutionDataIfPosEq]; exact IsGaloisNeZeroTheory_2.idealInclusionBound_2 E hvf {V} τ j μ'
    have hSubringEqBy_22 : MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.coneAckMembershipNe (IsGaloisNeZeroTheory_2.logInProof_67 E v A) + E.coneAckMembershipNe (E.logInProof_41 v V)) := by
      rw [← IsGaloisNeZeroTheory_2.insertEqAdd_2 E v hV]; exact IsGaloisNeZeroTheory_2.subringInProof_184 E hvImpl _
    rw [IsGaloisNeZeroTheory_2.insertEqAdd_2 E v hV]
    set a := E.coneAckMembershipNe (IsGaloisNeZeroTheory_2.logInProof_67 E v A)
    set b := E.coneAckMembershipNe (E.logInProof_41 v V)
    have hSubringIdentity_46 : MeasurableBddAboveCarrier.subringInProof_3 E.g m a := IsGaloisNeZeroTheory_2.subringInProof_184 E hvImpl A
    have hSubringIdentity_57 : MeasurableBddAboveCarrier.subringInProof_3 E.g m b := hSubringEqBy_15
    have hFa : E.MatrixPosCardBitsData m a q := ⟨hm1, hmn, realInProof_34, hSubringIdentity_46, hadm⟩
    have modelInProof_49 : E.MatrixPosCardBitsData m b q := ⟨hm1, hmn, realInProof_34, hSubringIdentity_57, hadm⟩
    have hmAImpl : ∀ τ j, IsGaloisNeZeroTheory_2.logInProof_65 E f A τ j ≤ m := fun τ j => (unfoldLe_4 E f A τ j).trans (hf τ j)
    have hSupportSubsetV : ∀ τ j, IsGaloisNeZeroTheory_2.logInProof_81 E f V τ j ≤ m := fun τ j => (unfoldLe_4 E f {V} τ j).trans (hf τ j)
    have htA := IsGaloisNeZeroTheory_2.disjointUnionBound E realInProof_34 hmAImpl
    have htV := IsGaloisNeZeroTheory_2.disjointUnionBound E realInProof_34 hSupportSubsetV
    have coeffInProof_52 : ((E.disjointUnionImpl (IsGaloisNeZeroTheory_2.logInProof_65 E f A) + E.disjointUnionImpl (IsGaloisNeZeroTheory_2.logInProof_81 E f V) : ℕ) : ℝ) ≤ E.Z ^ 3 := by
      push_cast; linarith
    have hUnivRangeIdentity_2 : ∀ W, E.univRange (IsGaloisNeZeroTheory_2.logInProof_65 E f A) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => unfoldLe_4 E f A x.1 x.2) (htsImpl W)
    have hUnivRangeIdentity : ∀ W, E.univRange (IsGaloisNeZeroTheory_2.logInProof_81 E f V) W ≤ r₀ := fun W =>
      le_trans (Finset.sum_le_sum fun x _ => unfoldLe_4 E f {V} x.1 x.2) (htsImpl W)
    have hJImpl : E.LocalResolutionDataCondition (fun _ : Option Empty => X) := by
      let e : expIdentity E.w.D q ≃ (Option Empty → expIdentity E.w.D q) :=
        { toFun := fun x _ => x, invFun := fun g => g none, left_inv := fun _ => rfl,
          right_inv := fun g => funext fun i => by cases i with | none => rfl | some e => exact e.elim }
      exact ExportDependsOnTheory.submoduleIndep hX e
    have hs : ∀ c : MeasurableBddAboveCarrier L, E.spanUniv (fun _ : Option Empty => c) (fun _ => q) (fun _ => X) = E.ℛ.fractionRingAlgebraMap c q X := by
      intro c
      simp [spanUniv, boxSum]
    have hMonoIdentity_5 := hO E (hE.mono (by omega)) (μ := Empty) m r₀ (IsGaloisNeZeroTheory_2.logInProof_65 E f A) (IsGaloisNeZeroTheory_2.logInProof_81 E f V)
      (fun _ => a) (fun _ => b) 1 (fun _ => q) (fun _ => q) (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp)
      hm1 realInProof_34 hmn hmAImpl hSupportSubsetV (IsGaloisNeZeroTheory_2.ifNegHV E f f hV) coeffInProof_52 hUnivRangeIdentity_2 hUnivRangeIdentity (fun _ => hFa) (fun _ => modelInProof_49)
      (fun _ => IsGaloisNeZeroTheory_2.idealInclusionBound_2 E hvf A)
      (fun _ => hIdealInclusionIdentity_16)
      (fun _ => hCardBound_12) (fun _ => hCardBound_12) hJImpl hJImpl (fun i => by
        rw [ExportDependsOnTheory.valueEqZero_26 fun ω h' => h' (emptyEqFinrankBound E r₀ X i ω).symm]
        have := E.sc.valuePos_2
        positivity)
    rw [hs, hs] at hMonoIdentity_5
    have hSphereMembership := hG E (hE.mono (by omega)) m q a b X n hFa modelInProof_49 hX
      (IsGaloisNeZeroTheory_2.valueEqZero_486 E m v hV) hMonoIdentity_5 hn hdn
    have hEquivEqMul : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hSubringIdentity_46⟩
    have hMemInsertOfMemIdentity_2 : lamInProof E.w E.sc E.matrixInProof_11 E.B m b := ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hSubringIdentity_57⟩
    have hLamEqBy_34 : lamInProof E.w E.sc E.matrixInProof_11 E.B m (a + b) := by
      exact ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hSubringEqBy_22⟩
    have hd := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_4 E.ℛ (by omega) hEquivEqMul hMemInsertOfMemIdentity_2 hLamEqBy_34 hadm hX
    have hlip := ZeroFreeHalfPlane.PrimesSubmoduleZModTopData.subLeDist_15 E.S.surjectiveIffValuation (E.ℛ.fractionRingAlgebraMap (a + b) q X)
      (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) hn
    have hctr : dist (E.ℛ.fractionRingAlgebraMap (a + b) q X).shiftByNegFirstMoment (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X).shiftByNegFirstMoment ≤ E.sc.e * E.sc.T ^ 2 :=
      le_trans (ArithmeticProofFramework.L2Filtration.distBound_2 E.S.surjectiveIffValuation.totalRank_eq_one _ _) hd
    have hDistEqBy_17 : dist n L2Point.o ≤ E.g.β * E.Z ^ 3 := by
      rw [hA] at hdn; calc dist n L2Point.o ≤ E.g.β * E.Z * E.Z ^ 2 := hdn
        _ = E.g.β * E.Z ^ 3 := by ring
    have finsuppSingle_53 : E.sc.e * E.sc.T ^ 2 * (E.g.β * E.Z ^ 3) ≤ δ := powBoundInProof_520 E k hcR hZT
    have hAbsLeIdentity : |E.S.b (E.ℛ.fractionRingAlgebraMap (a + b) q X) n - E.S.b (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) n| ≤
        dist (E.ℛ.fractionRingAlgebraMap (a + b) q X).shiftByNegFirstMoment (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X).shiftByNegFirstMoment * dist n L2Point.o := hlip
    have hl2Impl : E.S.b (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X) n - δ ≤ E.S.b (E.ℛ.fractionRingAlgebraMap (a + b) q X) n := by
      have h1 := (abs_le.1 hAbsLeIdentity).1
      have h2 : dist (E.ℛ.fractionRingAlgebraMap (a + b) q X).shiftByNegFirstMoment (E.ℛ.fractionRingAlgebraMap a q X ⊞₂ E.ℛ.fractionRingAlgebraMap b q X).shiftByNegFirstMoment * dist n L2Point.o ≤ δ :=
        le_trans (mul_le_mul hctr hDistEqBy_17 dist_nonneg (mul_nonneg E.sc.valuePos.le (by positivity))) finsuppSingle_53
      linarith
    linarith
  have key : ∀ A : Finset ((L ≃ₐ[ℚ] L) × ℕ),
      ∑ V ∈ A, E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (E.logInProof_41 v V)) q X) n - A.card * (2 * δ) ≤
        E.S.b (E.ℛ.fractionRingAlgebraMap (E.coneAckMembershipNe (IsGaloisNeZeroTheory_2.logInProof_67 E v A)) q X) n := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      have h0 : E.coneAckMembershipNe (IsGaloisNeZeroTheory_2.logInProof_67 E v ∅) = 0 := by
        funext τ k μ
        simp [coneAckMembershipNe, IsGaloisNeZeroTheory_2.logInProof_67]
      rw [h0, E.ℛ.zero, hb0Impl]
      simp
    | insert V A hV ih =>
      rw [Finset.sum_insert hV, Finset.card_insert_of_notMem hV]
      have := step A V hV
      push_cast
      linarith
  have hk := key E.kernelInProof
  rw [IsGaloisNeZeroTheory_2.unfoldLocalResolutionDataEq_2] at hk
  have hfin : (E.kernelInProof.card : ℝ) * (2 * δ) ≤ E.g.β * (E.Z ^ k)⁻¹ := cardLePow_46 E k hAddBound_15
  linarith

end ArtinLSeries.LocalResolutionData

end
