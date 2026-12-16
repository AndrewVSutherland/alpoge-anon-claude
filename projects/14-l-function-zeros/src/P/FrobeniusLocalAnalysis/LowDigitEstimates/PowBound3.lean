module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.PrimeAlgebraicNumbers
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixEqZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.MatrixLePow
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.IndicatorOfNotMemIfNeg
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixBound_238 (E : LocalResolutionData L) (x y : E.w.W.M.F) : conePairing x y ≤ conePairing (E.S.polynomialIdentity x) (E.S.polynomialIdentity y) := by
  have h1 := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S x
  have h2 := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S y
  have h3 := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distBound_38 E.S x y
  have h4 : 0 ≤ dist (E.S.polynomialIdentity x) (E.S.polynomialIdentity y) := dist_nonneg
  have h5 : dist (E.S.polynomialIdentity x) (E.S.polynomialIdentity y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (radius x ^ 2 + radius y ^ 2 - dist x y ^ 2) / 2 ≤
    (radius (E.S.polynomialIdentity x) ^ 2 + radius (E.S.polynomialIdentity y) ^ 2 - dist (E.S.polynomialIdentity x) (E.S.polynomialIdentity y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem distLeB_4 {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem powBoundInProof_1639 {Z u eT : ℝ} (κ k : ℕ) (hZImpl : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have hZ0 : 0 < Z := by linarith
  have hZ1 : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ hZ1
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hAsIdealIff : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← hAsIdealIff, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have hZu : Z * u ≤ w := by
    rw [← hAsIdealIff]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hZ1 (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hZ1)
  have hIdealGtElim : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have complexInProof_8 : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [complexInProof_8]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem powBoundInProof_672 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → UltrafilterTendstoTendstoCharZero E m r₁ r₂ F F' → primeAlgebraicNumbers E m r₁ r₂ t q → E.LocalResolutionDataCondition X →
      E.matrixPolynomialIdentity F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.matrixPolynomialIdentity F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := PiOptionEquivProdEmptyTheory.matrixLePow_31 (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := LocalResolutionData.powBoundInProof_42 (L := L) κ
  obtain ⟨c₃, h₃⟩ := LocalResolutionData.powBoundInProof_44 (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (by omega)
  have monicInProof_35 : E.SubringLamCondition c₂ := hE.mono (by omega)
  have hMonoIdentity : E.SubringLamCondition c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, realInProof_34, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, IsUniformLocal (X z) := HfHyTheory.artinLSeriesLocalResolutionData_4 hX
  have hIdealInclusionIdentity_8 : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have hIdealInclusionIdentity_17 : ∀ z, E.MatrixPosCardBitsData m (E.idealInclusion (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, realInProof_34, IsGaloisNeZeroTheory_2.subringIdealInclusion E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have powDvdIdeal : ∀ {a : MeasurableBddAboveCarrier L} {qq : ℕ}, E.MatrixPosCardBitsData m a qq → lamInProof E.w E.sc E.matrixInProof_11 E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.logBound, E.hMulLeB, h4⟩
  have topInProof_2 : ∀ {a : MeasurableBddAboveCarrier L} (z : Option ι), E.MatrixPosCardBitsData m a (q z) → IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap a (q z) (X z)) := by
    intro a z h
    have ht' := powDvdIdeal h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.topInProof_2 (X z) ht' h5 (hU z)
  have fix : ∀ {a : MeasurableBddAboveCarrier L} (z : Option ι), E.MatrixPosCardBitsData m a (q z) → IsFixedByStabilizer (X z) (E.ℛ.fractionRingAlgebraMap a (q z) (X z)) := by
    intro a z h
    have ht' := powDvdIdeal h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X =
      E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t none).1)) (q none) (X none) ⊞₂
        E.spanUniv (fun i => E.idealInclusion (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    HfHyTheory.spanIdentity_26 hX (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t z).1)) (q z) (X z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_8 z))
      (fun z => fix z (hIdealInclusionIdentity_8 z))
  have hsB : E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X =
      E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t none).2)) (q none) (X none) ⊞₂
        E.spanUniv (fun i => E.idealInclusion (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    HfHyTheory.spanIdentity_26 hX (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t z).2)) (q z) (X z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_17 z))
      (fun z => fix z (hIdealInclusionIdentity_17 z))
  have oneMemPow := HfHyTheory.matrixEqZero_106 hX (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t z).1)) (q z) (X z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_8 z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_8 z))
    (fun z => fix z (hIdealInclusionIdentity_8 z)) (fun z => fix z (hIdealInclusionIdentity_8 z))
  have powBoundInProof := HfHyTheory.matrixEqZero_106 hX (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t z).2)) (q z) (X z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_8 z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_17 z))
    (fun z => fix z (hIdealInclusionIdentity_8 z)) (fun z => fix z (hIdealInclusionIdentity_17 z))
  have oneBound := HfHyTheory.matrixEqZero_106 hX (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t z).1)) (q z) (X z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_17 z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_8 z))
    (fun z => fix z (hIdealInclusionIdentity_17 z)) (fun z => fix z (hIdealInclusionIdentity_8 z))
  have mulBoundInProof_4 := HfHyTheory.matrixEqZero_106 hX (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t z).2)) (q z) (X z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_17 z)) (fun z => topInProof_2 z (hIdealInclusionIdentity_17 z))
    (fun z => fix z (hIdealInclusionIdentity_17 z)) (fun z => fix z (hIdealInclusionIdentity_17 z))
  have hCNotMemAdjoin := h₁ E hCoeffMemExpBound m (fun z => E.idealInclusion (F (t z).1)) q X hcard hIdealInclusionIdentity_8 hX
  have hCBound_2 := h₁ E hCoeffMemExpBound m (fun z => E.idealInclusion (F' (t z).2)) q X hcard hIdealInclusionIdentity_17 hX
  have hAuxBnd := h₃ E hMonoIdentity m (q none) (E.idealInclusion (F (t none).1)) (X none) (hIdealInclusionIdentity_8 none) (hU none)
  have hIdealInclusionIdentity_18 := h₂ E monicInProof_35 m (fun z => E.idealInclusion (F (t z).1)) q X hcard hIdealInclusionIdentity_8 hU
  have hIdealInclusionIdentity_12 := h₂ E monicInProof_35 m (fun z => E.idealInclusion (F' (t z).2)) q X hcard hIdealInclusionIdentity_17 hU
  have hab := QuantitativeNeZeroSubmoduleDepthData.powLeMatrix_5 E.ℛ (by omega : 1 ≤ E.matrixInProof_11) (powDvdIdeal (hIdealInclusionIdentity_8 none)) (powDvdIdeal (hIdealInclusionIdentity_17 none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at hIdealInclusionIdentity_18
  rw [hsB] at hIdealInclusionIdentity_12
  unfold LocalResolutionData.matrixPolynomialIdentity
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.fractionRingAlgebraMap (E.idealInclusion (F' (t none).2)) (q none) (X none) with hb
  set Y := E.spanUniv (fun i => E.idealInclusion (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.spanUniv (fun i => E.idealInclusion (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have hMatrixIdentity_109 : conePairing a Y = 0 := oneMemPow
  have hMatrixEqPowBound_2 : conePairing a V = 0 := powBoundInProof
  have hMatrixEqOneBound : conePairing b Y = 0 := oneBound
  have hMatrixEqMulBound : conePairing b V = 0 := mulBoundInProof_4
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have hZImpl : 100 ≤ E.Z := E.hZBound
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have hMatrixNeHA : conePairing (E.S.polynomialIdentity a) (E.S.polynomialIdentity Y) ≤ u ^ 2 := hu2 ▸ hCNotMemAdjoin
  have hUnivEqBy_2 : conePairing (E.S.polynomialIdentity b) (E.S.polynomialIdentity V) ≤ u ^ 2 := hu2 ▸ hCBound_2
  have dA : dist (E.S.polynomialIdentity (a ⊞₂ Y)) (E.S.polynomialIdentity a ⊞₂ E.S.polynomialIdentity Y) ≤ 2 * u := by
    apply distLeB_4 (by positivity)
    have := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S a Y
    rw [hMatrixIdentity_109] at this
    nlinarith
  have dBImpl : dist (E.S.polynomialIdentity (b ⊞₂ V)) (E.S.polynomialIdentity b ⊞₂ E.S.polynomialIdentity V) ≤ 2 * u := by
    apply distLeB_4 (by positivity)
    have := LamDenseIsDenseLamData.SqrtDivSelfStripTheory.distLeMatrix E.S b V
    rw [hMatrixEqMulBound] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ conePairing a b := hab
  have hMatrixConditionIdentity_2 : radius a ^ 2 ≤ E.Z ^ 2 := hAuxBnd
  have hPolynomialIdentityEqBy_8 : radius (E.S.polynomialIdentity a) ≤ E.Z := by
    rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 hMatrixConditionIdentity_2
  have hPolynomialIdentityIdentity_22 : radius (E.S.polynomialIdentity (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]; exact hIdealInclusionIdentity_18
  have hPolynomialIdentityIdentity_21 : radius (E.S.polynomialIdentity (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S]; exact hIdealInclusionIdentity_12
  set submoduleValuationSubring := E.S.polynomialIdentity a with hABound_2
  set normLeC := E.S.polynomialIdentity b with depGt_2
  set cardInProof_8 := E.S.polynomialIdentity Y with hPowEqDivMulCancel_2
  set hValuationBoundIdentity := E.S.polynomialIdentity V with hRMembership_2
  set StarCastGtCondition := E.S.polynomialIdentity (a ⊞₂ Y) with hRA
  set BaseVarArithmeticActionCondition := E.S.polynomialIdentity (b ⊞₂ V) with hAlgebraMapMemO
  have hCardEqBy_120 : radius (submoduleValuationSubring ⊞₂ cardInProof_8) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (submoduleValuationSubring ⊞₂ cardInProof_8) 0 ≤ dist (submoduleValuationSubring ⊞₂ cardInProof_8) StarCastGtCondition + dist StarCastGtCondition 0 := dist_triangle _ _ _
    have h2 : dist (submoduleValuationSubring ⊞₂ cardInProof_8) StarCastGtCondition ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist StarCastGtCondition 0 ≤ E.Z ^ (κ + 1) := hPolynomialIdentityIdentity_22
    show dist (submoduleValuationSubring ⊞₂ cardInProof_8) 0 ≤ _
    linarith
  have i1Impl : conePairing submoduleValuationSubring (normLeC ⊞₂ hValuationBoundIdentity) + conePairing cardInProof_8 (normLeC ⊞₂ hValuationBoundIdentity) ≤ conePairing (submoduleValuationSubring ⊞₂ cardInProof_8) (normLeC ⊞₂ hValuationBoundIdentity) := by
    have := RadialMetricAction.matrixBound (normLeC ⊞₂ hValuationBoundIdentity) submoduleValuationSubring cardInProof_8
    rwa [RadialMetricAction.matrixIdentity (normLeC ⊞₂ hValuationBoundIdentity) submoduleValuationSubring, RadialMetricAction.matrixIdentity (normLeC ⊞₂ hValuationBoundIdentity) cardInProof_8, RadialMetricAction.matrixIdentity (normLeC ⊞₂ hValuationBoundIdentity)] at this
  have i2Impl := RadialMetricAction.matrixBound cardInProof_8 normLeC hValuationBoundIdentity
  have i3Impl : 0 ≤ conePairing cardInProof_8 normLeC := by
    have := matrixBound_238 E Y b
    rwa [RadialMetricAction.matrixIdentity Y b, hMatrixEqOneBound] at this
  have i4Impl := RadialMetricAction.matrixLeDist submoduleValuationSubring BaseVarArithmeticActionCondition (normLeC ⊞₂ hValuationBoundIdentity)
  have powBoundInProof_12 : conePairing a b ≤ conePairing submoduleValuationSubring BaseVarArithmeticActionCondition := by
    have h1 := matrixBound_238 E a (b ⊞₂ V)
    have h2 := RadialMetricAction.matrixBound a b V
    rw [hMatrixEqPowBound_2] at h2
    linarith
  have powDivisibility := RadialMetricAction.matrixLeDist BaseVarArithmeticActionCondition (submoduleValuationSubring ⊞₂ cardInProof_8) StarCastGtCondition
  rw [RadialMetricAction.matrixIdentity BaseVarArithmeticActionCondition (submoduleValuationSubring ⊞₂ cardInProof_8), RadialMetricAction.matrixIdentity BaseVarArithmeticActionCondition StarCastGtCondition] at powDivisibility
  have mulLePow_6 := RadialMetricAction.matrixLeDist (submoduleValuationSubring ⊞₂ cardInProof_8) (normLeC ⊞₂ hValuationBoundIdentity) BaseVarArithmeticActionCondition
  have e1 : radius submoduleValuationSubring * dist BaseVarArithmeticActionCondition (normLeC ⊞₂ hValuationBoundIdentity) ≤ E.Z * (2 * u) :=
    mul_le_mul hPolynomialIdentityEqBy_8 dBImpl dist_nonneg (by linarith)
  have e2 : radius BaseVarArithmeticActionCondition * dist (submoduleValuationSubring ⊞₂ cardInProof_8) StarCastGtCondition ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul hPolynomialIdentityIdentity_21 (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have e3Impl : radius (submoduleValuationSubring ⊞₂ cardInProof_8) * dist (normLeC ⊞₂ hValuationBoundIdentity) BaseVarArithmeticActionCondition ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul hCardEqBy_120 (by rw [dist_comm]; exact dBImpl) dist_nonneg (by positivity)
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.logBound
    have coefficientNormInProof : 1 ≤ E.sc.T := by linarith [E.sc.tEqLeSelfPowLe]
    have hT0Impl : 0 < E.sc.T := by linarith
    have hLeTransIdentity_36 : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have hpowImpl : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixInProof_11 := by
      rw [← pow_add]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hpowImpl) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hLeTransIdentity_36 _)
  have hB := powBoundInProof_1639 κ k hZImpl hu hEBound
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisNeZeroTheory_5

end
