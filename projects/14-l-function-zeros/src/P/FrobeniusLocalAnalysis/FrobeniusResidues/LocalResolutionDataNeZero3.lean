module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FoundationsLemmas
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.LocalResolutionDataStar
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.FrameIdentity
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ZMODLtPow
public import P.FrobeniusLocalAnalysis.FrobeniusResidues.ArtinLSeriesLocalResolutionData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityBound2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModLePow
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.SubringIdealInclusion

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.SwapApplyDefHswapTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem localResolutionDataNeZero_7 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.SubmoduleLenCondition m r₁ F → E.SubmoduleLenCondition m r₂ F' → E.LogCondition_4 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) Q →
      E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 2) → E.NumberFieldCloseLogHeightSetupData m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IntegralIdentityLogCondition E.w E.sc m (q z)) → E.LocalResolutionDataCondition X → j₁ < E.intermediateFieldAlgebraicClosure → j₂ < E.intermediateFieldAlgebraicClosure →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    |radius (E.S.polynomialIdentity (E.spanUniv (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) q X)) ^ 2 - radius (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X)) ^ 2| ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨subalgebraMatrixOfReal, hMulLeJ⟩ := ArtinLSeries.LocalResolutionData.OfPredFalseMeasureRealEmptyTheory.MeasurableSetNNRealTheory.powBoundInProof_97 (L := L) (κ + k + 1)
  refine ⟨subalgebraMatrixOfReal + 2, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 realInProof_34 hmn hr hch hch' hap hxy htx intermediateFieldAdjoin_54 hle hQ
    hS1 hS2 mvPolynomialInProof_11 evalDerivative_2 hqz hadm hX hj₁ hj₂ hF hF' hkerImpl
  have hc2Impl : 2 ≤ E.matrixInProof_11 := (hE.mono (by omega)).1
  have hEBound := hMulLeJ E (hE.mono (by omega))
  have hchain : ∀ l, l ≤ r₂ → E.MvPolynomialReflMoveIntegerCases m l (F' l) := fun l hl =>
    ⟨F', ⟨hch'.1, fun i' hi' => hch'.2.1 i' (by omega), fun i' hi' => hch'.2.2 i' (by omega)⟩, rfl⟩
  have hValueEqZero_22 : ∀ z, IsUniformLocal (X z) := fun z => ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := X)).1 hX).1 z
  have key : ∀ b : ι → MeasurableBddAboveCarrier L, (∀ z, MeasurableBddAboveCarrier.subringInProof_3 E.g m (b z)) →
      |radius (E.S.polynomialIdentity (E.spanUniv b q X)) ^ 2 - ∑ z, ArtinLSeries.rangeIoi_5 m (b z) (b z)| ≤
        (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    intro b hb
    have hT : ∀ z, ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B m (b z) := fun z => ⟨hm1, hmn, E.g, E.logBound, E.hMulLeB, hb z⟩
    have hN : ∀ z, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (b z) (q z) (X z)) := fun z => E.ℛ.topInProof_2 _ (hT z) (hadm z) (hValueEqZero_22 z)
    have hstalk : ∀ z, IsFixedByStabilizer (X z) (E.ℛ.fractionRingAlgebraMap (b z) (q z) (X z)) := fun z => E.ℛ.fix _ (hT z) (hadm z) (hValueEqZero_22 z)
    have h1 : radius (E.S.polynomialIdentity (E.spanUniv b q X)) ^ 2 =
        ∑ z, conePairing (E.ℛ.fractionRingAlgebraMap (b z) (q z) (X z)) (E.ℛ.fractionRingAlgebraMap (b z) (q z) (X z)) := by
      rw [ArtinLSeries.LamDenseIsDenseLamData.SqrtDivSelfStripTheory.tendstoGtRes E.S, ← RadialMetricAction.matrixEqPow]
      exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hX (fun z => E.ℛ.fractionRingAlgebraMap (b z) (q z) (X z)) (fun z => E.ℛ.fractionRingAlgebraMap (b z) (q z) (X z))
        hN hN hstalk hstalk
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun z _ =>
      ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) hc2Impl (hT z) (hT z) (hadm z) (hValueEqZero_22 z)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hon : ∀ z, MeasurableBddAboveCarrier.subringInProof_3 E.g m (E.idealInclusion (F' (t z).2)) := fun z =>
    ArtinLSeries.NeCommMeasurableSetBiUnionTheory.subringIdealInclusion_2 E (hchain _ (hle z).2)
  have hswap : artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y =
      fun z => E.idealInclusion (F' (t (Equiv.swap x y z)).2) := by
    funext z
    simp only [artinLSeriesLocalResolutionData_5, Equiv.swap_apply_def]
    split_ifs <;> rfl
  have hA := key _ hon
  have hB := key (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y) (by rw [hswap]; exact fun z => hon _)
  have hsum : ∑ z, ArtinLSeries.rangeIoi_5 m (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y z)
      (artinLSeriesLocalResolutionData_5 (fun z => E.idealInclusion (F' (t z).2)) x y z) =
      ∑ z, ArtinLSeries.rangeIoi_5 m (E.idealInclusion (F' (t z).2)) (E.idealInclusion (F' (t z).2)) := by
    rw [hswap]
    exact Equiv.sum_comp (Equiv.swap x y) (fun z => ArtinLSeries.rangeIoi_5 m (E.idealInclusion (F' (t z).2)) (E.idealInclusion (F' (t z).2)))
  rw [hsum] at hB
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : 0 < E.Z := by linarith
  have hcard0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hDivPosIdentity : (0 : ℝ) ≤ (E.Z ^ (κ + k + 1))⁻¹ := by positivity
  have hb1 : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ :=
    (mul_le_mul_of_nonneg_left hEBound hcard0).trans (mul_le_mul_of_nonneg_right hcard hDivPosIdentity)
  have hb2 : E.Z ^ κ * (E.Z ^ (κ + k + 1))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    rw [pow_add, pow_add, pow_one]
    field_simp
  have coeffInProof_53 : 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h1Impl : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2' : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hZ0]
      linarith
    calc 2 * ((E.Z ^ k)⁻¹ * E.Z⁻¹) = 2 * E.Z⁻¹ * (E.Z ^ k)⁻¹ := by ring
      _ ≤ 1 * (E.Z ^ k)⁻¹ := by gcongr
      _ = (E.Z ^ k)⁻¹ := one_mul _
  have hA' := abs_le.mp hA
  have hB' := abs_le.mp hB
  rw [abs_le]
  constructor <;> linarith

end ArtinLSeries.LocalResolutionData.SwapApplyDefHswapTheory

end
