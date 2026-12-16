module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ResidueField
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.Subring2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.ExistsLocalResolutionDataArtin
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.LocalResolutionDataLeMatrix
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.PowEqRange
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtSpan
public import P.GaloisPrimeEstimates.TruncatedTowers.MatrixLeToNNReal2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.MLeNRLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem localResolutionDataLeSpanUniv_2 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
      (E.A : ℝ) * radius F.spanUniv_3 ^ 2 - E.g.β * (E.Z ^ k)⁻¹ ≤ (E.A : ℝ) * conePairing F.spanUniv_3 (spanUniv_13 F) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := IsGaloisMeasureTheoryTheory.existsLocalResolutionDataArtin (L := L)
  obtain ⟨c₂, hc₂⟩ := NegLeTEqTheory.localResolutionDataLeMatrix hH (k + κ + 1)
  refine ⟨c₁ + c₂, ?_⟩
  intro E hE F hM
  classical
  have hq₁ : ArtinLSeries.IntegralIdentityLogCondition E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have toIntegerInProof := hc₂ E (hE.mono (by omega)) F
  have hXs : IsUniformLocal (fun ω k' => F.elimInProof_4 k' ω) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := F.X) (E' := fun ω k' => F.elimInProof_4 k' ω) F.valuationIdentity_2
  have hBoundedDegreeIdentity : ∀ k', IsUniformLocal (F.elimInProof_4 k') := (iffCardSubmoduleIndep (E := F.elimInProof_4)).mp hXs |>.1
  have powDvdIdeal : ∀ a : MeasurableBddAboveCarrier L, MeasurableBddAboveCarrier.subringInProof_3 E.g F.m a → ArtinLSeries.lamInProof E.w E.sc E.matrixInProof_11 E.B F.m a :=
    fun a h => ⟨F.hOneLeM, F.m_le_n, E.g, E.logBound, E.hMulLeB, h⟩
  have submoduleMatrix_214 := powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_81 F)
  have hTs := powDvdIdeal _ (IsGaloisMeasureTheoryTheory.subringInProof_113 F)
  have minpolyInProof_4 : ∀ j, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) := fun j => E.ℛ.topInProof_2 _ submoduleMatrix_214 hq₁ (hBoundedDegreeIdentity j)
  have nonnegativeGt : ∀ j, IsFixedByStabilizer (F.elimInProof_4 j) (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) := fun j => E.ℛ.fix _ submoduleMatrix_214 hq₁ (hBoundedDegreeIdentity j)
  have hsN : ∀ j, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) := fun j => E.ℛ.topInProof_2 _ hTs hq₁ (hBoundedDegreeIdentity j)
  have hsF : ∀ j, IsFixedByStabilizer (F.elimInProof_4 j) (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) := fun j => E.ℛ.fix _ hTs hq₁ (hBoundedDegreeIdentity j)
  have h1 : conePairing F.spanUniv_3 (spanUniv_13 F) =
      ∑ j, conePairing (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) :=
    ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hXs _ _ minpolyInProof_4 hsN nonnegativeGt hsF
  have h2 : radius F.spanUniv_3 ^ 2 = ∑ j, radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) ^ 2 := by
    rw [← RadialMetricAction.matrixEqPow]
    rw [show F.spanUniv_3 = boxSum Finset.univ fun j => E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j) from rfl]
    rw [ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hXs _ _ minpolyInProof_4 minpolyInProof_4 nonnegativeGt nonnegativeGt]
    simp only [RadialMetricAction.matrixEqPow]
  have h3 : ∑ j, radius (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) ^ 2 ≤
      ∑ j, conePairing (E.ℛ.fractionRingAlgebraMap F.y F.q₁ (F.elimInProof_4 j)) (E.ℛ.fractionRingAlgebraMap F.s F.q₁ (F.elimInProof_4 j)) +
        (F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹ := by
    have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => toIntegerInProof j
    rw [Finset.sum_sub_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith [E.hZBound]
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have hPowEqPowAdd : 0 < E.Z ^ k := pow_pos hZ0 k
  have hPowEqLeTrans_11 : 0 < E.Z ^ κ := pow_pos hZ0 κ
  have hkeyImpl : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have he : E.Z * ((F.M : ℝ) * (E.Z ^ (k + κ + 1))⁻¹) = (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ := by
      rw [pow_add, pow_add, pow_one]
      field_simp
    rw [he]
    calc (F.M : ℝ) / E.Z ^ κ * (E.Z ^ k)⁻¹ ≤ 1 * (E.Z ^ k)⁻¹ := by
          gcongr
          exact (div_le_one hPowEqLeTrans_11).2 hM
      _ = (E.Z ^ k)⁻¹ := one_mul _
  rw [h1, h2, hA]
  have e1 := mul_le_mul_of_nonneg_left h3 (le_of_lt (mul_pos filterInProof_54 hZ0))
  have e2 := mul_le_mul_of_nonneg_left hkeyImpl filterInProof_54.le
  nlinarith [e1, e2]

end ArtinLSeries.LocalResolutionData.MLeNIsGaloisTheory.MLeNRLeTheory

end
