module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem addBound_119 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] (x y : X) :
    radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h1 := RadialMetricAction.powEqMatrix x y
  have h2 := (abs_le.mp (RadialMetricAction.matrixLeMul x y)).2
  have hx := RadialMetricAction.valueNonneg x
  have hy := RadialMetricAction.valueNonneg y
  have hxy := RadialMetricAction.valueNonneg (x ⊞₂ y)
  nlinarith

theorem spanLeSum {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ν : Type} [Fintype ν]
    (u : ν → X) : radius (boxSum Finset.univ u) ≤ ∑ i, radius (u i) := by
  classical
  have key : ∀ l : List ν, radius ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => radius (u i)).sum := by
    intro l
    induction l with
    | nil => simp [RadialMetricAction.valueEqZero_8]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact le_trans (addBound_119 _ _) (by linarith)
  have h := key (Finset.univ : Finset ν).toList
  unfold boxSum
  refine le_of_le_of_eq h ?_
  exact Finset.sum_map_toList _ _

theorem rangeInclusionLeAdd : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m q : ℕ) [NeZero q] (a : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity E.w.D q), E.MatrixPosCardBitsData m a q → IsUniformLocal X →
      radius (E.rangeInclusion a q X) ^ 2 ≤ rangeIoi_5 m a a + (E.sc.T)⁻¹ := by
  refine ⟨3, fun E hE m q _ a X hF hX => ?_⟩
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hF.1, hF.2.1, E.g, E.logBound, E.hMulLeB, hF.2.2.2.1⟩
  have hc3 : 3 ≤ E.matrixInProof_11 := hE.1
  have h1 := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow E.ℛ (by omega) (by omega) addBoundCls addBoundCls hF.2.2.2.2 hX
  rw [RadialMetricAction.matrixEqPow] at h1
  have h1Impl := (abs_le.mp h1).2
  have hred : radius (E.rangeInclusion a q X) = radius (E.ℛ.fractionRingAlgebraMap a q X) := by
    show radius (E.S.res.resInProof _) = _
    unfold ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resInProof
    exact (L2Filtration.matrixIdentity_18 _ _ _ _ 0).2
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < E.sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hEBound : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hp : E.sc.T ^ 3 ≤ E.sc.T ^ E.matrixInProof_11 := pow_le_pow_right₀ coefficientNormInProof hc3
    have hpos : 0 < E.sc.T ^ 3 := by positivity
    have hExpIdentity_2 : E.sc.e ≤ (E.sc.T ^ 3)⁻¹ := le_trans he (inv_anti₀ hpos hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 3)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right hExpIdentity_2 (by positivity)
      _ = (E.sc.T)⁻¹ := by
          have hT0Impl : E.sc.T ≠ 0 := hLtOfLtOfLeIdentity.ne'
          field_simp
  rw [hred]
  linarith

theorem elimLeCard : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (elimInProof_4 : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)), (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) → E.LocalResolutionDataCondition elimInProof_4 →
      radius (E.S.polynomialIdentity (E.spanUniv b q elimInProof_4)) ≤ Fintype.card ν * (E.Z * E.sc.T) := by
  obtain ⟨c, hc⟩ := ArtinLSeries.LocalResolutionData.powBoundInProof_44 (L := L)
  refine ⟨c, ?_⟩
  intro E hE ν _ _ m b q _ elimInProof_4 hF hX
  have hU : ∀ i, IsUniformLocal (elimInProof_4 i) := (ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep.mp hX).1
  have hZ0 : 0 ≤ E.Z := by linarith [E.hZBound]
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZT : E.Z ≤ E.Z * E.sc.T := le_mul_of_one_le_right hZ0 coefficientNormInProof
  have hi : ∀ i, radius (E.ℛ.fractionRingAlgebraMap (b i) (q i) (elimInProof_4 i)) ≤ E.Z * E.sc.T := fun i =>
    le_trans ((pow_le_pow_iff_left₀ (RadialMetricAction.valueNonneg _) hZ0 two_ne_zero).mp
      (hc E hE m (q i) (b i) (elimInProof_4 i) (hF i) (hU i))) hZT
  have hred : radius (E.S.polynomialIdentity (E.spanUniv b q elimInProof_4)) = radius (E.spanUniv b q elimInProof_4) := by
    show radius (E.S.res.resInProof _) = _
    unfold ZeroFreeHalfPlane.Field.DepSubalgebraEndDegreeDepData.resInProof
    exact (L2Filtration.matrixIdentity_18 _ _ _ _ 0).2
  rw [hred]
  calc radius (E.spanUniv b q elimInProof_4) ≤ ∑ i, radius (E.ℛ.fractionRingAlgebraMap (b i) (q i) (elimInProof_4 i)) := spanLeSum _
    _ ≤ ∑ _i : ν, E.Z * E.sc.T := Finset.sum_le_sum fun i _ => hi i
    _ = Fintype.card ν * (E.Z * E.sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

end
