module
public import P.GaloisResidueFamilies.DepthFamilyDistances.ZModLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.MatrixNonneg

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.IsGaloisLeSqrtOfSqLeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distBound_35 {X : Type*} [MetricSpace X] [RadialMetricAction X] {y y' z z' : X} {e N N' : ℝ}
    (h1 : dist y z ≤ e) (h2 : dist y' z' ≤ e) (hip : 0 ≤ conePairing z z') (hN : radius y ≤ N) (hN' : radius y' ≤ N') :
    dist y y' ≤ 2 * e + √((N + e) ^ 2 + (N' + e) ^ 2) := by
  have hz : radius z ≤ N + e := by
    have := dist_triangle z y 0
    have hz0Impl : radius z = dist z 0 := rfl
    have hy0 : radius y = dist y 0 := rfl
    rw [dist_comm] at h1
    linarith
  have hz' : radius z' ≤ N' + e := by
    have := dist_triangle z' y' 0
    have hz0Impl : radius z' = dist z' 0 := rfl
    have hy0 : radius y' = dist y' 0 := rfl
    rw [dist_comm] at h2
    linarith
  have hzzImpl : dist z z' ≤ √((N + e) ^ 2 + (N' + e) ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [integrableOnEqIoi]
    have a1 := pow_le_pow_left₀ (valueNonneg z) hz 2
    have a2 := pow_le_pow_left₀ (valueNonneg z') hz' 2
    linarith
  have ht := dist_triangle4 y z z' y'
  rw [dist_comm z' y'] at ht
  linarith

theorem distGt_5 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c)
    (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m' a') (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m' q')
    {X : MixedSampleSpace → expIdentity w.D q} {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    sc.ω.EvalGtNcardCondition (1 / 5) fun P => dist (w.polynomialIdentity P (R.fractionRingAlgebraMap a q X)) (w.polynomialIdentity P (R.fractionRingAlgebraMap a' q' X')) ≤
      2 * sc.e + √((radius (R.fractionRingAlgebraMap a q X) + sc.e) ^ 2 + (radius (R.fractionRingAlgebraMap a' q' X') + sc.e) ^ 2) := by
  obtain ⟨-, hIn, hn⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha
  obtain ⟨-, -, hn'⟩ := ToListSingletonFoldrNilTheory.algebraMapMapRingHom ha'
  obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := id ha
  obtain ⟨-, -, g', -, -, hBoxConditionGtAlgebraMap⟩ := id ha'
  obtain ⟨-, -, hM1⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha hq hX
  obtain ⟨-, -, hM2⟩ := ToListSingletonFoldrNilTheory.depthGtSubmodule R ha' hq' hX'
  rw [hn] at hM1
  rw [hn'] at hM2
  change sc.ω.EvalGtNcardCondition (1 / 10) _ at hM1 hM2
  have hτ : sc.τ / 4 ≤ sc.τ := by
    have := sc.valuePos_2
    linarith
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt _ hM1 hM2) (by norm_num) ?_
  rintro P hP ⟨hQ1Impl, hQ2Impl⟩
  obtain ⟨E, hE⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha hq hX P hP
  obtain ⟨E', hEImpl⟩ := ToListSingletonFoldrNilTheory.zModLePow_3 hc ha' hq' hX' P hP
  have hc1 := hQ1Impl E ⟨hE.1, fun α τ' => (hE.2 α τ').trans hτ⟩
  have hc2Impl := hQ2Impl E' ⟨hEImpl.1, fun α τ' => (hEImpl.2 α τ').trans hτ⟩
  have hip := CoreHATheory.matrixNonneg_32 w P (A := fun p : Unit × (L ≃ₐ[ℚ] L) => a p.2)
    (A' := fun p : Unit × (L ≃ₐ[ℚ] L) => a' p.2) (fun i => (hdiscInProof_2 i.2).1) (fun i => (hBoxConditionGtAlgebraMap i.2).1) hE hEImpl
  have hSp : P ∈ w.submoduleAddSubmonoid := hIn hP
  exact distBound_35 hc1 hc2Impl hip (le_of_eq (w.polynomialIdentityIdentity_4 hSp _).2) (le_of_eq (w.polynomialIdentityIdentity_4 hSp _).2)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.IsGaloisDistTriangleTheory.IsGaloisLeSqrtOfSqLeTheory
