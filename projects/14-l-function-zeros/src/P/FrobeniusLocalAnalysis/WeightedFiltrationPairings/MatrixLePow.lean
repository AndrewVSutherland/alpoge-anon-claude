module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistLePow
public import P.GaloisResidueFamilies.DepthFamilyDistances.DistLePow2
public import P.GaloisResidueFamilies.DepthFamilyDistances.PowLeMatrix
public import P.GaloisResidueFamilies.DepthFamilyDistances.MatrixLePow

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem matrixLePow {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a)
    (ha' : lamInProof w sc c B m a') (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |conePairing (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) - rangeIoi_5 m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply HstAbsDistSubLeTheory.matrixLePow R <;> assumption

theorem powLeCard {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) : radius (R.fractionRingAlgebraMap a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply HstAbsDistSubLeTheory.powLeCard R <;> assumption

theorem onePointLeCard {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a')
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ^ 2 ≤ rangeIoi_12 m a a' + sc.e * sc.T ^ 2 := by
  apply HstAbsDistSubLeTheory.onePointLeCard R <;> assumption

theorem distLePow_27 {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a')
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q X) ≤ √(rangeIoi_12 m a a') + sc.e * sc.T ^ 2 := by
  apply HstAbsDistSubLeTheory.distLePow_27 R <;> assumption

theorem distLePow_4 {m q : ℕ} [NeZero q] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (ha' : lamInProof w sc c B m a')
    (haaImpl : lamInProof w sc c B m (a + a')) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap (a + a') q X) (R.fractionRingAlgebraMap a q X ⊞₂ R.fractionRingAlgebraMap a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply SumToFinsetLeDivSelfTheory.distLePow_4 R <;> assumption

theorem distBound_54 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (hLtInProof_12 : lamInProof w sc c B m (κ • a)) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap (κ • a) q X) (κ • R.fractionRingAlgebraMap a q X) ≤ sc.e * sc.T ^ 2 := by
  apply SumToFinsetLeDivSelfTheory.distBound_54 R <;> assumption

theorem distLePow_50 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → MeasurableBddAboveCarrier L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, lamInProof w sc c B m (a i)) (hs : lamInProof w sc c B m (∑ i, a i))
    (nonnegativeLeMax : ∀ s : Finset ν, lamInProof w sc c B m (∑ i ∈ s, a i))
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (R.fractionRingAlgebraMap (∑ i, a i) q X) (boxSum Finset.univ fun i => R.fractionRingAlgebraMap (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply SumToFinsetLeDivSelfTheory.distLePow_50 R <;> assumption

theorem powLeMatrix_5 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a)
    (ha' : lamInProof w sc c B m' a') (hq : IntegralIdentityLogCondition w sc m q) (hq' : IntegralIdentityLogCondition w sc m' q') {X : MixedSampleSpace → expIdentity w.D q}
    {X' : MixedSampleSpace → expIdentity w.D q'} (hX : IsUniformLocal X) (hX' : IsUniformLocal X') :
    -(sc.e * sc.T ^ 2) ≤ conePairing (R.fractionRingAlgebraMap a q X) (R.fractionRingAlgebraMap a' q' X') := by
  apply IsGaloisDistTriangleTheory.powLeMatrix_5 R <;> assumption

theorem mulLeMatrix {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Δ : Type} [Fintype Δ] {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ conePairing (R.fractionRingAlgebraMap a q X) (entropyFiltration w.W Z) := by
  apply IsGaloisDistTriangleTheory.mulLeMatrix R <;> assumption

theorem matrixHsupp {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (hc2Impl : 2 ≤ c) (ha : lamInProof w sc c B m a)
    (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    |conePairing (R.fractionRingAlgebraMap a q X) (entropyFiltration w.W X) - rangeIoi_6 m a| ≤ sc.e * sc.T ^ 2 := by
  apply MulSelfLtMulSelfPropDecidableTheory.matrixHsupp R <;> assumption

theorem powLeMatrix_3 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) (evalFinrankIdentity : FamElimInrDepNilData) (hB : radius (evalFinrankIdentity.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -rangeIoi_6 m a - sc.e * sc.T ^ 2 ≤ conePairing (R.fractionRingAlgebraMap a q X) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.W) := by
  apply IsGaloisDistTriangleTheory.powLeMatrix_3 R <;> assumption

theorem matrixLePow_22 {m q : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) {Ω v : ℕ} (hQEqMul : q = Ω * v) (mvPowerSeriesPderiv : IntegralIdentityLogCondition w sc m Ω) :
    conePairing (R.fractionRingAlgebraMap a q X) (entropyFiltration w.W fun o => elimInProof_10 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply MulSelfLtMulSelfPropDecidableTheory.matrixLePow_22 R <;> assumption

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
