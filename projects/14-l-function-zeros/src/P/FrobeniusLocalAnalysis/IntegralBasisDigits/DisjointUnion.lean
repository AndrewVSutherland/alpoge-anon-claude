module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisPrimeEstimates.ResidueCoordinates.BasisRepr

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def neZeroSubmodule {w : QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ} (ℛ : QuantitativeNeZeroSubmoduleDepthData w sc c B) (g : TendstoFinsetSumCondition) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : MeasurableBddAboveCarrier L) (X : MixedSampleSpace → expIdentity w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    MeasurableBddAboveCarrier.subringInProof_3 g m a ∧ MeasurableBddAboveCarrier.subringInProof_3 g m a' ∧ IntegralIdentityLogCondition w sc m q ∧ IsUniformLocal X ∧ y = (ℛ.fractionRingAlgebraMap a q X, ℛ.fractionRingAlgebraMap a' q X)}

structure LocalResolutionData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : QuantitativeImpl.PairMemDomUpperData L
  sc : UltrafilterTendstoAtTopRepData
  B : ℝ
  matrixInProof_11 : ℕ
  ℛ : QuantitativeNeZeroSubmoduleDepthData w sc matrixInProof_11 B
  Z : ℝ
  hZBound : 100 ≤ Z
  algebraMapLeS : w.algebraMapInProof ^ 10 ≤ Z
  hZLeSc : Z ≤ sc.n
  hLogLeSqrt_2 : Real.log sc.lo ≤ Real.sqrt Z
  hLogLeSqrt : Real.log sc.Y ≤ Real.sqrt Z
  p : valuationSubringInProof L
  mBound : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  frameInProof : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (frameInProof • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : TendstoFinsetSumCondition
  logBound : w.RpowNonnegCondition matrixInProof_11 sc g
  hMulLeB : g.β * sc.T ≤ B
  monotoneLe_2 : (g.K : ℝ) ≤ Z
  expBound_4 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  intermediateFieldAlgebraicClosure : ℕ
  hLe_11 : 2 ≤ N₁
  hOneBound_2 : 1 ≤ m₁
  hLe_27 : m₁ ≤ intermediateFieldAlgebraicClosure
  hMulBound_4 : (N₁ : ℝ) * g.η ≤ 1 / 50
  cellInProof : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  valuationIdentityIdentity_5 : g.K = N₁ * intermediateFieldAlgebraicClosure
  υ : ℕ
  hPowBound_9 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  hPowBound_21 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : ExtSpecSubgroupEquivToExtData w.toExt
  S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p
  γ : ℝ
  hValuePos_13 : 0 < γ
  indep : Indep S (neZeroSubmodule ℛ g) (g.β * Z).toNNReal sc.T γ

namespace LocalResolutionData
variable (E : LocalResolutionData L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def SubringLamCondition (c : ℕ) : Prop := c ≤ E.matrixInProof_11 ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem SubringLamCondition.mono {E : LocalResolutionData L} {c c' : ℕ} (hc : c' ≤ c) (h : E.SubringLamCondition c) : E.SubringLamCondition c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have hZImpl : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ hZImpl hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance instNeZero_13 : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance instNeZeroTop : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def NumberFieldCloseLogHeightSetupData (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def finrankBound (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) : MixedSampleSpace → expIdentity E.w.D (E.P ^ r) :=
  fun o => expIdentity_2 (E.w.linearIndependentMemSubmodule 1) (E.P ^ r) (E.w.submoduleInProof_5 1 X o)

abbrev rangeInclusion (a : MeasurableBddAboveCarrier L) (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q) : E.S.R.F := E.S.polynomialIdentity (E.ℛ.fractionRingAlgebraMap a q X)

def NeZeroSubmoduleCondition (m r : ℕ) (δ : ℝ) (a : MeasurableBddAboveCarrier L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : MixedSampleSpace → expIdentity E.w.D q) (X' : MixedSampleSpace → expIdentity E.w.D q'),
    E.NumberFieldCloseLogHeightSetupData m r q → E.NumberFieldCloseLogHeightSetupData m r q' → IsUniformLocal X → IsUniformLocal X' →
    eventProbability (fun o => E.finrankBound r X o ≠ E.finrankBound r X' o) ≤ E.sc.τ / 8 → dist (E.rangeInclusion a q X) (E.rangeInclusion a q' X') ≤ δ

def localResolutionData (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance instNeZero_7 (r : ℕ) : NeZero (E.localResolutionData r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def zModIdentity_15 (r : ℕ) (X : MixedSampleSpace → expIdentity E.w.D E.top) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) : MixedSampleSpace → expIdentity E.w.D E.top :=
  fun o j => (((E.finrankBound r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def coeffIdentity {q q' : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (Y : MixedSampleSpace → expIdentity E.w.D q') : MixedSampleSpace → expIdentity E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def submoduleExpIdentity_3 (r : ℕ) {q q'' : ℕ} (Y : MixedSampleSpace → expIdentity E.w.D q) (H : MixedSampleSpace → expIdentity E.w.D q'') (N : ℕ) : MixedSampleSpace → expIdentity E.w.D N :=
  fun ω j => (((E.finrankBound r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def TopSubmoduleCondition (m r : ℕ) (δ : ℝ) (a : MeasurableBddAboveCarrier L) : Prop :=
  E.NumberFieldCloseLogHeightSetupData m r E.top → ∀ (X : MixedSampleSpace → expIdentity E.w.D E.top) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)),
    IsUniformLocal (fun o => (X o, H o)) → dist (E.rangeInclusion a E.top X) (E.rangeInclusion a E.top (E.zModIdentity_15 r X H)) ≤ δ

def framePre (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def framePre_2 (j : ℕ) : Set ℝ := ⋃ t ∈ E.framePre j, E.g.tendstoGtElimDistinct t

def expInProof_12 (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def localResolutionData_2 : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def logInProof_8 (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.frameInProof⁻¹ ^ ((E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁) * x.1, x.2 + (E.intermediateFieldAlgebraicClosure - 1 - x.2) / E.m₁ * E.m₁)

abbrev MvPolynomialSubringCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def idealInclusion (f : MvPolynomialSubringCondition L) : MeasurableBddAboveCarrier L := fun τ k μ =>
  ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, if k < f τ j then (E.framePre_2 j).indicator 1 μ else 0

abbrev PrimesResLargeErrData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def coneAckMembershipNe (v : PrimesResLargeErrData L) : MeasurableBddAboveCarrier L := fun τ k μ =>
  ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, v τ j k * (E.framePre_2 j).indicator 1 μ

open Classical in
def SubmoduleLenCondition (m r : ℕ) (F : ℕ → MvPolynomialSubringCondition L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.intermediateFieldAlgebraicClosure ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def MvPolynomialReflMoveIntegerCases (m r : ℕ) (f : MvPolynomialSubringCondition L) : Prop := ∃ F : ℕ → MvPolynomialSubringCondition L, E.SubmoduleLenCondition m r F ∧ F r = f

def disjointUnionImpl (f : MvPolynomialSubringCondition L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, f τ j

def LogCondition_4 (f f' : MvPolynomialSubringCondition L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.intermediateFieldAlgebraicClosure → y.2 < E.intermediateFieldAlgebraicClosure → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.logInProof_8 x ≠ E.logInProof_8 y

open Classical in
def kernelInProof : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).image E.logInProof_8

open Classical in
def univRange (f : MvPolynomialSubringCondition L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.intermediateFieldAlgebraicClosure).filter (fun x => E.logInProof_8 x = V), f x.1 x.2

open Classical in
def logInProof_41 (v : PrimesResLargeErrData L) (V : (L ≃ₐ[ℚ] L) × ℕ) : PrimesResLargeErrData L :=
  fun τ j k => if E.logInProof_8 (τ, j) = V then v τ j k else 0

def matrixInProof_183 (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def submoduleExpIdentity_6 {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) :
    ι → MixedSampleSpace → expIdentity E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.finrankBound r (X j) ω

def MatrixPosCardBitsData (m : ℕ) (a : MeasurableBddAboveCarrier L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ MeasurableBddAboveCarrier.subringInProof_3 E.g m a ∧ IntegralIdentityLogCondition E.w E.sc m q

def valuationPrimes (z : E.w.W.M.F) : Prop := MatrixDerivationCondition E.w.toExt E.sc.T z ∧ subringPadicAlgCl E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def LocalResolutionDataCondition {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) : Prop :=
  IsUniformLocal (fun o i => X i o)

def spanUniv {ν : Type} [Fintype ν] (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) : E.w.W.M.F :=
  boxSum Finset.univ fun i => E.ℛ.fractionRingAlgebraMap (a i) (q i) (X i)

def matrixPolynomialIdentity {ι : Type} [Fintype ι] (F F' : ℕ → MvPolynomialSubringCondition L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) : ℝ :=
  conePairing (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F (t z).1)) q X)) (E.S.polynomialIdentity (E.spanUniv (fun z => E.idealInclusion (F' (t z).2)) q X))

end LocalResolutionData

end ArtinLSeries
