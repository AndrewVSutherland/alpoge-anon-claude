module
public import P.GaloisReductionEstimates.ResidueInvariance.CurToExt
public import P.GaloisReductionEstimates.RationalPointHeights.ValuationSubringDistCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p}

def CondSuccCondition (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : MixedSampleSpace → 𝓞 L, Loc V₀ ∧ eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x

def FinrankNatDegreeCondition (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) (x : w.W.M.F) : Prop :=
  w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ)) D.divisorsImage.V x

end NeZeroAlgebraicNumbersCurData

structure NeZeroAlgebraicNumbersToExtData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt}
    {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) where
  D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S
  E : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S
  X_eq : E.divisorsImage.X = D.divisorsImage.X
  prodSingleGt : E.Y = D.Y
  hDivisorsImageIdentity : E.divisorsImage.T₀ = D.divisorsImage.T₀
  hEqInProof_2 : E.ul = D.ul
  hEqInProof_7 : E.c₀ = D.c₀
  hDivisorsImageIdentity_2 : D.divisorsImage.matrixInProof_19 = g.β
  hDivisorsImageIdentity_3 : E.divisorsImage.matrixInProof_19 = g.β
  b : ℕ
  b' : ℕ
  node : ∀ a : 𝓞 L, ∃ s : AlgebraicClosureZMod p.1.P,
    s ^ ((p.1.P : ℕ) ^ b) = p.1.ι (D.divisorsImage.τ • a) ∧ s ^ ((p.1.P : ℕ) ^ b') = p.1.ι (E.divisorsImage.τ • a)
  wide : max (((p.1.P : ℕ) : ℝ) ^ b * D.hi) (((p.1.P : ℕ) : ℝ) ^ b' * E.hi) ≤
    Fintype.card C / 2 * min (((p.1.P : ℕ) : ℝ) ^ b * D.lo) (((p.1.P : ℕ) : ℝ) ^ b' * E.lo)
  matrixInProof_15 : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b' * E.lo) ∨
    ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ Real.exp (-g.η) * (((p.1.P : ℕ) : ℝ) ^ b * D.lo)
  xs : C → w.W.M.F
  toExtInProof_3 : ∀ v, D.CondSuccCondition (D.ul v) (xs v)
  us : C → w.W.M.F
  toExtInProof_6 : ∀ v, E.CondSuccCondition (D.ul v) (us v)
  resIdentity_12 : ∀ v, radius (S.polynomialIdentity (xs v)) = radius (S.polynomialIdentity (xs D.c₀))
  resIdentity_15 : ∀ v, radius (S.polynomialIdentity (us v)) = radius (S.polynomialIdentity (us D.c₀))
  lowIdentity : ∀ v, conePairing (S.polynomialIdentity (xs v)) (S.polynomialIdentity (us v)) = conePairing (S.polynomialIdentity (xs D.c₀)) (S.polynomialIdentity (us D.c₀))
  u' : w.W.M.F
  toExtInProof_5 : E.FinrankNatDegreeCondition u'
  v₁ : C
  realInProof_3 : ℝ
  hRealNonneg : 0 ≤ realInProof_3
  hMatrixLeAdd : conePairing (S.polynomialIdentity (us v₁)) (E.repEqZero E.divisorsImage.X) ≤ E.divisorsImageInr + realInProof_3
  toExtInProof : w.W.M.F
  oneLeMulOfOneLeOfOneLe : w.W.M.F
  quantitativeDivisorsImage : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData (entropyFiltration w.W D.divisorsImage.X)
  quantitativeInProof_18 : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData toExtInProof
  quantitativeInProof_21 : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData (entropyFiltration w.W D.Y)
  quantitativeInProof_16 : ZeroFreeHalfPlane.Field.QuantitativeImpl.QuantitativeCondition w.toSubmoduleMaskElimMaskData oneLeMulOfOneLeOfOneLe
  divisorsImage_3 : L2Filtration.IsOpposite (entropyFiltration w.W D.divisorsImage.X) toExtInProof
  toExtInProof_13 : L2Filtration.IsOpposite (entropyFiltration w.W D.Y) oneLeMulOfOneLeOfOneLe
  divisorsImage_4 : L2Filtration.PairingsCancelOnSteps (entropyFiltration w.W D.divisorsImage.X) toExtInProof (xs D.c₀)
  divisorsImage_5 : L2Filtration.PairingsCancelOnSteps (entropyFiltration w.W D.divisorsImage.X) toExtInProof u'
  toExtInProof_9 : L2Filtration.PairingsCancelOnSteps (entropyFiltration w.W D.Y) oneLeMulOfOneLeOfOneLe (xs D.c₀)
  toExtInProof_11 : L2Filtration.PairingsCancelOnSteps (entropyFiltration w.W D.Y) oneLeMulOfOneLeOfOneLe u'
  hMatrixLeAdd_2 : conePairing (xs D.c₀) (entropyFiltration w.W D.divisorsImage.X) ≤ D.rangeIoiDivisorsImage + realInProof_3
  hMatrixLeAdd_4 : conePairing (xs D.c₀) (entropyFiltration w.W D.Y) ≤ D.divisorsImageInr + realInProof_3
  hMatrixLeAdd_5 : conePairing u' (entropyFiltration w.W D.divisorsImage.X) ≤ E.divisorsImageInr + realInProof_3
  hMatrixLeAdd_3 : conePairing u' (entropyFiltration w.W D.Y) ≤ E.rangeIoiDivisorsImage + realInProof_3
  resResIdentity : |radius (S.polynomialIdentity u') ^ 2 - radius (S.polynomialIdentity (us D.c₀)) ^ 2| ≤ realInProof_3
  subringInProof_16 : ℝ
  hOneLeSubring : 1 ≤ subringInProof_16
  lamBound_5 : D.hi ≤ g.β * subringInProof_16 ∧ E.hi ≤ g.β * subringInProof_16
  hPowLeSubring : ((p.1.P : ℕ) : ℝ) ^ b * D.hi ≤ g.β * subringInProof_16 ∧ ((p.1.P : ℕ) : ℝ) ^ b' * E.hi ≤ g.β * subringInProof_16
  pow_le : ((p.1.P : ℕ) : ℝ) ^ b ≤ subringInProof_16 ^ 3 ∧ ((p.1.P : ℕ) : ℝ) ^ b' ≤ subringInProof_16 ^ 3
  filterLeB : radius (S.polynomialIdentity (xs D.c₀)) ^ 2 ≤ subringInProof_16 ∧ radius (S.polynomialIdentity (us D.c₀)) ^ 2 ≤ subringInProof_16 ∧ radius (S.polynomialIdentity u') ^ 2 ≤ subringInProof_16
  hSubringBound : g.η⁻¹ ≤ subringInProof_16
  arithmeticPos : g.η ≤ 1
  rangeLeAdd : D.gMemIdeal ≤ subringInProof_16 ∧ D.divisorsImageInr ≤ subringInProof_16 ∧ D.rangeIoiDivisorsImage ≤ subringInProof_16 ∧ E.gMemIdeal ≤ subringInProof_16 ∧ E.divisorsImageInr ≤ subringInProof_16 ∧ E.rangeIoiDivisorsImage ≤ subringInProof_16
  hSubringLePow : subringInProof_16 ≤ sc.T ^ ((1 : ℝ) / 10)
  powIdentity_12 : radius (S.repEqZero D.divisorsImage.X) ^ 2 ≤ subringInProof_16 ∧ radius (S.repEqZero D.Y) ^ 2 ≤ subringInProof_16

end ArtinLSeries.ResidueInvariance
