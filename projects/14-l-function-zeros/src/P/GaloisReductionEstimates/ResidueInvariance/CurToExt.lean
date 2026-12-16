module
public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisReductionEstimates.FiltrationReduction.ZModGtSub

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ArtinLSeries.ResidueInvariance
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure NeZeroAlgebraicNumbersCurData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
    (S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p) where
  divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ Unit carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl
  logBound : w.RpowNonnegCondition c sc g
  hPowLeC : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : NeZeroAlgebraicNumbersDivisorsData divisorsImage F
  lo : ℝ
  hi : ℝ
  mulBoundInProof_2 : g.β ≤ lo
  lo_le : lo ≤ hi
  lamBound_5 : hi ≤ g.β * sc.T ^ 2
  subInProof : divisorsImage.AddMonoidAlgebraCondition lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  hValueEqZero : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (divisorsImage.τ • ul v)
  off : ∀ v v', divisorsImage.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  normLeHeight : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, S.res.ValuationLamCondition cur.D.saturatedFiltration ((p.1.ι (divisorsImage.τ • ul v) : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : ExtSpecSubgroupEquivToExtData w.toExt} {p : valuationSubringInProof L}
  {S : LamDenseIsDenseLamData w.toSubmoduleMaskElimMaskData cp p} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S)

abbrev Y : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl (.inr ())) := D.divisorsImage.U (.inr ())

def submonoidEndRes : submonoidEnd (haveIPrime_2 p.1.P) S.R := S.res.zModGtSub D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal

def mvPolynomialEqAeval (v : C) : OnePoint (AlgebraicClosureZMod p.1.P) := ((p.1.ι (D.divisorsImage.τ • D.ul v) : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P))

def submoduleZMod_4 (v : C) : MixedSampleSpace → expIdentity w.D N := w.submoduleSubfieldZMod 1 D.divisorsImage.X fun o => D.ul v * w.submoduleInProof_5 1 D.Y o

def divisorsImageInr : ℝ := ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.a (some (.inr ()), τ'))

def rangeIoiDivisorsImage : ℝ := ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.a (none, τ'))

def gMemIdeal : ℝ := D.rangeIoiDivisorsImage + ∑ γ : σ₀, ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.a (some (.inl γ), τ'))

def o (dataInProof_11 : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def curInProof (dataInProof_11 : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev repEqZero {Γ : Type} (dataInProof_11 : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C S) (Z : MixedSampleSpace → Γ) : S.R.F := S.repEqZero Z

variable (D)

theorem transNeENNReal : D.submonoidEndRes.MatrixSubmonoidEndCondition :=
  S.res.unfoldSubmonoidEnd D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal

end NeZeroAlgebraicNumbersCurData

end ArtinLSeries.ResidueInvariance
