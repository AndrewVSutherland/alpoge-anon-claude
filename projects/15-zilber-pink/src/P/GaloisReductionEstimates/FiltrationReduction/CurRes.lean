module
public import P.GaloisReductionEstimates.FiltrationReduction.ErrToF
public import P.GaloisReductionEstimates.FiltrationReduction.ZModGtSub
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
public import P.GaloisReductionEstimates.FiltrationReduction.SubmonoidEndBound
public import P.GaloisReductionEstimates.FiltrationReduction.IsConstructibleMemAsIdeal
public import P.GaloisReductionEstimates.FiltrationReduction.PolynomialIdentityLeSubmonoidEnd
public import P.GaloisReductionEstimates.FiltrationReduction.PowLeMatrix
public import P.GaloisReductionEstimates.FiltrationReduction.PowLeRes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure NeZeroAlgebraicNumbersCurData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] (p : valuationSubringInProof L) where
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
  ord : ∀ v q, (w.res p).ValuationLamCondition cur.D.saturatedFiltration ((p.1.ι (divisorsImage.τ • ul v) : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

abbrev Y : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl (.inr ())) := D.divisorsImage.U (.inr ())

def submonoidEndRes : submonoidEnd (haveIPrime_2 p.1.P) (w.A.res p.1.P).M := (w.res p).zModGtSub D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal

def mvPolynomialEqAeval (v : C) : OnePoint (AlgebraicClosureZMod p.1.P) := ((p.1.ι (D.divisorsImage.τ • D.ul v) : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P))

def submoduleZMod_4 (v : C) : MixedSampleSpace → expIdentity w.D N := w.submoduleSubfieldZMod 1 D.divisorsImage.X fun o => D.ul v * w.submoduleInProof_5 1 D.Y o

def divisorsImageInr : ℝ := ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.a (some (.inr ()), τ'))

def rangeIoiDivisorsImage : ℝ := ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.a (none, τ'))

def gMemIdeal : ℝ := D.rangeIoiDivisorsImage + ∑ γ : σ₀, ∑ τ', rangeIoi_2 sc.n (D.divisorsImage.a (some (.inl γ), τ'))

def o (dataInProof_11 : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def curInProof (dataInProof_11 : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def dataAlgebraicNumbers : CurToNNRealTheory.DataImpl w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p := { D with }

variable {D}

abbrev repEqZero {Γ : Type} (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) (Z : MixedSampleSpace → Γ) : (w.A.res p.1.P).M.F :=
  entropyFiltration (w.A.res p.1.P) Z

variable (D)

theorem transNeENNReal : D.submonoidEndRes.MatrixSubmonoidEndCondition :=
  (w.res p).unfoldSubmonoidEnd D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal

theorem mulLeSubmonoidEnd (t : ℝ≥0) (ht1Impl : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.divisorsImageInr - D.o ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (t • D.repEqZero D.Y) D.submonoidEndRes - D.submonoidEndRes.ringHomEqSupport :=
  D.dataAlgebraicNumbers.mulLeSubmonoidEnd t ht1Impl ht ht'

theorem mulLeSubmonoidEnd_2 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.gMemIdeal - D.o ≤ submonoidEnd.isIntegralToSubring (D.mvPolynomialEqAeval v) (t • D.repEqZero fun o => (D.submoduleZMod_4 v o, D.divisorsImage.T₀ o)) D.submonoidEndRes :=
  D.dataAlgebraicNumbers.mulLeSubmonoidEnd_2 v t ht

theorem isConstructibleMemAsIdeal (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.rangeIoiDivisorsImage - D.o ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (t • D.repEqZero D.divisorsImage.X) D.submonoidEndRes :=
  D.dataAlgebraicNumbers.isConstructibleMemAsIdeal t ht

theorem submonoidEndBound (t : ℝ≥0) (ht1Impl : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (t • D.repEqZero D.divisorsImage.X) D.submonoidEndRes - D.submonoidEndRes.ringHomEqSupport :=
  D.dataAlgebraicNumbers.submonoidEndBound t ht1Impl ht ht'

theorem distBound_32 (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.divisorsImage.τ • u) = p.1.ι (D.divisorsImage.τ • D.ul v)) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x) :
    dist (D.submonoidEndRes.ringHomBound (D.mvPolynomialEqAeval v)) (w.resInProof p x) ≤ D.curInProof :=
  D.dataAlgebraicNumbers.distBound_32 u hu hh v huv V₀ locInl hpr x hx

theorem polynomialIdentityLeSubmonoidEnd (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.divisorsImage.τ • u) = p.1.ι (D.divisorsImage.τ • D.ul v)) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.divisorsImage.matrixInProof_19) :
    t * radius (w.resInProof p x) ^ 2 - t * (radius (w.resInProof p x) + 1) * sc.T ^ (-8 : ℤ) ≤ submonoidEnd.isIntegralToSubring (D.mvPolynomialEqAeval v) (t • w.resInProof p x) D.submonoidEndRes :=
  D.dataAlgebraicNumbers.polynomialIdentityLeSubmonoidEnd u hu hh v huv V₀ locInl hpr x hx t ht

theorem powLeMatrix_4 (B : FamElimInrDepNilData) (hB : B.Is fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o)) :
    -(D.gMemIdeal + D.divisorsImageInr) - D.o / (g.β * sc.T ^ 2) ≤
      conePairing D.submonoidEndRes (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W))) :=
  D.dataAlgebraicNumbers.powLeMatrix_4 B hB

theorem curBound : D.submonoidEndRes.ringHomEqSupport ≤ (D.cur.k * D.divisorsImage.D₁ + D.cur.err) / (D.cur.k * D.divisorsImage.matrixInProof_19) := by
  have hA : 0 ≤ D.divisorsImage.matrixInProof_19 := le_trans g.hValuePos.le D.divisorsImage.hMatrixBound_3
  have h1 := (w.res p).mulBoundInProof_89 D.cur.D.saturatedFiltration D.cur.k D.divisorsImage.matrixInProof_19.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.curBound (by positivity))

theorem powLeRes (u : 𝓞 L) (hu : ∀ v', D.divisorsImage.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : MixedSampleSpace → 𝓞 L) (locInl : Loc V₀)
    (hpr : eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x) :
    radius D.submonoidEndRes ^ 2 ≤ radius (w.resInProof p x) ^ 2 + (radius (w.resInProof p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.dataAlgebraicNumbers.powLeRes u hu hh V₀ locInl hpr x hx

theorem powLeRes_2 (x : w.W.M.F)
    (hx : w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ)) D.divisorsImage.V x) :
    radius D.submonoidEndRes ^ 2 ≤ radius (w.resInProof p x) ^ 2 + (radius (w.resInProof p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.dataAlgebraicNumbers.powLeRes_2 x hx

end NeZeroAlgebraicNumbersCurData

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
