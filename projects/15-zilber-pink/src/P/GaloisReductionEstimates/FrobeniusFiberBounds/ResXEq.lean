module
public import P.GaloisReductionEstimates.FiltrationReduction.HyyHy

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

namespace NeZeroAlgebraicNumbersCurData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}

def CondSuccCondition (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) (u : 𝓞 L) (x : w.W.M.F) : Prop :=
  ∃ V₀ : MixedSampleSpace → 𝓞 L, Loc V₀ ∧ eventProbability (fun o => V₀ o ≠ D.divisorsImage.V none o + u * D.divisorsImage.V (some (.inr ())) o) ≤ sc.τ / 4 ∧
    w.SubmoduleZModCondition sc D.divisorsImage.a (fun α => α.elim V₀ fun γ => w.submoduleInProof_5 1 (D.divisorsImage.U γ)) x

def FinrankNatDegreeCondition (D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p) (x : w.W.M.F) : Prop :=
  w.SubmoduleZModCondition sc (D.divisorsImage.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.divisorsImage.τ) (some (.inr ()), D.divisorsImage.τ)) D.divisorsImage.V x

end NeZeroAlgebraicNumbersCurData

structure NeZeroAlgebraicNumbersResData (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (carrierInProof_13 carrierInProof_14 : Type) [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] (N : ℕ) [NeZero N]
    (AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (C : Type) [Fintype C] [DecidableEq C] (p : valuationSubringInProof L) where
  D : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p
  E : NeZeroAlgebraicNumbersCurData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p
  X_eq : E.divisorsImage.X = D.divisorsImage.X
  prodSingleGt : E.Y = D.Y
  hDivisorsImageIdentity : E.divisorsImage.T₀ = D.divisorsImage.T₀
  hEqInProof_2 : E.ul = D.ul
  hEqInProof_7 : E.c₀ = D.c₀
  hDivisorsImageIdentity_2 : D.divisorsImage.matrixInProof_19 = g.β
  realInProof : ℝ
  hRealBound : 100 ≤ realInProof
  T_eq : sc.T = realInProof ^ 30
  B : FamElimInrDepNilData
  hB : B.Is fun o => (D.divisorsImage.X o, D.divisorsImage.T₀ o, D.Y o)
  TrdegSubmoduleCondition : FamElimInrDepNilData
  hBX : TrdegSubmoduleCondition.Is D.divisorsImage.X
  matrixInProof_129 : FamElimInrDepNilData
  matrixInProof_88 : matrixInProof_129.Is D.Y
  xs : C → w.W.M.F
  toExtInProof_3 : ∀ v, D.CondSuccCondition (D.ul v) (xs v)
  us : C → w.W.M.F
  toExtInProof_6 : ∀ v, E.CondSuccCondition (D.ul v) (us v)
  u' : w.W.M.F
  toExtInProof_5 : E.FinrankNatDegreeCondition u'
  resIdentity_12 : ∀ v, radius (w.resInProof p (xs v)) = radius (w.resInProof p (xs D.c₀))
  resIdentity_15 : ∀ v, radius (w.resInProof p (us v)) = radius (w.resInProof p (us D.c₀))
  lowIdentity : ∀ v, conePairing (w.resInProof p (xs v)) (w.resInProof p (us v)) = conePairing (w.resInProof p (xs D.c₀)) (w.resInProof p (us D.c₀))
  resLePow : radius (w.resInProof p (xs D.c₀)) ^ 2 ≤ realInProof ^ 6
  resLePow_3 : radius (w.resInProof p (us D.c₀)) ^ 2 ≤ realInProof ^ 6
  resLePow_2 : radius (w.resInProof p u') ^ 2 ≤ realInProof ^ 6
  bindInProof : ℝ
  hBindNonneg : 0 ≤ bindInProof
  hBindLePow : bindInProof ≤ realInProof ^ (-145 : ℤ)
  resResIdentity : |radius (w.resInProof p u') ^ 2 - radius (w.resInProof p (us D.c₀)) ^ 2| ≤ bindInProof
  rangeLeAdd : radius (w.resInProof p (us D.c₀)) ^ 2 ≤ E.gMemIdeal + bindInProof
  addLeRes : E.gMemIdeal + E.divisorsImageInr ≤ radius (w.resInProof p (us D.c₀)) ^ 2 + bindInProof
  matrixLePow_3 : conePairing (w.resInProof p (xs D.c₀)) (D.repEqZero D.divisorsImage.X) ≤ D.rangeIoiDivisorsImage + bindInProof
  matrixLePow_2 : conePairing (w.resInProof p u') (D.repEqZero D.Y) ≤ E.rangeIoiDivisorsImage + bindInProof
  hBindLeMatrix : -bindInProof ≤ conePairing (w.resInProof p u') (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W))
  negY : -(D.divisorsImageInr + bindInProof) ≤ conePairing (w.resInProof p (xs D.c₀)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W))
  resTop_2 : L2Filtration.IsOpposite (w.resInProof p (B.top w.W)) (w.resInProof p (B.existsCharZeroIsAlgClosed w.W))
  resTop_3 : L2Filtration.IsOpposite (w.resInProof p (TrdegSubmoduleCondition.top w.W)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W))
  resMatrix_2 : L2Filtration.IsOpposite (w.resInProof p (matrixInProof_129.top w.W)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W))
  topInProof_13 : L2Filtration.PairingsCancelOnSteps (w.resInProof p (matrixInProof_129.top w.W)) (w.resInProof p (matrixInProof_129.existsCharZeroIsAlgClosed w.W)) (w.resInProof p u')
  topInProof_12 : L2Filtration.PairingsCancelOnSteps (w.resInProof p (TrdegSubmoduleCondition.top w.W)) (w.resInProof p (TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) (w.resInProof p (xs D.c₀))
  realBound_4 : E.rangeIoiDivisorsImage ≤ realInProof
  divisorsImageBound : radius (D.repEqZero D.divisorsImage.X) ^ 2 ≤ realInProof
  powBoundInProof_118 : radius (D.repEqZero D.Y) ^ 2 ≤ realInProof
  existsValuationSubringAlgebraic : ∀ q, 2 * matrixInProof_92 sc g ≤ q →
    (w.res p).ValuationLamCondition E.cur.D.saturatedFiltration OnePoint.infty q ≤ E.hyyHy (6 * E.curInProof * √sc.T)

namespace NeZeroAlgebraicNumbersResData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

def Φ (v : C) : (w.A.res p.1.P).M.F := w.resInProof p (S.xs v)

def u (v : C) : (w.A.res p.1.P).M.F := w.resInProof p (S.us v)

def resInProof_6 : ℝ := radius (S.Φ S.D.c₀) ^ 2

def instIsUltrametricDistMatrix : ℝ := radius (S.u S.D.c₀) ^ 2

def δ : ℝ≥0 := (S.realInProof ^ (-40 : ℤ)).toNNReal

def resInProof_5 : ℝ := g.β * S.realInProof ^ (-140 : ℤ)

def SubmonoidEndOnePointCondition_2 (ζ : submonoidEnd (haveIPrime_2 p.1.P) (w.A.res p.1.P).M) (IntermediateFieldFiniteDimensional_2 HI : ℝ≥0) (gMemIdeal divisorsImageInr : ℝ) : Prop :=
  ζ.MatrixSubmonoidEndCondition ∧ radius ζ ^ 2 ≤ S.resInProof_6 + S.realInProof ^ (-200 : ℤ) ∧
  (HI : ℝ) * divisorsImageInr - S.resInProof_5 ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (HI • S.E.repEqZero S.E.Y) ζ - ζ.ringHomEqSupport ∧
  (∀ v, (IntermediateFieldFiniteDimensional_2 : ℝ) * gMemIdeal - S.resInProof_5 ≤ submonoidEnd.isIntegralToSubring (S.E.mvPolynomialEqAeval v) (IntermediateFieldFiniteDimensional_2 • S.E.repEqZero fun o => (S.E.submoduleZMod_4 v o, S.E.divisorsImage.T₀ o)) ζ) ∧
  (∀ v, ((S.δ * IntermediateFieldFiniteDimensional_2 : ℝ≥0) : ℝ) * S.resInProof_6 - S.resInProof_5 ≤ submonoidEnd.isIntegralToSubring (S.E.mvPolynomialEqAeval v) ((S.δ * IntermediateFieldFiniteDimensional_2) • S.Φ v) ζ) ∧
  -(HI : ℝ) * (gMemIdeal + divisorsImageInr) - S.resInProof_5 ≤ HI * conePairing ζ (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (w.resInProof p (S.B.existsCharZeroIsAlgClosed w.W)))

end NeZeroAlgebraicNumbersResData

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
