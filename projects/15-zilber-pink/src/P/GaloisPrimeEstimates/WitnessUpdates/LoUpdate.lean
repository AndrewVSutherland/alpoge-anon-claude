module
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrix2
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ValuationSubringAlgebraicNumbersNe_3 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) {ν : Type} [Fintype ν] [DecidableEq ν]
    (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
    (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (x y : ν) (lo hi : ℝ) (pos : κ → ν) (α₀ : κ) (lo' hi' : ℝ) : Prop where
  hBindLePow : bindInProof ≤ (sc.T ^ 5)⁻¹
  ok : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a
  card : (Fintype.card ν : ℝ) ≤ realInProof ^ 4
  valuationIdentity_2 : IsUniformLocal (fun o γ => X γ o)
  iioLePow : radius (Λ.mvPolynomialEqAeval X) ^ 2 ≤ realInProof ^ 6
  hxy : x ≠ y
  hσ : σ ≠ 1
  mulBoundInProof_2 : g.β ≤ lo
  lo_le : lo ≤ hi
  lamBound_5 : hi ≤ g.β * realInProof ^ 2
  algebraicNumbers_4 : K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl x)
  algebraicNumbers : K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl y)
  ratio : (AlgebraicNumbersImpl y : ℝ) * K.Γ ≤ AlgebraicNumbersImpl x
  aEqB_7 : Function.Injective pos
  algebraicNumbersPos_2 : ∀ α, K.NumberFieldCloseLogHeightSetupData (AlgebraicNumbersImpl (pos α))
  hPosEqX : pos α₀ = x
  hYNotMemRange : y ∉ Set.range pos
  hLoLeHi : ∀ m μ, (icoIndicatorLog g (K.iA α₀) (quantitativeInProof_2 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi'

abbrev quantitativeInProof_7 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
    [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) : κ → ℕ → ℝ → ℝ≥0 :=
  fun α => icoIndicatorLog g (K.iA α) (quantitativeInProof_2 p)

structure ValuationSubringAlgebraicNumbersNe_2 {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
    [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
    {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
    {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
    (I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi') (hLEquiv : L ≃ₐ[ℚ] L) where
  C : Type
  [subalgebraMatrixGt : Fintype C]
  [modularFormDiscriminant_2 : DecidableEq C]
  hCardEqPow : Fintype.card C = quantitativeInProof p ^ logIdealRingHom p
  D : NeZeroAlgebraicNumbersCurData w sc g c (TopGoodCutEqnData x y) (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y) C p
  hD : DivisorsImageMatrixCondition x y I.hxy X a hLEquiv g.β D.divisorsImage
  E : NeZeroAlgebraicNumbersCurData w sc g c (TopGoodCutEqnData x y) (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y) C p
  hE : DivisorsImageMatrixCondition x y I.hxy X (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)) σ lo E.divisorsImage
  hEqInProof_7 : E.c₀ = D.c₀
  hEqInProof_2 : E.ul = D.ul
  famAlgebraicNumbers_2 : w.FamImpl sc ν AlgebraicNumbersImpl (PairMemDomUpperData.extendPos pos σ (quantitativeInProof_7 K)) (sc.T ^ 5)⁻¹
  hExpIdentityGtPos : ∀ X' : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun t α => X' (pos α) t) →
    famAlgebraicNumbers_2.mvPolynomialEqAeval X' = K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (pos α)) (K.inlInrLeSelfPow fun α => I.ok.2 (pos α)) fun α => X' (pos α)
  hPartEqZero_2 : ∀ γ, γ ∉ Set.range pos → famAlgebraicNumbers_2.part γ = 0
  famAlgebraicNumbers : w.FamImpl sc ν AlgebraicNumbersImpl (PairMemDomUpperData.extendPos (Function.update pos α₀ y) σ (quantitativeInProof_7 K)) (sc.T ^ 5)⁻¹
  hExpIdentityGtUpdate : ∀ X' : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ), IsUniformLocal (fun t α => X' (Function.update pos α₀ y α) t) →
    famAlgebraicNumbers.mvPolynomialEqAeval X' = K.U.rationalPointEqOne (fun α => AlgebraicNumbersImpl (Function.update pos α₀ y α)) (K.inlInrLeSelfPow fun α => I.ok.2 _)
      fun α => X' (Function.update pos α₀ y α)
  hPartEqZero : ∀ γ, γ ∉ Set.range (Function.update pos α₀ y) → famAlgebraicNumbers.part γ = 0

attribute [instance] ValuationSubringAlgebraicNumbersNe_2.subalgebraMatrixGt ValuationSubringAlgebraicNumbersNe_2.modularFormDiscriminant_2

namespace ValuationSubringAlgebraicNumbersNe_2

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

def singleInProof (v : Bd.C) : w.W.M.F := Λ.mvPolynomialEqAeval (Function.update X x (Bd.D.submoduleZMod_4 v))

def unitsEqMul_2 (v : Bd.C) : w.W.M.F := Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval (Function.update X x (Bd.D.submoduleZMod_4 v))

def u' : w.W.M.F := Bd.famAlgebraicNumbers.mvPolynomialEqAeval X

end ValuationSubringAlgebraicNumbersNe_2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
