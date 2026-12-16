module
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrixCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.SubmoduleZMod
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageEquiv
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

variable {c₂ cF : ℕ} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type} [Fintype κ] [DecidableEq κ]

theorem existsDivisorsImageAlgebraicNumbers (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a) (hν : (Fintype.card ν : ℝ) ≤ realInProof ^ 4 + 2)
    {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl x) (τ : L ≃ₐ[ℚ] L) {matrixInProof_19 : ℝ} (isCoprimeAlgebraMap_2 : g.β ≤ matrixInProof_19) (hMatrixLePow_2 : matrixInProof_19 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (hMatrixBound : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y),
      DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage := by
  exact SubOneLtFloorTEqTheory.existsDivisorsImageAlgebraicNumbers K hc hc₂ hK hν hX hxy hQ τ isCoprimeAlgebraMap_2 hMatrixLePow_2 hint hMatrixBound heq

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {matrixInProof_19 : ℝ}
  {divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y)}

theorem divisorsImageGtElim (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a) (hX : IsUniformLocal fun o γ => X γ o)
    (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) {o : ℝ} (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o) (X' : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl x)) (hX' : IsUniformLocal X') :
    w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim (w.submoduleInProof_5 1 X') fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ))
      (Λ.mvPolynomialEqAeval (Function.update X x X')) := by
  exact HasFDerivAtFderivCondition.divisorsImageGtElim K hK hX numInProof_5 Λ X' hX'

open scoped Classical in
theorem divisorsImageEquiv (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a) (hX : IsUniformLocal fun o γ => X γ o)
    (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.FamImpl sc ν AlgebraicNumbersImpl a' o') :
    w.SubmoduleZModCondition sc (divisorsImage.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) divisorsImage.V (Λ'.mvPolynomialEqAeval X) := by
  exact HasFDerivAtFderivCondition.divisorsImageEquiv K hK hX numInProof_5 ha' Λ'

theorem rangeIoiIdentity_2 (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) :
    ∑ τ', rangeIoi_2 sc.n (divisorsImage.a (none, τ')) = PairMemDomUpperData.rangeIoi_11 sc a x := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := numInProof_5
  simp [hA, matrixInProof_57, PairMemDomUpperData.rangeIoi_11]

theorem rangeIoiIdentity_4 (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) :
    ∑ τ', rangeIoi_2 sc.n (divisorsImage.a (some (.inr ()), τ')) = PairMemDomUpperData.rangeIoi_11 sc a y := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := numInProof_5
  simp [hA, matrixInProof_57, PairMemDomUpperData.rangeIoi_11]

theorem rangeIoiEqUniv (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) :
    ∑ γ : TopGoodCutEqnData x y, ∑ τ', rangeIoi_2 sc.n (divisorsImage.a (some (.inl γ), τ')) =
      ∑ γ ∈ (Finset.univ.erase x).erase y, PairMemDomUpperData.rangeIoi_11 sc a γ := by
  obtain ⟨-, -, -, -, -, -, -, hA⟩ := numInProof_5
  rw [Finset.sum_subtype ((Finset.univ.erase x).erase y) (p := fun γ => γ ≠ x ∧ γ ≠ y)
    (by intro γ; simp [and_comm])]
  · simp [hA, matrixInProof_57, PairMemDomUpperData.rangeIoi_11]
  · infer_instance

variable {lo hi : ℝ}

theorem ofApplySumLeSum (h : InvNonnegCondition (g := g) a x y τ lo hi) :
    ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ := by
  obtain ⟨A, B, hA, hB, -, -, hM⟩ := h
  intro m μ
  rw [hA, hB]
  simp only [DepTauCardDepData.of_applyInProof]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, hle, -, -⟩ := hM i
    by_cases h1 : m < (B τ).f i
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hle), hφ]
    · rw [if_neg h1]; exact bot_le
  · refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hφ, -, hle', -⟩ := hM i
    by_cases h1 : m + 1 < (A τ).f i
    · rw [if_pos h1, if_pos (by omega), hφ]
    · rw [if_neg h1]; exact bot_le

theorem quantitativeInProof_11 (h : InvNonnegCondition (g := g) a x y τ lo hi) : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ') := by
  obtain ⟨A, B, hA, hB, hBA, -, -⟩ := h
  intro τ' hτ'
  rw [hA, hB, hBA τ' hτ']

theorem matrixInProof_193 (h : InvNonnegCondition (g := g) a x y τ lo hi) (hT : 1 ≤ sc.T) (hlo : g.β ≤ lo) (isCoprimeAlgebraMap_2 : g.β ≤ matrixInProof_19)
    (hMatrixLePow_2 : matrixInProof_19 ≤ lo ∨ matrixInProof_19 = g.β) :
    ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ matrixInProof_19 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ := by
  exact ToRealOfRealMeasurableCoeNnrealTheory.matrixInProof_193 h hT hlo isCoprimeAlgebraMap_2 hMatrixLePow_2

theorem divisorsImageHne (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) (h : InvNonnegCondition (g := g) a x y τ lo hi) : divisorsImage.AddMonoidAlgebraCondition lo hi := by
  exact ToRealOfRealMeasurableCoeNnrealTheory.divisorsImageHne numInProof_5 h

theorem divisorsImageMatrix (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) (h : InvNonnegCondition (g := g) a x y τ lo hi)
    (hlo : 0 ≤ lo ∧ 0 ≤ hi) : divisorsImage.D₁ ≤ divisorsImage.matrixInProof_19 * hi := by
  exact ToRealOfRealMeasurableCoeNnrealTheory.divisorsImageMatrix numInProof_5 h hlo

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
