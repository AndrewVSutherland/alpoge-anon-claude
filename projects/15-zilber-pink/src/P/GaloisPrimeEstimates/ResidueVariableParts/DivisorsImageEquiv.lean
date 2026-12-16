module
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrixCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.HasFDerivAtFderivCondition
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]

variable {c₂ cF : ℕ} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type} [Fintype κ] [DecidableEq κ]

variable {c : ℕ} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {hxy : x ≠ y}
  {τ : L ≃ₐ[ℚ] L} {matrixInProof_19 : ℝ}
  {divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y)}

variable {lo hi : ℝ}

variable {lo hi : ℝ}

theorem divisorsImageGtElim (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a) (hX : IsUniformLocal fun o γ => X γ o)
    (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) {o : ℝ} (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a o) (X' : MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl x)) (hX' : IsUniformLocal X') :
    w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim (w.submoduleInProof_5 1 X') fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ))
      (Λ.mvPolynomialEqAeval (Function.update X x X')) := by
  have hω : w.subalgebraInProof sc.ω := K.logBound.2.2.1.subalgebraInProof_10
  obtain ⟨-, -, -, -, -, unitInProof_4, hAlgebraMapBound_8, hIsRatBound⟩ := numInProof_5
  have hXm : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.mp hX).1
  have hU : ∀ γ, IsUniformLocal (Function.update X x X' γ) := by
    intro γ
    by_cases h : γ = x
    · subst h; simpa using hX'
    · rw [Function.update_of_ne h]; exact hXm γ
  have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.reindexImpl w hω (matrixInProof_57 x y hxy).symm (fun i => (hK.1 i).1)
    (Λ.submoduleGt_14 hU)
  simp only [Equiv.symm_symm] at h2
  have ha : divisorsImage.a = fun i => a (matrixInProof_57 x y hxy i.1, i.2) := funext hIsRatBound
  have hV : (fun α : Option (TopGoodCutEqnData x y ⊕ Unit) => α.elim (w.submoduleInProof_5 1 X') fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) =
      fun β => w.submoduleInProof_5 1 (Function.update X x X' (matrixInProof_57 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [matrixInProof_57]
    · simp [matrixInProof_57, hAlgebraMapBound_8, Function.update_of_ne γ.2.1]
    · cases u; simp [matrixInProof_57, unitInProof_4, Function.update_of_ne hxy.symm]
  rw [ha, hV]
  exact h2

open scoped Classical in
theorem divisorsImageEquiv (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a) (hX : IsUniformLocal fun o γ => X γ o)
    (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) {a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (ha' : a' = a ∘ Equiv.swap (x, τ) (y, τ)) {o' : ℝ} (Λ' : w.FamImpl sc ν AlgebraicNumbersImpl a' o') :
    w.SubmoduleZModCondition sc (divisorsImage.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ)) divisorsImage.V (Λ'.mvPolynomialEqAeval X) := by
  have hω : w.subalgebraInProof sc.ω := K.logBound.2.2.1.subalgebraInProof_10
  obtain ⟨-, -, hPowerSeries, -, -, unitInProof_4, hAlgebraMapBound_8, hIsRatBound⟩ := numInProof_5
  have hXm : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.mp hX).1
  have hs : ∀ i, MeasurableCondition sc.n (a' i) := by
    subst ha'; intro i; exact (hK.1 _).1
  have h2 := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubmoduleZModCondition.reindexImpl w hω (matrixInProof_57 x y hxy).symm hs (Λ'.submoduleGt_14 hXm)
  simp only [Equiv.symm_symm] at h2
  have hV : divisorsImage.V = fun β => w.submoduleInProof_5 1 (X (matrixInProof_57 x y hxy β)) := by
    funext α
    rcases α with _ | (γ | u)
    · simp [NeZeroAlgebraicNumbersNoneData.V, matrixInProof_57, hPowerSeries]
    · simp [NeZeroAlgebraicNumbersNoneData.V, matrixInProof_57, hAlgebraMapBound_8]
    · cases u; simp [NeZeroAlgebraicNumbersNoneData.V, matrixInProof_57, unitInProof_4]
  have hinj : Function.Injective
      (fun j : Option (TopGoodCutEqnData x y ⊕ Unit) × (L ≃ₐ[ℚ] L) => (matrixInProof_57 x y hxy j.1, j.2)) := by
    rintro ⟨j₁, j₂⟩ ⟨k₁, k₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext ((matrixInProof_57 x y hxy).injective h.1) h.2
  have ha : divisorsImage.a ∘ Equiv.swap (none, τ) (some (.inr ()), τ) = fun i => a' (matrixInProof_57 x y hxy i.1, i.2) := by
    subst ha'
    funext i
    have hMulMemAdjoin := hinj.map_swap (none, τ) (some (.inr ()), τ) i
    simp only at hMulMemAdjoin
    simp only [Function.comp_apply, hIsRatBound]
    rw [hMulMemAdjoin]
    rfl
  rw [ha, hV]
  exact h2

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.HasFDerivAtFderivCondition
