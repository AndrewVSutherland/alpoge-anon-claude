module
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrix2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.EqOfHeqHKTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

theorem eqOfHeqEq {q q' : ℕ} (h : q = q') {A : MixedSampleSpace → expIdentity w.D q} {B : MixedSampleSpace → expIdentity w.D q'} (hAB : HEq A B) :
    w.submoduleInProof_5 1 A = w.submoduleInProof_5 1 B := by
  subst h
  rw [eq_of_heq hAB]

open ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory in
theorem divisorsImageGtElim_2 {ν : Type} [Fintype ν] [DecidableEq ν] {c₂ : ℕ} {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
    (K : ValuationSubringLogBoundTEqTEqData w c₂ cF sc g realInProof σ p κ) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl a)
    {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} (hX : IsUniformLocal fun o γ => X γ o) {x y : ν} {hxy : x ≠ y} {τ : L ≃ₐ[ℚ] L}
    {matrixInProof_19 : ℝ} {divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c (TopGoodCutEqnData x y) Unit (ExpIdentityAlgebraicNumbersCarrier w AlgebraicNumbersImpl x y) (expIdentity w.D (AlgebraicNumbersImpl y)) (AlgebraicNumbersImpl x) (rowIdealSpan AlgebraicNumbersImpl x y)}
    (numInProof_5 : DivisorsImageMatrixCondition x y hxy X a τ matrixInProof_19 divisorsImage) {naturalInProof_60 : ν → ℕ} [∀ γ, NeZero (naturalInProof_60 γ)] (hK' : K.MeasurableConditionAlgebraic naturalInProof_60 a)
    (hQ : ∀ γ, γ ≠ x → naturalInProof_60 γ = AlgebraicNumbersImpl γ) {o : ℝ} (Λ' : w.FamImpl sc ν naturalInProof_60 a o) (X' : ∀ γ, MixedSampleSpace → expIdentity w.D (naturalInProof_60 γ))
    (hX' : ∀ γ, IsUniformLocal (X' γ)) (ecInProof_2 : ∀ γ, γ ≠ x → HEq (X' γ) (X γ)) :
    w.SubmoduleZModCondition sc divisorsImage.a (fun α => α.elim (w.submoduleInProof_5 1 (X' x)) fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) (Λ'.mvPolynomialEqAeval X') := by
  have hω : w.subalgebraInProof sc.ω := K.logBound.2.2.1.2.1
  have h := PairMemDomUpperData.SubmoduleZModCondition.reindexImpl w hω (matrixInProof_57 x y hxy).symm (fun i => (hK'.1 i).1) (Λ'.submoduleGt_14 hX')
  obtain ⟨-, -, -, -, -, hUy, hIsOpenImmersionEqHU, ha⟩ := numInProof_5
  have ha' : divisorsImage.a = fun i => a ((matrixInProof_57 x y hxy).symm.symm i.1, i.2) := funext ha
  have hV : (fun α : Option (TopGoodCutEqnData x y ⊕ Unit) => α.elim (w.submoduleInProof_5 1 (X' x)) fun γ => w.submoduleInProof_5 1 (divisorsImage.U γ)) =
      fun β => w.submoduleInProof_5 1 (X' ((matrixInProof_57 x y hxy).symm.symm β)) := by
    funext β
    rcases β with _ | (γ | ⟨⟩)
    · rfl
    · show w.submoduleInProof_5 1 (divisorsImage.U (.inl γ)) = w.submoduleInProof_5 1 (X' γ.1)
      rw [hIsOpenImmersionEqHU]
      exact (eqOfHeqEq (hQ γ.1 γ.2.1) (ecInProof_2 γ.1 γ.2.1)).symm
    · show w.submoduleInProof_5 1 (divisorsImage.U (.inr ())) = w.submoduleInProof_5 1 (X' y)
      rw [hUy]
      exact (eqOfHeqEq (hQ y hxy.symm) (ecInProof_2 y hxy.symm)).symm
  rw [ha', hV]
  exact h

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.EqOfHeqHKTheory
