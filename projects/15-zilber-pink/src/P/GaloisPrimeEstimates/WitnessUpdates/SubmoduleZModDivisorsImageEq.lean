module
public import P.GaloisPrimeEstimates.WitnessUpdates.LoUpdate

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

namespace quantitativeInProof_30

variable {w : PairMemDomUpperData L} {c cF : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {realInProof : ℝ} {σ : L ≃ₐ[ℚ] L} {p : valuationSubringInProof L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {AlgebraicNumbersImpl : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {bindInProof : ℝ} {Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof}
  {X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : ValuationSubringAlgebraicNumbersNe_3 K AlgebraicNumbersImpl a bindInProof Λ X x y lo hi pos α₀ lo' hi'} {hLEquiv : L ≃ₐ[ℚ] L} (Bd : ValuationSubringAlgebraicNumbersNe_2 I hLEquiv)

theorem submoduleZModDivisorsImageEq : Bd.unitsEqMul_2 Bd.D.c₀ = Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X := by
  have hX : Bd.D.submoduleZMod_4 Bd.D.c₀ = X x := by
    funext o
    have h0 : Bd.D.ul Bd.D.c₀ = 0 := Bd.D.hValueEqZero
    show expIdentity_3 _ (Bd.D.divisorsImage.X o) (Bd.D.ul Bd.D.c₀ * _) = X x o
    rw [h0, zero_mul, Bd.hD.2.2.1]
    funext j
    simp [expIdentity_3, expIdentity_2]
  show Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval (Function.update X x (Bd.D.submoduleZMod_4 Bd.D.c₀)) = Bd.famAlgebraicNumbers_2.mvPolynomialEqAeval X
  rw [hX, Function.update_eq_self]

end quantitativeInProof_30

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
