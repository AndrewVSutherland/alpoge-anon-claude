import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubmoduleCondition
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.MatrixCondition

namespace subgroupInProof_3

open AlgebraicNumberSetting ComplexTori ChartsAndUniformization ThetaCharacteristics.K Matrix
open AllData NumberField Height

structure Lw {n : Type} [Fintype n] [DecidableEq n] {M : snocLast} (E : ℚ → AlgebraicNumbers) (θ : ZmultiplesCarrier n → AlgebraicNumbers)
    (Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ ChartsAndUniformization.submoduleInProof_19 n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, SubmoduleCondition_5 E θ g.1 N U ∧ ∀ a : ZmultiplesCarrier n, N • a ∈ ChartsAndUniformization.submoduleInProof_19 n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgebraicNumbers, ∀ g : DualCondition M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

structure subsemiringDep {n n' ι : Type} [Fintype n] [Fintype n'] [Fintype ι] (Ω : Matrix n n ℂ)
    (Ω' : Matrix n' n' ℂ) (φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier n') (N : ℕ) : Prop where
  lin : ∀ i, MatrixCondition_7 Ω Ω' (φ i)
  sum : ∀ a b, ∑ i, subIsSymm (φ i a) (φ i b) = subIsSymm a b
  ne : N ≠ 0
  den : ∀ i, ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 n, N • φ i a ∈ ChartsAndUniformization.submoduleInProof_19 n'

variable {k M : snocLast} {e : AlgebraicNumbers →+* ℂ} {E : ℚ → AlgebraicNumbers}
end subgroupInProof_3
