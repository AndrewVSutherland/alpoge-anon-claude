import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbersMatrixIntermediate
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.IsOpenEmbeddingAway
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers

open Module Matrix ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3
open AlgebraicNumberSetting hiding AlgebraicNumbers
open WithZeroAlgebraicClosureTheory (AlgebraicNumbers)
open scoped InnerProductSpace
noncomputable section
namespace ThetaConstants

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : snocLast} [NumberField M] {e : AlgebraicNumbers →+* ℂ} {ε : ℚ → AlgebraicNumbers}

structure Ab (M : snocLast) (e : AlgebraicNumbers →+* ℂ) (ε : ℚ → AlgebraicNumbers) (n : Type) [Fintype n] [DecidableEq n] where
  θ : ZmultiplesCarrier n → AlgebraicNumbers
  Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)
  Ω : Matrix n n ℂ
  c : ℂ
  avImpl : AlgebraicNumbersAddMonoidEndData ε θ Φ
  minpolyIdentity : AlgebraicNumbersMatrixIntermediate e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem symEq_5 (t : ℚ) (a : ZmultiplesCarrier n) : existsEncArr (t • a) = (t : ℝ) • existsEncArr a := by ext <;> simp [existsEncArr]

structure AddMonoidEndSubmoduleData (Φ : DualCondition M →* AddMonoid.End (ZmultiplesCarrier n ⧸ submoduleInProof_19 n)) (l : ℕ) (L : AddSubgroup (ZmultiplesCarrier n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, subIsSymm a b = z
  le : ∀ a ∈ L, l • a ∈ submoduleInProof_19 n
  adjoinLeSubmodule : ∀ g (a a' : ZmultiplesCarrier n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end ThetaConstants

end
