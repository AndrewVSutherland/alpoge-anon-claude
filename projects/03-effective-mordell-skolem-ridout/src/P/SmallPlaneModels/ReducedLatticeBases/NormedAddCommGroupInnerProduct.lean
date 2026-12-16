module
public import P.SmallPlaneModels.ReducedLatticeBases.HouseCondition

@[expose] public section

namespace Arithmetic.CurveReduction.MatrixPosDefCondition_2

open NumberField Module
open scoped nonZeroDivisors

def NumberFieldFractionalIdealCondition_3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : InfinitePlace K → ℝ), (∀ w, 0 < t w) →
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * Real.sqrt |(discr K : ℝ)| <
      ∏ w, t w ^ w.mult →
    ∃ a ∈ (I : FractionalIdeal (𝓞 K)⁰ K), a ≠ 0 ∧ ∀ w, w a < t w

def NumberFieldFinrankCondition_177 : Prop :=
  ∃ c : ℕ → ℕ, ∀ (K : Type) [Field K] [NumberField K], ∃ κ : ℝ, 1 ≤ κ ∧
    κ ≤ c (finrank ℚ K) * ((discr K).natAbs : ℝ) ^ c (finrank ℚ K) ∧ InfinitePlaceCondition_3 K κ ∧
    InfinitePlaceCondition_2 K (⌈8 * κ⌉₊ ^ finrank ℚ K) ∧ HouseCondition_2 K κ

def NormedAddCommGroupInnerProduct_5 : Prop :=
  ∃ c : ℕ → ℕ → ℕ, ∀ (K : Type) [Field K] [NumberField K] (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E] (N : NumberFieldToFunInfinitePlaceData K E) (M : Submodule (𝓞 K) E),
    M.FG → Submodule.span K (M : Set E) = ⊤ →
    ∃ (b : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, b a ∈ M) ∧ (∀ a, 0 < lam a) ∧ 0 < N₀ ∧
      (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * b.repr s a)) ∧
      (∀ a w, N.toFun w (b a) ≤ lam a) ∧
      (∀ a w s, w (b.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ c (finrank K E) (finrank ℚ K) *
        ((discr K).natAbs : ℝ) ^ c (finrank K E) (finrank ℚ K) ∧
      C ≤ c (finrank K E) (finrank ℚ K) * ((discr K).natAbs : ℝ) ^ c (finrank K E) (finrank ℚ K)

end Arithmetic.CurveReduction.MatrixPosDefCondition_2
