import P.TranscendenceValuations.CartierOperators.PerfectFieldValuation
set_option autoImplicit false

namespace UniformBoundedness.ReductionModP
open IntermediateField Filter ValuationHeightToolkit Submodule Set
def CharZeroIntermediateFieldCondition_7 : Prop := ∀ (L σ : Type) [Field L] [CharZero L] [Fintype σ] [DecidableEq σ] (z : σ → L), (⊤ : IntermediateField ℚ L).FG →
  IsTranscendenceBasis ℚ z → (∃ D, frameInProof (k := ℚ) z D) ∧ ∀ z' D, frameInProof (k := ℚ) z' D → arithmeticEqMvPolynomial D z ≠ 0
def IsAlgClosedCharZeroCondition_3 : Prop := ∀ (E L σ : Type) [Field E] [subringPadicAlgCl E] [Field L] [IsAlgClosed L] [CharZero L] [Fintype σ] [DecidableEq σ] (ψ : E →+* L)
  (Z : σ → E) D₀ n D (y : Fin (n + 1) → L), frameInProof (k := ℚ) Z D₀ → DerivationIsTranscendenceBasisDual ℚ D y → (∀ i, y i ∈ ψ.fieldRange) → ∃ j : E, j ≠ 0 ∧
    ∀ O u, OverValuationCondition_3 ℚ O u → aevalInProof_3 D u ≠ 0 ∧ ∃ u' i D', frameInProof (k := ℚ) u' D' ∧ Dv (O.comap ψ) u' i ∧
      O.valuation (ψ j) ≤ O.valuation (ψ (arithmeticEqMvPolynomial D' Z * u' i) * aevalInProof_3 D u)
def ValuationSubringVolumeCondition : Prop := ∀ (Ω R ι ι' : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype ι'] (x : ι → R) (X : ι' → R) (s : ℕ), 0 < s →
  (∀ O, Over Ω O → valueGroupInProof O x ^ s ≤ valueGroupInProof O X) → (∀ j, X j ∈ span Ω (range x) ^ s) →
    ∀ᶠ c in atTop, span Ω (range x) ^ (s + c) ≤ span Ω (range X) * span Ω (range x) ^ c
def CharZeroFiniteDimensionalCondition_2 : Prop := ∀ (Ω Y R : Type) [Field Ω] [CharZero Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [IsScalarTower Ω Y R]
  [FiniteDimensional Y R] κ (y : Fin κ → Y) (g : R) (j : ℕ), AlgebraicIndependent Ω y → adjoin Ω (range y) = ⊤ →
  (∀ O : ValuationSubring R, Over Ω O → O.valuation g ≤ max 1 (valueGroupInProof O (algebraMap Y R ∘ y)) ^ j) →
    Algebra.trace Y R g ∈ span Ω (insert 1 (range y)) ^ j
end UniformBoundedness.ReductionModP
