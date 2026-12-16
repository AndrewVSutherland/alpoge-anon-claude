import P.BombieriLangHeights.AmpleCotangent.NumberFieldLogHeightCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module Height AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

def CharZeroMvPolynomialCondition_40 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (v : AbsoluteValue F ℝ) (n : ℕ) (Λ : Set τ)
    (ρ : ι → MvPolynomial τ F) (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b₀ : τ) (a N₀ : ℕ)
    (selImpl : ArithmeticCarrier_6 q (N₀ + a * s.m) → (Fin a → Fin s.N) × (Fin N₀ → τ × τ)), 0 < q → Fintype.card τ ≤ n →
    s.m ≤ n → s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvPolynomialGlueEqnConditionTrueData ρ z → (∀ j, EqnCondition ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b₀ ≠ 0 →
    let Δ := (matrixInProof_217 fun k => mvPolynomialInProof_145 (aevalInProof_2 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).det
    let R := Fintype.card (ArithmeticCarrier_6 q (N₀ + a * s.m))
    let N := N₀ + a * s.m
    let S := ⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)
    let M := ⨆ p : (Fin (q + 1) → τ) × (Fin (q + 1) → τ), v (matrixInProof_80 Λ z (Fin.cons z y) p.1 p.2)
    let Z := ⨆ l, v (z l)
    v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        ((((2 * n + 1) ^ (2 * n) * q ^ s.m) ^ (q * a * R) * (2 * q) ^ (q * N₀ * R) : ℕ) : ℝ) *
          v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R) ∧
      (IsNonarchimedean v → v Δ ^ q * Z ^ (q * a * R * s.k + N * R * (q + 1)) ≤
        v (z b₀) ^ (q * a * R * (s.W + s.k)) * S ^ (q * a * R) * M ^ (N * R) * Z ^ (2 * q * N₀ * R))

def NumberFieldMvPolynomialCondition_157 : Prop :=
  ∀ (F ι τ : Type) [Field F] [NumberField F] [Fintype τ] (n : ℕ) (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), 0 < q → Fintype.card τ ≤ n → s.m ≤ n →
    s.W ≤ n → (∀ l ∈ Λ, z l ≠ 0) → s.MvPolynomialGlueEqnConditionTrueData ρ z → (∀ j, EqnCondition ρ z (y j)) →
    LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) →
    ∃ N₀ : ℕ, ∀ a : ℕ, 0 < a →
      ((q + 1 : ℝ) + q * ((a * s.k : ℝ) - 2 * N₀) / (N₀ + a * s.m)) * logHeight z ≤ logHeightMatrix Λ z y +
        q * a / (N₀ + a * s.m) * (coeffHeightImpl s.σ + finrank ℚ F * Real.log ((2 * n + 1) ^ (2 * n) * q ^ s.m)) +
        q * N₀ / (N₀ + a * s.m) * (finrank ℚ F * Real.log (2 * q))

def ArithmeticCondition_530 : Prop :=
  MvPolynomialIsHomogeneousCondition_57 → AevalIsHomogeneousCondition → CharZeroMvPolynomialCondition_45 → MvPolynomialIsHomogeneousCondition_42 → MvPolynomialIsHomogeneousCondition_40 → MvPolynomialIsHomogeneousCondition_46 → CharZeroMvPolynomialCondition_40 →
    NumberFieldFinitePlaceCondition_3 → NumberFieldMvPolynomialCondition_157

def LogConditionCondition_10 : Prop := NumberFieldLogHeightCondition_16 → NumberFieldMvPolynomialCondition_157 → ContinuousDifferentiableAtCondition → LogCondition_10 → TangentFormHeights.NumberFieldMvPolynomialCondition_3

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
