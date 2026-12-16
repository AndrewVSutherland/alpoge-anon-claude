module
public import P.BombieriLangHeights.AmpleCotangent.NumberFieldMvPolynomialCondition
public import P.BombieriLangHeights.AmpleCotangent.ArithmeticAmpleCotangentCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial

def MvPolynomialDegCondition : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j, Tangent ρ z (y j)) →
    ∀ j, Tangent ρ z (∑ k, G j k • y k + c j • z)

def CharZeroMvPolynomialCondition_75 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (g : MvPolynomial (Fin (r + 1)) F) (s : MvPolynomialPosHomogeneousTrueData ρ), s.TangentAevalCondition g → ∀ n : ℕ, 0 < n →
    ∃ (N₀ D : ℕ) (τ : Fin D → Fin n → ℤ), 0 < D ∧ MvPolynomialIsHomogeneousCondition_52 F τ (N₀ + (2 * N₀ + 1) * s.m) ∧
      ∀ (b : Fin (r + 1)) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F), (∀ j, Tangent ρ z (y j)) →
        eval z g ≠ 0 → z b ≠ 0 → matrixCons_2 z y ≠ 0 →
        ∃ selImpl : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1)),
          (matrixInProof_326 τ fun k => mvPolynomialInProof_145 (mvPolynomialInProof_242 s z y b) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).det ≠ 0

def ArithmeticAmpleCotangentCondition_3 : Prop :=
  MvPolynomialMvPolynomialCondition_11 → NumberFieldFinrankCondition_33 → MvPolynomialMvPolynomialCondition_6 → MvPolynomialIsHomogeneousCondition_56 → MvPolynomialIsHomogeneousCondition_40 → CharZeroCondition_13 → MvPolynomialIsHomogeneousCondition_64 →
    CharZeroMvPolynomialCondition_75

def CharZeroMvPolynomialCondition_40 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ),
    (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ (s : MvPolynomialPosHomogeneousTrueData ρ) (n N₀ D : ℕ) (τ : Fin D → Fin n → ℤ),
    MvPolynomialIsHomogeneousCondition_52 F τ (N₀ + (2 * N₀ + 1) * s.m) → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ) (z : Fin (r + 1) → F)
    (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (selImpl : Fin D → (Fin (2 * N₀ + 1) → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, Tangent ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → matrixCons_2 z y ≠ 0 →
      v (matrixInProof_326 τ fun k => mvPolynomialInProof_145 (mvPolynomialInProof_242 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).det ^ n *
          v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
        (Λ * cardInProof_29 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
          (⨆ I, v (matrixCons_2 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D) ∧
      (IsNonarchimedean v →
        v (matrixInProof_326 τ fun k => mvPolynomialInProof_145 (mvPolynomialInProof_242 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).det ^ n *
            v (z b) ^ (n * ((N₀ + (2 * N₀ + 1) * s.m + 1) * D) + (N₀ + (2 * N₀ + 1) * s.m) * D) ≤
          (cardInProof_29 s v ^ ((2 * N₀ + 1) * D)) ^ n * v (z b₀) ^ (n * ((s.M + s.m + 1) * (2 * N₀ + 1) * D)) *
            (⨆ I, v (matrixCons_2 z y I)) ^ ((N₀ + (2 * N₀ + 1) * s.m) * D))

def ArithmeticAmpleCotangentCondition : Prop :=
  MatrixMvPolynomialCondition_2 → MvPolynomialDegCondition → CharZeroMvPolynomialCondition_58 → MvPolynomialMvPolynomialCondition_6 → MvPolynomialIsHomogeneousCondition_56 → FinrankHomogeneousSubmoduleCondition_2 → MatrixHomogeneousSubmoduleCondition →
    ConeSpaceCondition → CharZeroMvPolynomialCondition_40

def AbcStatementPairConditionCondition : Prop :=
  CharZeroMvPolynomialCondition_75 → CharZeroMvPolynomialCondition_40 → MvPolynomialBoundedDegreeCondition_6 → NumberFieldMvPolynomialCondition_123 → NumberFieldTangentCondition

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
