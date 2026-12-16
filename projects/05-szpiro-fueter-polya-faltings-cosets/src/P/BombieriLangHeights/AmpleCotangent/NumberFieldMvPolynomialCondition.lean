module
public import P.BombieriLangHeights.AmpleCotangent.CharZeroMvPolynomialCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open MvPolynomial _root_.Height

def MatrixMvPolynomialCondition_2 : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (r n : ℕ) (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F)
    (b : Fin (r + 1)), matrixCons_2 z y ≠ 0 → z b ≠ 0 →
    ∃ (G : Matrix (Fin n) (Fin n) F) (c : Fin n → F), (∀ j l, v (∑ k, G j k * y k l + c j * z l) ≤ 1) ∧
      v (z b) ≤ v G.det * ⨆ I, v (matrixCons_2 z y I)

def ConeSpaceCondition : Prop :=
  ∀ (F : Type) [Field F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (s : MvPolynomialPosHomogeneousTrueData ρ)
    (n N₀ a D : ℕ) (τ : Fin D → Fin n → ℤ), N₀ ≤ (s.m + 1) * a → ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ (v : AbsoluteValue F ℝ)
    (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F) (b b₀ : Fin (r + 1))
    (selImpl : Fin D → (Fin a → Fin s.N) × (Fin N₀ → Fin (r + 1) × Fin (r + 1))),
    (∀ j, Tangent ρ z (y j)) → z b ≠ 0 → (∀ l, v (z l) ≤ v (z b)) → (∀ j l, v (y j l) ≤ 1) →
      v (matrixInProof_326 τ fun k => mvPolynomialInProof_145 (mvPolynomialInProof_242 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).det *
          v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
        Λ * cardInProof_29 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D) ∧
      (IsNonarchimedean v →
        v (matrixInProof_326 τ fun k => mvPolynomialInProof_145 (mvPolynomialInProof_242 s z y b₀) (mvPolynomialInProof_84 z y) (selImpl k).1 (selImpl k).2).det *
            v (z b) ^ (((s.m + 1) * a - N₀) * D) ≤
          cardInProof_29 s v ^ (a * D) * v (z b₀) ^ ((s.M + s.m + 1) * a * D))

def MvPolynomialBoundedDegreeCondition_6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : AbsoluteValue F ℝ → ℝ), (∀ v, 1 ≤ c v) →
    (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => c v).Finite →
    ∃ C : ℝ, ∀ (α β γ δ : ℕ) (κ π : Type) [Fintype κ] [Fintype π] (u w : F) (Z : κ → F) (P : π → F), u ≠ 0 →
      w ≠ 0 → (∀ v, (v ∈ AdmissibleAbsValues.archAbsVal (K := F) ∨ v ∈ AdmissibleAbsValues.nonarchAbsVal (K := F)) →
        v u ^ α * (⨆ i, v (Z i)) ^ β ≤ c v * v w ^ γ * (⨆ i, v (P i)) ^ δ) →
      β * logHeight Z ≤ δ * logHeight P + C

def NumberFieldMvPolynomialCondition_123 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F)
    (s : MvPolynomialPosHomogeneousTrueData ρ), (∀ v, 1 ≤ cardInProof_29 s v) ∧
      (Function.mulSupport fun v : AdmissibleAbsValues.nonarchAbsVal (K := F) => cardInProof_29 s v).Finite

end Arithmetic.AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory
