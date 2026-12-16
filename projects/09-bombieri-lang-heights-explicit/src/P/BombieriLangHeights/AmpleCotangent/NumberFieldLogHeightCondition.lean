import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated
import P.BombieriLangHeights.AmpleCotangent.LogCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3

open MvPolynomial Module Height AmpleCotangent.HomogeneousSubmoduleIsHomogeneousTheory

open Classical in
def aevalInProof_2 {F τ : Type} [Field F] {Λ : Set τ} (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (b : τ) (a : Fin s.N) : MvPolynomial (Fin q) F :=
  aeval (Sum.elim (fun l => C (z l)) fun l => (if l ∈ Λ then C (z l)⁻¹ else 1) * ∑ j, C (y j l) * X j) (s.σ (a, b))

def AevalIsHomogeneousCondition : Prop :=
  ∀ (F τ : Type) [Field F] (Λ : Set τ) (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N), (aevalInProof_2 s z y b a).IsHomogeneous s.m

def CharZeroMvPolynomialCondition_44 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (G : Matrix (Fin q) (Fin q) F) (c : Fin q → F)
    (b : τ), s.MvPolynomialGlueEqnConditionTrueData ρ z → (∀ j, EqnCondition ρ z (y j)) →
    (∀ a, aevalInProof_2 s z (fun j => ∑ k, G j k • y k + c j • z) b a = subst G.transpose (aevalInProof_2 s z y b a)) ∧
      ∀ p, mvPolynomialInProof_84 z (fun j => ∑ k, G j k • y k + c j • z) p = subst G.transpose (mvPolynomialInProof_84 z y p)

def CharZeroMvPolynomialCondition_36 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F), s.MvPolynomialGlueEqnConditionTrueData ρ z → (∀ j, EqnCondition ρ z (y j)) →
    ∀ b b' a, C (z b') ^ (s.W + s.k) * aevalInProof_2 s z y b a = C (z b) ^ (s.W + s.k) * aevalInProof_2 s z y b' a

def CharZeroMvPolynomialCondition_45 : Prop :=
  ∀ (F ι τ : Type) [Field F] [CharZero F] [Fintype τ] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b : τ), s.MvPolynomialGlueEqnConditionTrueData ρ z →
    (∀ j, EqnCondition ρ z (y j)) → LinearIndependent F (Fin.cons z y : Fin (q + 1) → τ → F) → z b ≠ 0 →
    ∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (aevalInProof_2 s z y b a) = 0) → t = 0

open Classical in
def AbsoluteValueCardCondition : Prop :=
  ∀ (F : Type) [Field F] (v : AbsoluteValue F ℝ) (n : ℕ) (τ : Type) [Fintype τ] (Λ : Set τ) (s : MvPolynomialPosHomogeneousTrueData F Λ)
    (z : τ → F) (q : ℕ) (y : Fin q → τ → F) (b b' : τ) (a : Fin s.N), Fintype.card τ ≤ n → s.m ≤ n → s.W ≤ n →
    (∀ l, v (z l) ≤ v (z b)) → (∀ l ∈ Λ, z l ≠ 0) → (∀ j l, v (y j l) ≤ v (if l ∈ Λ then z l else z b)) →
    l1InProof v (aevalInProof_2 s z y b' a) ≤
        (2 * n + 1) ^ (2 * n) * q ^ s.m * (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W ∧
      (IsNonarchimedean v → supportCoeff_5 v (aevalInProof_2 s z y b' a) ≤
        (⨆ p : Σ i, (s.σ i).support, v ((s.σ p.1).coeff p.2)) * v (z b) ^ s.W)

open Classical in
def NumberFieldLogHeightCondition_16 : Prop :=
  ∀ (F τ : Type) [Field F] [NumberField F] [Fintype τ] (Λ : Set τ) (z : τ → F) (y : Fin 0 → τ → F),
    logHeight z ≤ logHeightMatrix Λ z y

end Arithmetic.TangentFormHeights.NumberFieldMvPolynomialCondition_3
