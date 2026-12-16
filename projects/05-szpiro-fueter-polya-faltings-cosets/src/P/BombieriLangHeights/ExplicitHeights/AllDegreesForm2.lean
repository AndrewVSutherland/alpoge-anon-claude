import P.BombieriLangHeights.ExplicitHeights.AllDegreesForm
import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc

namespace Arithmetic.FinSuccEquivTrueTheory
def hcoeffHnorm (q n : ℕ) : ℕ := (2 * n + 4) ^ 4 ^ (q + 1)
def maxCandidateOrder_2 (n : ℕ) : ℕ := hcoeffHnorm (2 * n + 1) (6 * n + 6) ^ 4
end Arithmetic.FinSuccEquivTrueTheory

noncomputable section
namespace Arithmetic.FinSuccEquivTrueTheory
open NumberField Height MvPolynomial Module TangentFormHeights

def AlgebraicClosureAevalCondition_2 {F ι τ : Type} [Field F] [Fintype τ] {Λ : Set τ} (s : MvPolynomialPosHomogeneousTrueData F Λ) (ρ : ι → MvPolynomial τ F) : Prop :=
  ∀ x y : τ → AlgebraicClosure F, x ≠ 0 → (∀ l ∈ Λ, x l ≠ 0) → (∀ i, aeval x (ρ i) = 0) → EqnCondition ρ x y →
    (∀ a b c, x c ^ (s.W + s.k) * s.valueImpl a b x y = x b ^ (s.W + s.k) * s.valueImpl a c x y) ∧
      ∀ a b (t : AlgebraicClosure F), s.valueImpl a b x (y + t • x) = s.valueImpl a b x y

def NumberFieldFinrankCondition_5 (rangeMemNonunits : Prop) (𝒟 : Set ℕ) (A : ℕ → ℕ) (B C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ) (ρ : ι → MvPolynomial τ F)
    (s : MvPolynomialPosHomogeneousTrueData F Λ) (z : τ → F), finrank ℚ F ∈ 𝒟 → rangeMemNonunits ∨ Λ = ∅ → Fintype.card ι ≤ n → Fintype.card τ ≤ n →
    (∀ i, ∃ δ ≤ n, (ρ i).IsHomogeneous δ) → s.m ≤ n → s.W ≤ n → s.k ≤ n → AlgebraicClosureAevalCondition_2 s ρ →
    (∀ l ∈ Λ, z l ≠ 0) → (∀ i, eval z (ρ i) = 0) → s.MvPolynomialGlueEqnConditionTrueData ρ z →
      (s.k / s.m - 1 / (n + 1) : ℝ) * logHeight z ≤ finitePlaceLog (fun _ => ()) Λ z +
        A n * (coeffHeightImpl ρ + finrank ℚ F) + B n (finrank ℚ F) * Real.log |(discr F : ℝ)| + C n (finrank ℚ F)

def UniformImpl : Prop := ∃ A C, NumberFieldFinrankCondition_5 True Set.univ A C C
def CosSinDistCondition : Prop := ∀ d, ∃ A C, NumberFieldFinrankCondition_5 True {d} A (fun _ _ => 1) C
def ComputableNumberFieldCondition : Prop := ∃ A C, Computable A ∧ Computable₂ C ∧ NumberFieldFinrankCondition_5 False Set.univ A C C
def AllDegreesFormImpl : Prop := ∃ (A B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), NumberFieldFinrankCondition_5 True Set.univ A (fun n _ => B n) C

def CharZeroMvPolynomialCondition_15 : Prop := ∀ (q n : ℕ) (ι F : Type) [Fintype ι] [Field F] [NumberField F]
  (f P : MvPolynomial (Fin (q + 1)) F) (ρ : ι → MvPolynomial (Fin (q + 1)) F) (H : ℝ),
  Fintype.card ι ≤ (n + 1) ^ (q + 1) → (finSuccEquiv F q f).Monic → f.totalDegree = (finSuccEquiv F q f).natDegree →
    f.totalDegree ≤ n → P.totalDegree ≤ n → (∀ i, (ρ i).totalDegree ≤ n) → (∀ α, AbcStatement.ht (f.coeff α) ≤ H) →
    (∀ i α, AbcStatement.ht ((ρ i).coeff α) ≤ H) →
    (∃ x : Fin (q + 1) → AlgebraicClosure F, aeval x f = 0 ∧ (∀ i, aeval x (ρ i) = 0) ∧ aeval x P ≠ 0) →
    ∃ (ρ' : Set (MvPolynomial (Fin q) F)) (P' : MvPolynomial (Fin q) F), P'.totalDegree ≤ 2 * n ^ 2 ∧
      (∀ g ∈ ρ', g.totalDegree ≤ 2 * n ^ 2 ∧ ∀ α, AbcStatement.ht (g.coeff α) ≤ (n + 2) ^ (2 * q + 8) * (H + 1)) ∧
      (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ', aeval x g = 0) ∧ aeval x P' ≠ 0) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra F L] (x : Fin q → L), (∀ g ∈ ρ', aeval x g = 0) → aeval x P' ≠ 0 →
        ∃ ξ : L, aeval (Fin.cons ξ x : Fin (q + 1) → L) f = 0 ∧ (∀ i, aeval (Fin.cons ξ x : Fin (q + 1) → L) (ρ i) = 0) ∧
          aeval (Fin.cons ξ x : Fin (q + 1) → L) P ≠ 0

def NumberFieldMvPolynomialCondition_135 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, AbcStatement.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (x : Fin q → L), finrank F L ≤ hcoeffHnorm q n ∧
      IntermediateField.adjoin F (Set.range x) = ⊤ ∧ (∀ i, AbcStatement.ht (x i) ≤ hcoeffHnorm q n * (H + 1)) ∧
      (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0
def ArithmeticCondition_626 : Prop := CharZeroMvPolynomialCondition_15 → NumberFieldMvPolynomialCondition_135

def NumberFieldMvPolynomialCondition_151 : Prop := ∀ (q n : ℕ) (F : Type) [Field F] [NumberField F] (ρ : Set (MvPolynomial (Fin q) F))
  (P : MvPolynomial (Fin q) F) (H : ℝ), 0 ≤ H → P.totalDegree ≤ n →
    (∀ g ∈ ρ, g.totalDegree ≤ n ∧ ∀ α, AbcStatement.ht (g.coeff α) ≤ H) →
    (∃ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) ∧ aeval x P ≠ 0) →
    ∃ φ : MvPolynomial (Fin q) F →ₗ[F] F, φ P ≠ 0 ∧
      (∀ α : Fin q →₀ ℕ, α.degree ≤ n → AbcStatement.ht (φ (monomial α 1)) ≤ (q + n + 1) * hcoeffHnorm q n ^ 3 * (H + 1)) ∧
      ∀ Q, (∀ x : Fin q → AlgebraicClosure F, (∀ g ∈ ρ, aeval x g = 0) → aeval x Q = 0) → φ Q = 0
def ArithmeticCondition_664 : Prop := NumberFieldMvPolynomialCondition_135 → NumberFieldMvPolynomialCondition_151

def NumberFieldMvPolynomialCondition_153 : Prop := ∀ (n : ℕ) (ι τ F : Type) [Fintype ι] [Fintype τ] [Field F] [NumberField F] (Λ : Set τ)
  (ρ : ι → MvPolynomial τ F) (s : MvPolynomialPosHomogeneousTrueData F Λ), Fintype.card τ ≤ n → (∀ i, (ρ i).totalDegree ≤ n) →
    s.m ≤ n → s.W ≤ n → s.k ≤ n → AlgebraicClosureAevalCondition_2 s ρ → ∃ s' : MvPolynomialPosHomogeneousTrueData F Λ, s'.m = s.m ∧ s'.W = s.W ∧ s'.k = s.k ∧
      AlgebraicClosureAevalCondition_2 s' ρ ∧ coeffHeightImpl s'.σ ≤ maxCandidateOrder_2 n * (coeffHeightImpl ρ + finrank ℚ F) ∧
      ∀ a, ∃ c : Fin s'.N → F, ∀ b, s.σ (a, b) = ∑ a', c a' • s'.σ (a', b)
def ArithmeticCondition_608 : Prop := NumberFieldMvPolynomialCondition_151 → NumberFieldMvPolynomialCondition_153

def CoreCondition_2 : Prop := NumberFieldMvPolynomialCondition_153 → ∀ rangeMemNonunits 𝒟 A B C, NumberFieldMvPolynomialCondition_20 rangeMemNonunits 𝒟 A B C →
  NumberFieldFinrankCondition_5 rangeMemNonunits 𝒟 (fun n => A n * (maxCandidateOrder_2 n + 1)) B C

end Arithmetic.FinSuccEquivTrueTheory
