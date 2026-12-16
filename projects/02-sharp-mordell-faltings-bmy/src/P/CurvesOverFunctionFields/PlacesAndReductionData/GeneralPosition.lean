import P.CurvesOverFunctionFields.PlacesAndReductionData.Size
import P.CurvesOverFunctionFields.PlacesAndReductionData.BoundedDegree

noncomputable section

namespace Arithmetic.ModuliHeights.HeightDuality

open FunctionFieldCurves IntermediateField Module
open scoped NNReal

def isAlgClosedIsLocalRing {ι M : Type} [Field M] (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) : ℝ :=
  Real.log (size (fun i => v (a i)) s)

section
variable (F : Type) {M : Type} [Field F] [Field M] [Algebra F M]

def SourceContDiffAtCondition (v : Valuation M ℝ≥0) : Prop := ∀ c, c ≠ 0 → v (algebraMap F M c) = 1

def ValuationMvPolynomialCondition (φ : Valuation M ℝ≥0 → ℝ) : Set M := {f | ∀ v, SourceContDiffAtCondition F v → (v f : ℝ) ≤ Real.exp (φ v)}

def EffectiveFormImpl : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ f, f ≠ 0 ∧ f ∈ ValuationMvPolynomialCondition F φ}

def SrcCompatAevalIffTgtData (S : Set M) (d : ℕ) : Prop := ∃ f : Fin d → M, (∀ i, f i ∈ S) ∧ LinearIndependent F f

def IdealIsPrimeCondition (S : Set M) (d : ℕ) : Prop := ∀ e, SrcCompatAevalIffTgtData F S e → e ≤ d

def AtTopDimCondition (A : Finset M) : Prop := Algebra.IsAlgebraic (adjoin F (A : Set M)) M

def Cone : Set (Valuation M ℝ≥0 → ℝ) := {φ | ∃ A, AtTopDimCondition F A ∧ isAlgClosedIsLocalRing id A = φ}

structure snocLast {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  fin : FiniteDimensional (adjoin F (Set.range x)) M

structure GeneralPositionImpl {σ : Type} (x : σ → M) : Prop where
  free : AlgebraicIndependent F x
  top : adjoin F (Set.range x) = ⊤

def AlgebraMapCondition_22 (η : Finset M → ℝ) : Prop := ∃ (L Ω : Type) (_ : Field L) (_ : Field Ω) (_ : Algebra L Ω) (t : Ω)
  (i : M →+* Ω), ElimInrCondition L t ∧ (∀ c, ∃ l, i (algebraMap F M c) = algebraMap L Ω l) ∧ η = ht L t i

def asIdealEqP {σ : Type} (x : σ → M) : ℕ := finrank (adjoin F (Set.range x)) M

def MvPolynomialIsHomogeneousCondition_26 (m : ℕ) (X : Finset M) : Prop := ∀ φ d, SrcCompatAevalIffTgtData F (ValuationMvPolynomialCondition F φ) d → ∀ p₀ : ℕ, ∃ p ≥ p₀,
  SrcCompatAevalIffTgtData F (ValuationMvPolynomialCondition F (p • (φ + isAlgClosedIsLocalRing id X))) (d * p ^ m)

structure SubmoduleBddAboveCondition {r : ℕ} (I : (Fin (r + 1) → Finset M) → ℕ) : Prop where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, AtTopDimCondition F (A j)) → 0 < I A
  aevalEqAlgebraMap : ∀ A : Fin r → Finset M, (∀ j, AtTopDimCondition F (A j)) → ∃ (η : Finset M → ℝ) (γ : ℝ), AlgebraMapCondition_22 F η ∧ 0 < γ ∧
    ∀ B, AtTopDimCondition F B → (I (Fin.cons B A) : ℝ) = γ * η B
  upper : ∀ A, AtTopDimCondition F A → ∀ n : ℕ, IdealIsPrimeCondition F (ValuationMvPolynomialCondition F (n • isAlgClosedIsLocalRing id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))
  cut : ∀ A B, AtTopDimCondition F A → AtTopDimCondition F B → ∀ (n : ℕ) φ d, φ ≤ n • isAlgClosedIsLocalRing id A → IdealIsPrimeCondition F (ValuationMvPolynomialCondition F (φ - isAlgClosedIsLocalRing id B)) d →
    IdealIsPrimeCondition F (ValuationMvPolynomialCondition F φ) (d + I (Fin.cons B fun _ => A) * (n + r).choose r)
  low : ∀ A, AtTopDimCondition F A → ∃ c : ℕ, ∀ n : ℕ,
    SrcCompatAevalIffTgtData F (ValuationMvPolynomialCondition F ((n + c) • isAlgClosedIsLocalRing id A)) (I (fun _ => A) * (n + (r + 1)).choose (r + 1))

end

def mvPolynomialEqAeval {ι M E : Type} [Field M] [Field E] [Algebra M E] {m : ℕ} (W : Fin m × ι → E) (a : ι → M)
    (A : Fin m → Finset ι) : Fin m × ι ⊕ Fin m → E :=
  Sum.elim W fun j => ∑ i ∈ A j, W (j, i) * algebraMap M E (a i)

def ArithmeticCondition_410 (p : ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E]
    [IsScalarTower F M E], Prop) : Prop :=
  ∀ (F M E : Type) [Field F] [Field M] [Field E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E],
    p F M E

section
variable {G : Type} [AddCommGroup G] (C SubringUnivCondition : Set G)

structure IsOpenIsOpenConnConnData : Prop where
  coeffIdentity : ∀ A ∈ C, ∀ B ∈ C, A + B ∈ C
  sub : C ⊆ SubringUnivCondition
  zero : 0 ∈ SubringUnivCondition
  hAddMembership : ∀ A ∈ SubringUnivCondition, ∀ B ∈ SubringUnivCondition, A + B ∈ SubringUnivCondition

structure Inter {r : ℕ} (I : (Fin (r + 1) → G) → ℝ) : Prop extends IsOpenIsOpenConnConnData C SubringUnivCondition where
  symm : ∀ (σ : Equiv.Perm (Fin (r + 1))) A, I (A ∘ σ) = I A
  pos : ∀ A, (∀ j, A j ∈ C) → 0 < I A
  add : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C,
    I (Fin.cons (B + B') A) = I (Fin.cons B A) + I (Fin.cons B' A)
  mono : ∀ A : Fin r → G, (∀ j, A j ∈ C) → ∀ B ∈ C, ∀ B' ∈ C, B' - B ∈ SubringUnivCondition → I (Fin.cons B A) ≤ I (Fin.cons B' A)

structure UpdateMonoUpperData {m : ℕ} (I : (Fin m → G) → ℝ) : Prop where
  add : ∀ A, (∀ j, A j ∈ C) → ∀ j, ∀ B ∈ C, ∀ B' ∈ C,
    I (Function.update A j (B + B')) = I (Function.update A j B) + I (Function.update A j B')
  mono : ∀ A A', (∀ j, A j ∈ C) → (∀ j, A' j ∈ C) → (∀ j, A' j - A j ∈ SubringUnivCondition) → I A ≤ I A'
  hom : ∀ A, (∀ j, A j ∈ C) → ∀ a : Fin m → ℕ, (∀ j, 0 < a j) → I (fun j => a j • A j) = (∏ j, (a j : ℝ)) * I A

structure Pair (r : ℕ) (l : G → G → ℝ) : Prop extends IsOpenIsOpenConnConnData C SubringUnivCondition where
  pos : ∀ A ∈ C, ∀ B ∈ C, 0 < l A B
  add : ∀ A ∈ C, ∀ B ∈ C, ∀ B' ∈ C, l A (B + B') = l A B + l A B'
  mono : ∀ A ∈ C, ∀ A' ∈ C, ∀ B ∈ C, ∀ B' ∈ C, A' - A ∈ SubringUnivCondition → B' - B ∈ SubringUnivCondition → l A B ≤ l A' B'
  hom : ∀ A ∈ C, ∀ B ∈ C, ∀ a b : ℕ, 0 < a → 0 < b → l (a • A) (b • B) = a ^ r * b * l A B
  lower : ∀ A ∈ C, ∀ B ∈ C, l A A + (r + 1) * l A B ≤ l (A + B) (A + B)
  upper : ∀ A ∈ C, ∀ B ∈ C, ∀ Q ∈ C, ∀ N ∈ C, ∀ a : ℕ, a • Q - A ∈ SubringUnivCondition → Q - B ∈ SubringUnivCondition →
    (a + 1) * (l (A + B) N - l A N) ≤ r * (a + 1) ^ r * l Q N

structure PairMemDomUpperData (r : ℕ) (l : G → G → ℝ) (X : G) : Prop extends Pair C SubringUnivCondition r l where
  mem : X ∈ C
  dom : ∀ A ∈ C, ∀ B ∈ C, ∃ c : ℕ, c • A - B ∈ SubringUnivCondition
  integralIdentity : ∀ A ∈ C, ∀ B ∈ C, ∀ θ : ℝ, 0 ≤ θ → θ < l A A - (r + 1) * l A B → ∀ n₀ : ℕ, ∃ n ≥ n₀, n • (A - B) ∈ SubringUnivCondition ∧
    ∃ A' ∈ C, n • (A - B) + X - A' ∈ SubringUnivCondition ∧ θ * n ^ (r + 1) ≤ l A' A'

end

end Arithmetic.ModuliHeights.HeightDuality
