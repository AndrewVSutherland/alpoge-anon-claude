module
public import P.EffectiveVojtaInequality.IteratedDerivatives.Lift
public import P.EffectiveVojtaInequality.IteratedDerivatives.DualConditionCondition
public import P.ArithmeticVariants.ParameterDependence.ArgCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AdditivePointCondition_2
open Module MvPolynomial Filter Height Real
open Arithmetic.V (PointImpl)
open Arithmetic.V.UltrafilterLogDerivatives (UltrafilterNumberFieldFieldCharData elimPadicNorm UltrafilterNumberFieldCondition)

abbrev PlaceImpl : Type := Option Nat.Primes

def lamInProof (y : PlaceImpl → ℝ) (C : ℝ) : Prop := (Function.support y).Finite ∧ ∑ᶠ w, |y w| ≤ C ∧
  ∑ᶠ (q : Nat.Primes) (_ : y (some q) ≠ 0), log (q : ℕ) ≤ C
def logHeightMatrix {r t : ℕ} (y : Fin t → PlaceImpl → ℝ) (B : Fin r → Fin t → ℚ) : ℝ := ∑ᶠ w, log (⨆ s : Fin r ↪ Fin t,
  elimPadicNorm w (Matrix.of fun a e => B a (s e)).det * exp (-∑ e, y (s e) w))
def supportCoeff_7 {t : ℕ} (y : Fin t → PlaceImpl → ℝ) (w : PlaceImpl) (Λ : MvPolynomial (Fin t) ℚ) : ℝ :=
  ⨆ m : Λ.support, elimPadicNorm w (Λ.coeff m) * exp (∑ b, m.1 b * y b w)
def MvPolynomialIsHomogeneousCondition_10 {t : ℕ} (y : Fin t → PlaceImpl → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (T : ℕ) (H e : ℝ) : Prop :=
  ∀ T' ≤ T, ∀ Λ : Finset (Fin t) → MvPolynomial (Fin t) ℚ,
    (∀ s, (Λ s).IsHomogeneous T' ∧ (∀ m, logHeight₁ ((Λ s).coeff m) ≤ H) ∧ ∀ u ∈ Ω, eval u (Λ s) = eval u (Λ ∅)) →
    (∃ u ∈ E, eval u (Λ ∅) ≠ 0) → ∀ σ : PlaceImpl → Finset (Fin t), -(T' * e) ≤ ∑ᶠ w, log (supportCoeff_7 y w (Λ (σ w)))
def LinearIndependentSubmoduleCondition_2 {t : ℕ} (y : Fin t → PlaceImpl → ℝ) (E Ω : Submodule ℚ (Fin t → ℚ)) (e : ℝ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Fin t → ℚ), LinearIndependent ℚ B ∧ E ≤ Submodule.span ℚ (Set.range B) ∧
    (∀ a, B a ∈ Ω) ∧ logHeightMatrix y B ≤ e
def PlaceSubmoduleCondition : Prop := ∀ (t : ℕ) (C : ℝ), ∀ δ > (0 : ℝ), ∃ (T : ℕ) (H J₀ : ℝ), ∀ J ≥ J₀, ∀ ε ≥ (0 : ℝ),
  ∀ (y : Fin t → PlaceImpl → ℝ) (E : Submodule ℚ (Fin t → ℚ)) (G : Set (Fin t → ℚ)),
    (∀ b, lamInProof (y b) (C * J) ∧ ∑ᶠ w, y b w ≤ ε * J) → (∀ u ∈ G, ∀ b, logHeight₁ (u b) ≤ C * J) →
    E ≤ Submodule.span ℚ G → MvPolynomialIsHomogeneousCondition_10 y E (Submodule.span ℚ G) T (H * J) (ε * J) →
      LinearIndependentSubmoduleCondition_2 y E (Submodule.span ℚ G) ((δ + 3 * t ^ 2 * ε) * J)

structure UltrafilterTendstoAtTopRepData : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : UltrafilterNumberFieldFieldCharData U J fun _ => ℚ

def UltrafilterTendstoAtTopRepData.SubalgebraCondition (𝒮 : UltrafilterTendstoAtTopRepData) {M : ℕ} (P : ℕ → Set (Fin (M + 1) → ℚ)) (x : Fin (M + 1) → 𝒮.𝔸.L) : Prop :=
  ∀ᶠ i in 𝒮.U, (fun a => 𝒮.𝔸.val i (x a)) ∈ P i

def UltrafilterTendstoAtTopRepData.supportIdentity_2 (𝒮 : UltrafilterTendstoAtTopRepData) {γ : Type} [Fintype γ] (g : γ → 𝒮.𝔸.L) (V : Finset (γ → ℚ)) (i : ℕ) (w : PlaceImpl) : ℝ :=
  ⨆ η : V, ∑ a, (η.1 a : ℝ) * log (elimPadicNorm w (𝒮.𝔸.val i (g a)))

def PrimeMvPolynomialCondition_69 : Prop := ∀ (𝒮 : UltrafilterTendstoAtTopRepData) (γ φ : Type) [Fintype γ] [Fintype φ] (g : γ → 𝒮.𝔸.L)
  (V : φ → Finset (γ → ℚ)) (C : ℕ), (∀ a, g a ≠ 0) →
  (∀ p : ℕ, p.Prime → C < p → ∃ (m : ℕ) (A : Fin m → MvPolynomial γ ℤ) (R : Fin m → φ → MvPolynomial γ ℤ),
    (∀ j, (A j).totalDegree ≤ C * p) ∧
    (∀ j c, ∀ ν ∈ (R j c).support, ∃ η ∈ convexHull ℚ (V c : Set (γ → ℚ)), ∀ a, |(ν a : ℚ) - p * η a| ≤ C) ∧
    ∀ (S : Type) [Field S] [IsAlgClosed S] [CharP S p] (z : PointImpl 𝒮.𝔸.L S), (∀ a, g a ∈ z.A ∧ (g a)⁻¹ ∈ z.A) →
      ∀ c, (∀ j c', aeval (fun a => z.val (g a)) (R j c - R j c') = 0) ∧
        aeval (fun a => z.val (g a)) (∑ j, A j * R j c) = 1) →
  ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ σ : PlaceImpl → φ,
    -(ε * 𝒮.J i) ≤ ∑ᶠ w, 𝒮.supportIdentity_2 g (V (σ w)) i w

structure System extends UltrafilterTendstoAtTopRepData where
  M : ℕ
  q : ℕ
  β : ℕ
  P : ℕ → ℕ → Set (Fin (M + 1) → ℚ)
  f : Fin (M + 1) → MvPolynomial (Fin (M + 1)) 𝔸.L
  I : Ideal (MvPolynomial (Fin (M + 1)) 𝔸.L)
  pos : 1 ≤ M
  two_le : 2 ≤ q
  cone : ∀ j i, ∀ y ∈ P j i, y ≠ 0 ∧ logHeight y ≤ J i ∧ ∀ c : ℚ, c ≠ 0 → c • y ∈ P j i
  anti : ∀ j i, P (j + 1) i ⊆ P j i
  homogeneous : ∀ l, (f l).IsHomogeneous q
  intermediateFieldAlgebraicNumbers : ∀ j x, toUltrafilterTendstoAtTopRepData.SubalgebraCondition (P (j + 1)) x → toUltrafilterTendstoAtTopRepData.SubalgebraCondition (P j) (lift f x)
  dense : ∀ j g, g ∈ I ↔ ∀ x, toUltrafilterTendstoAtTopRepData.SubalgebraCondition (P j) x → eval x g = 0
  prime : I.IsPrime
  normal : IsIntegrallyClosed (MvPolynomial (Fin (M + 1)) 𝔸.L ⧸ I)
  genInProof : ∀ g ∈ I, g.IsHomogeneous 1 → g = 0
  adjoinEqTop_2 : ∀ a, X a ^ β ∈ I ⊔ Ideal.span (Set.range f)

namespace System
variable (𝒯 : System)
abbrev MvPolynomialCarrier : Type := Fin (𝒯.M + 1) → 𝒯.𝔸.L
abbrev Poly : Type := MvPolynomial (Fin (𝒯.M + 1)) 𝒯.𝔸.L
def FilterCondition (S : Set 𝒯.𝔸.L) (x : 𝒯.MvPolynomialCarrier) : Prop := (∀ j, 𝒯.toUltrafilterTendstoAtTopRepData.SubalgebraCondition (𝒯.P j) x) ∧
  (∀ ε > (0 : ℝ), ∀ᶠ i in 𝒯.U, ∑ᶠ q : Nat.Primes, |log (⨆ a, elimPadicNorm (some q) (𝒯.𝔸.val i (x a)))| ≤ ε * 𝒯.J i) ∧
  ∀ g : 𝒯.Poly, (∀ m, g.coeff m ∈ Subfield.closure S) → eval x g = 0 → g ∈ 𝒯.I
def FilterConditionMatrixCondition (S : Set 𝒯.𝔸.L) (x : ℕ → 𝒯.MvPolynomialCarrier) : Prop := ∀ b, 𝒯.FilterCondition (S ∪ {y | ∃ b' < b, ∃ a, y = x b' a}) (x b)
def mLeLog (x : ℕ → 𝒯.MvPolynomialCarrier) (s : Fin (𝒯.M + 1) → ℕ) : 𝒯.𝔸.L := (Matrix.of fun a e => x (s a) e).det
def finrankEqLogHeight (i : ℕ) (Δ : 𝒯.Poly) (k : ℕ) (x : ℕ → 𝒯.MvPolynomialCarrier) (t : ℕ) : Submodule ℚ (Fin t → ℚ) := Submodule.span ℚ
  {u | ∃ m : Fin (𝒯.M + 1) →₀ ℕ, m.degree = k ∧ u = fun b : Fin t => 𝒯.𝔸.val i (eval (x b) (Δ * monomial m 1))}
def PolyIsHomogeneousCondition (Q : ∀ t : ℕ, (ℕ → Fin t → PlaceImpl → ℝ) → (ℕ → Submodule ℚ (Fin t → ℚ)) →
    (ℕ → Submodule ℚ (Fin t → ℚ)) → ℝ → Prop) : Prop :=
  ∃ (Δ : 𝒯.Poly) (c : ℕ) (S : Set 𝒯.𝔸.L), Δ.IsHomogeneous c ∧ Δ ∉ 𝒯.I ∧ S.Countable ∧ ∀ x, 𝒯.FilterConditionMatrixCondition S x →
    ∃ C : ℕ → ℝ, ∀ ε > (0 : ℝ), ∃ v g : ℕ → ℕ → PlaceImpl → ℝ,
      (∀ b, ∀ᶠ i in 𝒯.U, lamInProof (v i b) (C b * 𝒯.J i) ∧ lamInProof (g i b) (C b * 𝒯.J i) ∧
        ∑ᶠ w, v i b w ≤ ε * 𝒯.J i ∧ ∑ᶠ w, g i b w ≤ ε * 𝒯.J i) ∧
      ∀ t k : ℕ, Q t (fun i b w => v i b w + k * g i b w) (fun i => 𝒯.finrankEqLogHeight i Δ k x t)
        (fun i => 𝒯.finrankEqLogHeight i 1 (k + c) x t) ((k + 1) * ε)
end System

def CharZeroIsAlgClosedCondition_21 : Prop := ∀ (𝒯 : System) (S : Set 𝒯.𝔸.L), S.Countable →
  (∀ P' : ℕ → Set (Fin (𝒯.M + 1) → ℚ), (∀ i, ∀ y ∈ P' i, ∀ c : ℚ, c ≠ 0 → c • y ∈ P' i) →
    (∀ j g, (∀ x, 𝒯.toUltrafilterTendstoAtTopRepData.SubalgebraCondition (fun i => 𝒯.P j i ∩ P' i) x → eval x g = 0) → g ∈ 𝒯.I) →
      ∃ x, 𝒯.FilterCondition S x ∧ 𝒯.toUltrafilterTendstoAtTopRepData.SubalgebraCondition P' x) ∧
  ∀ x, 𝒯.FilterCondition (S ∪ {y | ∃ l m, y = (𝒯.f l).coeff m}) x → ∃ c : 𝒯.𝔸.L, 𝒯.FilterCondition S (c • lift 𝒯.f x)
def FilterCondition_2 : Prop := ∀ 𝒯 : System, 𝒯.PolyIsHomogeneousCondition fun _ y E Ω e => ∀ (T : ℕ) (H : ℝ), ∀ᶠ i in 𝒯.U,
  MvPolynomialIsHomogeneousCondition_10 (y i) (E i) (Ω i) T (H * 𝒯.J i) (e * 𝒯.J i)
def valuationPrimes : Prop := ∀ 𝒯 : System, 𝒯.PolyIsHomogeneousCondition fun t y E Ω e => ∀ᶠ i in 𝒯.U,
  LinearIndependentSubmoduleCondition_2 (y i) (E i) (Ω i) ((1 + 3 * t ^ 2) * e * 𝒯.J i)
def CoeffFrameCondition : Prop := ∀ 𝒯 : System, ∃ S : Set 𝒯.𝔸.L, S.Countable ∧ ∀ x, 𝒯.FilterConditionMatrixCondition S x →
  ∀ s₁ s₂ s₃ s₄ : Fin (𝒯.M + 1) → ℕ,
    Finset.univ.val.map s₁ + Finset.univ.val.map s₂ = Finset.univ.val.map s₃ + Finset.univ.val.map s₄ →
      𝒯.𝔸.CharZeroCondition (𝒯.mLeLog x s₁ * 𝒯.mLeLog x s₂ / (𝒯.mLeLog x s₃ * 𝒯.mLeLog x s₄))

def ArithmeticFilterConditionCondition : Prop := (Arithmetic.V.IdealMvPolynomialCondition_21 fun _ => True) → PrimeMvPolynomialCondition_69
def FilterConditionValuationPrimes : Prop := PlaceSubmoduleCondition → FilterCondition_2 → valuationPrimes
def FilterConditionFreeRingCondition : Prop := valuationPrimes → CoeffFrameCondition
def DepConditionLiouvilleCondition : Prop := UltrafilterNumberFieldCondition → CharZeroIsAlgClosedCondition_21 → CoeffFrameCondition → NumberFieldFinrankCondition_265 1

end Arithmetic.AdditivePointCondition_2
