module
public import P.VojtaSharpForm.JacobianHeightDescent.ArithmeticCondition
public import Mathlib.Algebra.DualNumber

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Arithmetic.V.EffectiveForm
open Fintype (card)

def polynomialInProof_39 {R : Type} [CommRing R] {n : ℕ} (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) : Polynomial R :=
  Polynomial.resultant (g.map Polynomial.C)
    (1 - Polynomial.C Polynomial.X * (∏ m : Fin n, Polynomial.hasseDeriv m g ^ e m).map Polynomial.C) n b

def IsDomainCardCondition : Prop := ∀ (R μ : Type) [CommRing R] [IsDomain R] [Fintype μ] (x y : μ → R), (∀ m, x m ≠ 0) →
  (∀ m, y m ≠ 0) → x ≠ y → ∃ (l : ℕ) (u : μ → ℕ), l ≤ (card μ).factorial + 1 ∧ (∀ m, u m < l) ∧ u ≠ 0 ∧
    ∀ T : Finset μ, ∏ m ∈ T, x m = ∏ m ∈ T, y m → l ∣ ∑ m ∈ T, u m

def GoodCardCondition : Prop := ∀ (α δ : Type) [Fintype α] [Nonempty α] (N : ℕ) (S : Finset δ) (good : δ → Finset α),
  S.card < 2 ^ N → (∀ d ∈ S, card α ≤ 2 * (good d).card) → ∃ 𝓕 : Finset α, 𝓕.card ≤ N ∧ ∀ d ∈ S, ∃ a ∈ 𝓕, a ∈ good d

def LogCardCondition_5 : Prop := ∀ (n : ℕ) (M : Finset (Fin n)), ∃ 𝓕 : Finset (Fin (2 * Nat.log 2 n + 3) → Finset (Fin n)),
  𝓕.card ≤ (n + 1) ^ 6 ∧ (∀ T ∈ 𝓕, ∀ j, T j ⊆ M) ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (x : Fin n → Fin n → R)
    (S : Finset (Fin n)), (∀ i ∈ S, ∀ m ∈ M, x i m ≠ 0) → ∃ T ∈ 𝓕, ∀ i ∈ S, ∀ k ∈ S,
      (∀ j, ∏ m ∈ T j, x i m = ∏ m ∈ T j, x k m) → ∀ m ∈ M, x i m = x k m

def CardCondition_37 : Prop := ∀ n c : ℕ, ∃ 𝒜 : Finset (Fin c → ℕ), 𝒜.card ≤ 2 ^ c * n ^ 4 ∧ (∀ a ∈ 𝒜, ∑ j, a j ≤ 2 * n) ∧
  ∀ ν a : Fin c → ℕ, ∏ j, ν j ≤ n → (∀ j, a j + 2 ≤ 2 * ν j) → a ∈ 𝒜

def OpenImmersionRestriction : Prop := ∀ (R ι : Type) [CommRing R] [IsDomain R] (c : ℕ) (S : Finset ι) (z : ι → Fin c → DualNumber R),
  S.Nonempty → ∃ i ∈ S, ∃ (ν : Fin c → ℕ) (P : MvPolynomial (Fin c) R), ∏ j, ν j ≤ S.card ∧
    (∀ a ∈ P.support, ∀ j, a j + 2 ≤ 2 * ν j) ∧ (MvPolynomial.aeval (z i) P).fst ≠ 0 ∧
      ∀ k ∈ S, (∀ j, (z k j).fst = (z i j).fst) ∨ MvPolynomial.aeval (z k) P = 0

def CharZeroDerivationCondition_5 : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω),
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ρ : O →+* R) (χ : Ω →*₀ R),
    (∀ y : O, ρ y = 0 ↔ O.valuation y < 1) ∧ ∀ y y', y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)

def PolynomialPolynomialCondition : Prop := (∀ (Ω : Type) [Field Ω] (n b : ℕ) (a : Ω) (x : Fin n → Ω) (e : Fin n → ℕ), a ≠ 0 →
    n * ∑ m, e m ≤ b → polynomialInProof_39 b (polynomialInProof_23 a x) e =
      Polynomial.C (a ^ b) * ∏ i, (1 - Polynomial.X * Polynomial.C (∏ m : Fin n, polynomialHasseDeriv a x m i ^ e m))) ∧
  (∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (n b : ℕ) (g : Polynomial R) (e : Fin n → ℕ),
    polynomialInProof_39 b (g.map φ) e = (polynomialInProof_39 b g e).map φ) ∧
  ∀ (γ : Type) (n b : ℕ) (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ), n ≤ b → ∑ m, e m ≤ b → NatDegreeBoundedDegreeCondition b g →
    (polynomialInProof_39 b g e).natDegree ≤ n ∧ ∀ k, Bounded (9 * b ^ 3) ((polynomialInProof_39 b g e).coeff k)

def CharZeroIsAlgClosedCondition_98 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (n : ℕ) (p : Fin n → Fin n → Ω),
  ∃ ℰ : Finset (Fin n → ℕ), ℰ.card ≤ (n + 1) ^ 17 ∧ (∀ e ∈ ℰ, ∑ m, e m ≤ 4 * n ^ 2) ∧
    ∀ (O : ValuationSubring Ω) (N : ℕ) (𝒲 : ValuationSubringNeZeroUnitGermData O N) (D : Derivation ℚ Ω Ω), n ≤ N →
      (∀ i k, p i = p k ∨ ∃ m, p i m ≠ p k m ∧ O.valuation (p i m) ≤ O.valuation (p i m - p k m)) →
      (∀ e ∈ ℰ, ∀ j, 𝒲.CondSuccCondition D ((∏ i, (1 - Polynomial.X * Polynomial.C (∏ m, p i m ^ e m))).coeff j)) →
        ∀ i m, 𝒲.CondSuccCondition D (p i m)

def CardConditionOpenImmersionCondition : Prop := IsDomainCardCondition → GoodCardCondition → LogCardCondition_5
def CardConditionOpenImmersionCondition_2 : Prop := CharZeroValuationSubringCondition_17 → CharZeroIsAlgClosedCondition_52 → LogCardCondition_5 → CardCondition_37 → OpenImmersionRestriction → CharZeroDerivationCondition_5 → CharZeroIsAlgClosedCondition_98
def ArithmeticCondition_292 : Prop := CharZeroValuationSubringCondition_17 → CharZeroValuationSubringCondition_18 → PolynomialPolynomialCondition → CharZeroIsAlgClosedCondition_98 → CharZeroValuationSubringCondition_29 → CharZeroIsAlgClosedCondition_85

end Arithmetic.V.SharpForm
