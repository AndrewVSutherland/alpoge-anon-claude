module
public import P.DiophantineApplications.PolynomialValueRadicals.QualitativeNaturalAbcCondition

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

def IsPowerFree (k : ℕ) (m : ℤ) : Prop := m ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ k ∣ m

section addNatInProof

variable {n : ℕ}

def mvRootCountMod (F : MvPolynomial (Fin n) ℤ) (q : ℕ) : ℕ :=
  #{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (q : ℤ) - 1) | (q : ℤ) ∣ MvPolynomial.eval x F}

def powerFreeLocalFactor (F : MvPolynomial (Fin n) ℤ) (k p : ℕ) : ℝ :=
  1 - (mvRootCountMod F (p ^ k) : ℝ) / (p : ℝ) ^ (k * n)

def powerFreePartialProduct (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) : ℝ :=
  ∏ p ∈ (range (z + 1)).filter Nat.Prime, powerFreeLocalFactor F k p

def mvPowerFreeDensity (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, powerFreePartialProduct F k z

open scoped Classical in
def mvPowerFreeCount (F : MvPolynomial (Fin n) ℤ) (k : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | IsPowerFree k (MvPolynomial.eval x F)}

open scoped Classical in
def iccFilter (F : MvPolynomial (Fin n) ℤ) (z : ℕ) (a b : Fin n → ℤ) : ℕ :=
  #{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F}

def IsWideBox (X η : ℝ) (a b : Fin n → ℤ) : Prop :=
  ∀ i, -X ≤ (a i : ℝ) ∧ (b i : ℝ) ≤ X ∧ X ^ η ≤ ((b i - a i : ℤ) : ℝ)

def RangeFilterIccCondition (F : MvPolynomial (Fin n) ℤ) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ, IsWideBox X η a b →
    |(mvPowerFreeCount F k a b : ℝ) - mvPowerFreeDensity F k * #(Icc a b)| ≤ δ * #(Icc a b)

def IccFilterIccCondition (F : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ a b : Fin n → ℤ,
    IsWideBox X η a b → (iccFilter F z a b : ℝ) ≤ δ * #(Icc a b)

end addNatInProof

def mvPolynomialInProof_217 (f : ℤ[X]) : MvPolynomial (Fin 1) ℤ :=
  Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f

def rootCountMod (f : ℤ[X]) (q : ℕ) : ℕ :=
  #{m ∈ range q | (q : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}

def powerFreeDensity (f : ℤ[X]) (k : ℕ) : ℝ :=
  ⨅ z : ℕ, ∏ p ∈ (range (z + 1)).filter Nat.Prime,
    (1 - (rootCountMod f (p ^ k) : ℝ) / (p : ℝ) ^ k)

open scoped Classical in
def powerFreeCountIoc (f : ℤ[X]) (k N H : ℕ) : ℕ :=
  #{m ∈ Ioc (N : ℤ) (N + H) | IsPowerFree k (f.eval m)}

def RangeFilterCondition (f : ℤ[X]) (k : ℕ) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(powerFreeCountIoc f k N H : ℝ) - powerFreeDensity f k * H| ≤ δ * H

open scoped Classical in
def IocPrimeCondition (f : ℤ[X]) : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ z : ℕ, ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ (a : ℤ) (H : ℕ),
    -X ≤ (a : ℝ) → (a : ℝ) + H ≤ X → X ^ η ≤ H →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ δ * H

end Corollaries.PowerFreeValues
