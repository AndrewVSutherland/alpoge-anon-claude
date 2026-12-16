module
public import P.DiophantineApplications.PolynomialValueRadicals.RootCountMod

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real Filter Topology

def CastRingHomSeparableCondition_24 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    RangeFilterCondition f k

def CorollariesUpdateConditionCondition_30 : Prop := CastRingHomSeparableCondition_7 → CastRingHomSeparableCondition_24

def CastRingHomSeparableCondition_14 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (0 < powerFreeDensity f k ↔ ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m)

def CastRingHomSeparableCondition_39 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ k : ℕ, 2 ≤ k →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ^ k ∣ f.eval m) →
      {m : ℤ | IsPowerFree k (f.eval m)}.Infinite

def CorollariesUpdateConditionCondition_14 : Prop := CastRingHomSeparableCondition_7 → CastRingHomSeparableCondition_39

open scoped Classical in
def IocFilterCondition : Prop :=
  ∀ η > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ N H : ℕ, N₀ ≤ N → (N : ℝ) ^ η ≤ H → H ≤ N →
    |(#{m ∈ Ioc N (N + H) | Squarefree m} : ℝ) - 6 / π ^ 2 * H| ≤ δ * H

def CorollariesCondition_86 : Prop := CastRingHomSeparableCondition_7 → IocFilterCondition

def MvPolynomialSquarefreeCondition_3 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ k : ℕ, 2 ≤ k → RangeFilterIccCondition F k

def SeparableConditionCondition_2 : Prop := SeparableCondition → MvPolynomialSquarefreeCondition_3

def MvPolynomialTendstoCondition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ),
    Tendsto (fun z => powerFreePartialProduct F k z) atTop (𝓝 (mvPowerFreeDensity F k))

def MvPolynomialIccCondition_2 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ),
    ((#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℤ) - 1) |
        ∀ p ∈ (range (z + 1)).filter Nat.Prime, ¬ (p : ℤ) ^ k ∣ MvPolynomial.eval x F} : ℕ) : ℝ) =
      ((∏ p ∈ (range (z + 1)).filter Nat.Prime, p ^ k : ℕ) : ℝ) ^ n * powerFreePartialProduct F k z

open scoped Classical in
def FilterCardCondition : Prop :=
  ∀ (n : ℕ) (P : (Fin n → ℤ) → Prop) (Q : ℕ), 0 < Q →
    (∀ (x : Fin n → ℤ) (i : Fin n), P (x + Pi.single i (Q : ℤ)) ↔ P x) →
    ∀ (a b : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((b i - a i : ℤ) : ℝ)) →
      |(#{x ∈ Icc a b | P x} : ℝ) -
          #(Icc a b) * (#{x ∈ Icc (0 : Fin n → ℤ) (fun _ => (Q : ℤ) - 1) | P x} : ℝ) / (Q : ℝ) ^ n|
        ≤ 2 * n * Q / L * #(Icc a b)

def MvPolynomialCondition_22 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k : ℕ), 2 ≤ k → IccFilterIccCondition F → RangeFilterIccCondition F k

def CorollariesUpdateConditionCondition_2 : Prop :=
  MvPolynomialTendstoCondition → MvPolynomialIccCondition_2 → FilterCardCondition → MvPolynomialCondition_22

def IsDomainIsFractionRingCondition_2 : Prop :=
  ∀ (R K : Type) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R[X]), (f.map (algebraMap R K)).Separable →
      ∃ (u v : R[X]) (D : R), D ≠ 0 ∧ u * f + v * derivative f = Polynomial.C D

def PrimeDerivativeCondition : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ) (p k : ℕ), p.Prime → 1 ≤ k →
    u * f + v * derivative f = Polynomial.C D → ¬ (p : ℤ) ∣ D →
      rootCountMod f (p ^ k) ≤ f.natDegree

open scoped Classical in
def DerivativePolynomialCondition : Prop :=
  ∀ (f u v : ℤ[X]) (D : ℤ), u * f + v * derivative f = Polynomial.C D →
    ∀ (a : ℤ) (H z : ℕ), 1 ≤ z →
      (#{m ∈ Ioc a (a + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ H ∧ ¬ (p : ℤ) ∣ D ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ 3 * f.natDegree * H / z

def CorollariesCondition_31 : Prop := PrimeDerivativeCondition → DerivativePolynomialCondition

def IocRangeCondition : Prop :=
  ∀ (S : Finset ℤ) (a : ℤ) (H l J j : ℕ), 0 < l → S ⊆ Ioc a (a + H) →
    J * #S ≤ j * (H + J * l) +
      J * #{m ∈ Ioc (a - ((J * l : ℕ) : ℤ)) (a + (H : ℤ)) |
        j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}}

open scoped Classical in
def CastRingHomSeparableCondition_53 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ l : ℕ, 0 < l ∧ ∀ J : ℕ, ∃ C : ℝ,
    ∀ (m : ℤ) (P : ℝ), 1 ≤ P → (∀ i < J, f.eval (m + (i * l : ℕ)) ≠ 0) →
      P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i * l : ℕ))} ≤
        C * (|(m : ℝ)| + 1) ^ 2

def CorollariesUpdateConditionCondition : Prop := CastRingHomSeparableCondition_7 → CastRingHomSeparableCondition_53

def CastRingHomSeparableCondition_55 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → IocPrimeCondition f

def CorollariesUpdateConditionCondition_3 : Prop :=
  IsDomainIsFractionRingCondition_2 → DerivativePolynomialCondition → IocRangeCondition → CastRingHomSeparableCondition_53 → CastRingHomSeparableCondition_55

def MvPolynomialCondition_20 : Prop :=
  ∀ f : ℤ[X], (IocPrimeCondition f → IccFilterIccCondition (mvPolynomialInProof_217 f)) ∧
    ∀ k : ℕ, 1 ≤ k → RangeFilterIccCondition (mvPolynomialInProof_217 f) k → RangeFilterCondition f k

def CorollariesUpdateConditionCondition_4 : Prop :=
  IsDomainIsFractionRingCondition_2 → PrimeDerivativeCondition → CastRingHomSeparableCondition_14

def RangeFilterPolynomialCondition : Prop := powerFreeDensity X 2 = 6 / π ^ 2

def CorollariesUpdateConditionCondition_38 : Prop :=
  MvPolynomialCondition_22 → MvPolynomialCondition_20 → CastRingHomSeparableCondition_55 → CastRingHomSeparableCondition_24

def CorollariesUpdateConditionCondition_39 : Prop :=
  CastRingHomSeparableCondition_24 → CastRingHomSeparableCondition_14 → CastRingHomSeparableCondition_39

def CorollariesUpdateConditionCondition_37 : Prop :=
  CastRingHomSeparableCondition_24 → RangeFilterPolynomialCondition → IocFilterCondition

end Corollaries.PowerFreeValues
