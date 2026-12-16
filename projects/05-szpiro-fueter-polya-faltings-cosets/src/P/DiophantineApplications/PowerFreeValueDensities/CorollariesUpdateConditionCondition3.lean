module
public import P.DiophantineApplications.PowerFreeValueDensities.HasDegreeCoeffBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset Real NumberField IsDedekindDomain Module AbcStatement Corollaries

def PowerFreeBoxBound (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) →
    ∀ e H : ℕ, HasDegreeCoeffBound e H F → ∀ k : ℕ, 2 ≤ k → ∀ (a b : ℕ) (X : ℝ), (X₀ n e H k a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsWideBox X (1 / ((a : ℝ) + 1)) lo hi →
        |(mvPowerFreeCount F k lo hi : ℝ) - mvPowerFreeDensity F k * #(Icc lo hi)| ≤
          #(Icc lo hi) / ((b : ℝ) + 1)

def CorollariesUpdateConditionCondition_9 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_56 C → PowerFreeBoxBound (powerFreeBoxThreshold C)

def ComputableCondition_69 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, Computable (fun x : ℕ × ℕ × ℕ × ℕ => C x.1 x.2.1 x.2.2.1 x.2.2.2) →
    Computable (fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      powerFreeBoxThreshold C x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)

def MvPolynomialCondition_8 : Prop :=
  ∀ (n : ℕ) (P Q : MvPolynomial (Fin n) ℤ) (e₁ e₂ H₁ H₂ : ℕ), HasDegreeCoeffBound e₁ H₁ P → HasDegreeCoeffBound e₂ H₂ Q →
    HasDegreeCoeffBound (e₁ + e₂) ((e₁ + 1) ^ n * H₁ * H₂) (P * Q)

def MvPolynomialCondition_23 : Prop :=
  ∀ (n : ℕ) (F A B : MvPolynomial (Fin n) ℤ) (e H : ℕ), F = A * B → F ≠ 0 → HasDegreeCoeffBound e H F →
    HasDegreeCoeffBound e (corollariesUpdateCondition_11 n e H) A

def MvPolynomialRenameCondition_4 : Prop :=
  ∀ (n : ℕ) (A B : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), MvPolynomialCastRingHomCondition ![A, B] →
    HasDegreeCoeffBound e H A → HasDegreeCoeffBound e H B →
      ∃ (α β : MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        α * A + β * B = MvPolynomial.rename Fin.succ R ∧
        HasDegreeCoeffBound (corollariesUpdateCondition_4 e) (corollariesUpdateCondition_6 n e H) R

def CorollariesUpdateConditionCondition_26 : Prop := MvPolynomialCondition_8 → MvPolynomialRenameCondition_4

def MvPolynomialRenameCondition_7 : Prop :=
  ∀ (n s : ℕ) (G : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ), MvPolynomialCastRingHomCondition G →
    (∀ i, HasDegreeCoeffBound e H (G i)) →
      ∃ (u : Fin s → MvPolynomial (Fin (n + 1)) ℤ) (R : MvPolynomial (Fin n) ℤ), R ≠ 0 ∧
        ∑ i, u i * G i = MvPolynomial.rename Fin.succ R ∧
        HasDegreeCoeffBound (corollariesUpdateCondition_26 s e) (corollariesUpdateCondition_20 s n e H) R

def CorollariesUpdateConditionCondition_21 : Prop :=
  MvPolynomialCondition_8 → MvPolynomialCondition_23 → MvPolynomialRenameCondition_4 → MvPolynomialRenameCondition_7

open scoped Classical in
def MvPolynomialTotalDegreeCondition_42 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (e : ℕ), R ≠ 0 → R.totalDegree ≤ e →
    (∀ (p : ℕ) (lo hi : Fin n → ℤ), p.Prime → R.map (Int.castRingHom (ZMod p)) ≠ 0 →
      (∀ i, (p : ℝ) ≤ ((hi i - lo i : ℤ) : ℝ)) →
        (#{y ∈ Icc lo hi | (p : ℤ) ∣ MvPolynomial.eval y R} : ℝ) ≤
          corollariesUpdateCondition_15 n e * #(Icc lo hi) / p) ∧
    (∀ (lo hi : Fin n → ℤ) (L : ℝ), 0 < L → (∀ i, L ≤ ((hi i - lo i : ℤ) : ℝ)) →
      (#{y ∈ Icc lo hi | MvPolynomial.eval y R = 0} : ℝ) ≤ corollariesUpdateCondition_15 n e * #(Icc lo hi) / L)

open scoped Classical in
def MvPolynomialTotalDegreeCondition_58 : Prop :=
  ∀ (n : ℕ) (R : MvPolynomial (Fin n) ℤ) (G : MvPolynomial (Fin (n + 1)) ℤ) (E RelativeInequalityAtEquivCondition e : ℕ),
    R ≠ 0 → HasDegreeCoeffBound E RelativeInequalityAtEquivCondition R → G.totalDegree ≤ e → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ,
      (corollariesUpdateCondition_16 n E RelativeInequalityAtEquivCondition a z : ℝ) ≤ X → ∀ lo hi : Fin (n + 1) → ℤ,
        IsWideBox X (1 / ((a : ℝ) + 1)) lo hi →
          (#{x ∈ Icc lo hi | ∃ p : ℕ, p.Prime ∧ z < p ∧
              (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) R ∧
              (∃ j, ¬ (p : ℤ) ∣
                MvPolynomial.eval (Fin.tail x) ((MvPolynomial.finSuccEquiv ℤ n G).coeff j)) ∧
              (p : ℤ) ∣ MvPolynomial.eval x G} : ℝ) ≤
            corollariesUpdateCondition_19 n E RelativeInequalityAtEquivCondition e a / z * #(Icc lo hi)

def CorollariesUpdateConditionCondition_29 : Prop := MvPolynomialTotalDegreeCondition_42 → MvPolynomialTotalDegreeCondition_58

def MvPolynomialIccPrimeCondition_2 (n : ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℕ)
    (X₀ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (G : Fin s → MvPolynomial (Fin n) ℤ) (e H : ℕ), MvPolynomialCastRingHomCondition G →
    (∀ i, HasDegreeCoeffBound e H (G i)) → ∀ a z : ℕ, 1 ≤ z → ∀ X : ℝ, (X₀ s e H a z : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsWideBox X (1 / ((a : ℝ) + 1)) lo hi →
        (iccPrime G z lo hi : ℝ) ≤ (C s e H a : ℝ) / z * #(Icc lo hi)

def CorollariesUpdateConditionCondition_33 : Prop :=
  ∀ n, MvPolynomialIccPrimeCondition_2 n (corollariesUpdateCondition_10 n) (corollariesUpdateCondition_25 n)

def CorollariesUpdateConditionCondition_17 : Prop :=
  MvPolynomialIccPrimeCondition_2 0 (corollariesUpdateCondition_10 0) (corollariesUpdateCondition_25 0)

def CorollariesUpdateConditionCondition_35 : Prop :=
  ∀ n, MvPolynomialIccPrimeCondition_2 n (corollariesUpdateCondition_10 n) (corollariesUpdateCondition_25 n) →
    MvPolynomialIccPrimeCondition_2 (n + 1) (corollariesUpdateCondition_10 (n + 1)) (corollariesUpdateCondition_25 (n + 1))

def CorollariesUpdateConditionCondition_18 : Prop :=
  MvPolynomialRenameCondition_7 → MvPolynomialTotalDegreeCondition_58 → CorollariesUpdateConditionCondition_35

def MvPolynomialSquarefreeCondition_8 : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F.map (Int.castRingHom ℚ)) → HasDegreeCoeffBound e H F →
      ∃ (c : MvPolynomial (Fin n) ℤ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ),
        F = MvPolynomial.rename Fin.succ c * F₁ ∧ Squarefree (c.map (Int.castRingHom ℚ)) ∧
        Squarefree (F₁.map (Int.castRingHom ℚ)) ∧
        MvPolynomialCastRingHomCondition ![MvPolynomial.rename Fin.succ c, F₁] ∧
        (∀ q : MvPolynomial (Fin n) ℚ,
          MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) ∧
        HasDegreeCoeffBound e (corollariesUpdateCondition_11 (n + 1) e H) c ∧ HasDegreeCoeffBound e (corollariesUpdateCondition_11 (n + 1) e H) F₁

def CorollariesUpdateConditionCondition_31 : Prop := MvPolynomialCondition_23 → MvPolynomialSquarefreeCondition_8

def MvPolynomialSquarefreeCondition_11 : Prop :=
  ∀ (n : ℕ) (F₁ : MvPolynomial (Fin (n + 1)) ℤ) (e H : ℕ),
    Squarefree (F₁.map (Int.castRingHom ℚ)) →
    (∀ q : MvPolynomial (Fin n) ℚ,
      MvPolynomial.rename Fin.succ q ∣ F₁.map (Int.castRingHom ℚ) → IsUnit q) → HasDegreeCoeffBound e H F₁ →
    ∃ (U V : Polynomial (MvPolynomial (Fin n) ℤ)) (D : MvPolynomial (Fin n) ℤ), D ≠ 0 ∧
      U * MvPolynomial.finSuccEquiv ℤ n F₁ + V * derivative (MvPolynomial.finSuccEquiv ℤ n F₁) =
        Polynomial.C D ∧
      MvPolynomialCastRingHomCondition ![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] ∧
      HasDegreeCoeffBound (corollariesUpdateCondition_21 e) (sInfInProof n e H) ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)

def CorollariesUpdateConditionCondition_32 : Prop := MvPolynomialCondition_8 → MvPolynomialSquarefreeCondition_11

def NumberFieldFinrankCondition_290 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (s J : ℕ) (K : Type) [Field K] [NumberField K], finrank ℚ K = s →
    ∀ (x : K) (I : Finset ℕ) (P : ℝ), (J : ℝ) < P → I ⊆ range J → (∀ i < J, x ≠ (i : K)) →
      (∀ i ∈ I, ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ P ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧ w.valuation K (x - i) ≤ WithZero.exp (-2)) →
      (#I : ℝ) * log P / s ≤
        3 * ht x + J * log (2 * J) + log |(discr K : ℝ)| / s + corollariesUpdateCondition_14 C s J

def CorollariesUpdateConditionCondition_8 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_56 C → NumberFieldFinrankCondition_290 C

def NumberFieldNatDegreeCondition_4 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      ht α ≤ corollariesUpdateCondition_29 r A * log X

def NumberFieldNatDegreeCondition_6 : Prop :=
  ∀ (r A : ℕ) (K : Type) [Field K] [NumberField K] (α : K) (f : ℤ[X]) (X : ℝ),
    2 ≤ X → f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → aeval α f = 0 →
      IntermediateField.adjoin ℚ {α} = ⊤ → log |(discr K : ℝ)| ≤ corollariesUpdateCondition_27 r A * log X

open scoped Classical in
def RangeNatDegreeCondition_2 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a J : ℕ) (X : ℝ), (rangeInProof_30 C r a J : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D m : ℤ), f ≠ 0 → f.natDegree ≤ r → (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) →
      u * f + v * derivative f = Polynomial.C D → |(m : ℝ)| ≤ 2 * X →
      (∀ i < J, f.eval (m + i) ≠ 0) →
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ X ^ (1 / ((a : ℝ) + 1) / 2) < p ∧
          ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)} ≤ corollariesUpdateCondition_22 r A a

def CorollariesUpdateConditionCondition_11 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, NumberFieldPrimeCondition_7 → PrimeLeadingCoeffCondition → NumberFieldFinrankCondition_290 C →
    NumberFieldNatDegreeCondition_4 → NumberFieldNatDegreeCondition_6 → RangeNatDegreeCondition_2 C

open scoped Classical in
def RangeNatDegreeCondition (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (r A a b z : ℕ), corollariesUpdateCondition_23 r b ≤ z → ∀ X : ℝ,
    (rangeInProof_33 C r A a b z : ℝ) ≤ X →
    ∀ (f u v : ℤ[X]) (D t₀ : ℤ) (H : ℕ), f ≠ 0 → f.natDegree ≤ r →
      (∀ i, |(f.coeff i : ℝ)| ≤ X ^ A) → u * f + v * derivative f = Polynomial.C D →
      -X ≤ (t₀ : ℝ) → (t₀ : ℝ) + H ≤ X → X ^ (1 / ((a : ℝ) + 1)) ≤ H →
        (#{m ∈ Ioc t₀ (t₀ + H) | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ f.eval m} : ℝ) ≤ H / ((b : ℝ) + 1)

def CorollariesUpdateConditionCondition_15 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, DerivativePolynomialCondition → IocRangeCondition →
    RangeNatDegreeCondition_2 C → RangeNatDegreeCondition C

def MvPolynomialSquarefreeCondition_12 (n : ℕ) (z₀ X₀ : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : MvPolynomial (Fin n) ℤ), Squarefree (F.map (Int.castRingHom ℚ)) → ∀ e H : ℕ,
    HasDegreeCoeffBound e H F → ∀ (a b : ℕ) (X : ℝ), (X₀ e H a b : ℝ) ≤ X →
      ∀ lo hi : Fin n → ℤ, IsWideBox X (1 / ((a : ℝ) + 1)) lo hi →
        (iccFilter F (z₀ e H a b) lo hi : ℝ) ≤ #(Icc lo hi) / ((b : ℝ) + 1)

def CorollariesUpdateConditionCondition_34 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, CastRingHomSeparableCondition_56 C →
    ∀ n, MvPolynomialSquarefreeCondition_12 n (arithmeticAbelianHeights_15 n) (sInfRange C n)

def CorollariesUpdateConditionCondition_13 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, MvPolynomialSquarefreeCondition_12 0 (arithmeticAbelianHeights_15 0) (sInfRange C 0)

def CorollariesUpdateConditionCondition_36 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n, MvPolynomialSquarefreeCondition_12 n (arithmeticAbelianHeights_15 n) (sInfRange C n) →
    MvPolynomialSquarefreeCondition_12 (n + 1) (arithmeticAbelianHeights_15 (n + 1)) (sInfRange C (n + 1))

def CorollariesUpdateConditionCondition_7 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ → ℕ, CorollariesUpdateConditionCondition_33 → RangeNatDegreeCondition C →
    MvPolynomialSquarefreeCondition_8 → MvPolynomialSquarefreeCondition_11 → CorollariesUpdateConditionCondition_36 C

def MvPolynomialIccFilterCondition : Prop :=
  ∀ (n : ℕ) (F : MvPolynomial (Fin n) ℤ) (k z : ℕ) (δ η X₁ : ℝ), 2 ≤ k → 0 < η → η ≤ 1 →
    (∀ X ≥ X₁, ∀ lo hi : Fin n → ℤ, IsWideBox X η lo hi →
      (iccFilter F z lo hi : ℝ) ≤ δ * #(Icc lo hi)) →
    0 ≤ powerFreePartialProduct F k z - mvPowerFreeDensity F k ∧
      powerFreePartialProduct F k z - mvPowerFreeDensity F k ≤ δ

def CorollariesUpdateConditionCondition_16 : Prop :=
  MvPolynomialIccCondition_2 → FilterCardCondition → MvPolynomialIccFilterCondition → CorollariesUpdateConditionCondition_34 →
    CorollariesUpdateConditionCondition_9

end Corollaries.PowerFreeValues
