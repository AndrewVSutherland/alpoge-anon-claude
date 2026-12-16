module
public import P.AbcPolynomialMethod.AbcStatements.NaturalAndRelativeAbc
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.MvPolynomialSquarefreeCondition

@[expose] public section

namespace Corollaries.AlgebraMapCondition_6

open AbcStatement Real Filter Topology Polynomial

def CastRingHomSeparableCondition_13 : Prop :=
  ∀ q : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable →
    f.natDegree = q → ∀ H : ℝ, 2 ≤ H → (∀ i, |(f.coeff i : ℝ)| ≤ H) → ∀ a b : ℤ, IsCoprime a b →
      b * rangeNatDegree f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((q : ℝ) - 1 - ε) ≤ H ^ A * (naturalRadical (b * rangeNatDegree f a b).natAbs : ℝ)

open Classical in
noncomputable def iccFilter_7 (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => Squarefree (f.eval (m : ℤ))).card

def CastRingHomSeparableCondition_46 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    |(iccFilter_7 f X : ℝ) - rangeFilter_22 f 2 * X| ≤ C * (X : ℝ) ^ (1 - η)

def PrimeIsCoprimeCondition_8 (f : ℤ[X]) : Prop :=
  ∀ l : ℕ, l.Prime → ∃ a : ℤ, IsCoprime a l ∧ ¬ ((l : ℤ) ^ 2 ∣ f.eval a)

def CastRingHomSeparableCondition_38 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → PrimeIsCoprimeCondition_8 f →
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite

def CorollariesCondition_653 : Prop := CastRingHomSeparableCondition_13 → CastRingHomSeparableCondition_2

def CorollariesCondition_506 : Prop := CastRingHomSeparableCondition_13 → CastRingHomSeparableCondition_46

def CorollariesCondition_577 : Prop := CastRingHomSeparableCondition_13 → CastRingHomSeparableCondition_38

def SquarefreeEvalCondition (f : ℤ[X]) (X : ℝ) (m : ℤ) : Prop :=
  ∃ d : ℕ, Squarefree d ∧ X ^ (1 / 2 : ℝ) < d ∧ (d : ℤ) ^ 2 ∣ f.eval m

def CastRingHomSeparableCondition_68 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ (l : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∀ m₁ m₂ m₃ : ℤ, X ≤ m₁ → m₁ + l < m₂ → m₂ + l < m₃ → (m₃ : ℝ) ≤ 2 * X →
      ((m₃ - m₁ : ℤ) : ℝ) ≤ X ^ η →
        ¬ (SquarefreeEvalCondition f X m₁ ∧ SquarefreeEvalCondition f X m₂ ∧ SquarefreeEvalCondition f X m₃)

def CorollariesCondition_663 : Prop := CastRingHomSeparableCondition_13 → CastRingHomSeparableCondition_68

open Classical in
noncomputable def iccFilter_8 (f : ℤ[X]) (X : ℝ) : ℕ :=
  ((Finset.Icc ⌈X⌉ ⌊2 * X⌋).filter fun m : ℤ => SquarefreeEvalCondition f X m).card

def CastRingHomSeparableCondition_84 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
    (iccFilter_8 f X : ℝ) ≤ C * X ^ (1 - η)

def CorollariesCondition_624 : Prop := CastRingHomSeparableCondition_68 → CastRingHomSeparableCondition_84

open Classical in
noncomputable def iccFilter (f : ℤ[X]) (X : ℕ) : ℕ :=
  ((Finset.Icc 1 X).filter fun m : ℕ => SquarefreeEvalCondition f X m).card

def CastRingHomSeparableCondition_90 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (iccFilter f X : ℝ) ≤ C * (X : ℝ) ^ (1 - η)

def CorollariesCondition_501 : Prop := CastRingHomSeparableCondition_84 → CastRingHomSeparableCondition_90

def CastRingHomSeparableCondition_89 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ d : ℕ, Squarefree d →
    (rangeFilter_26 f (d ^ 2) : ℝ) ≤ C * (d : ℝ) ^ ε

open Classical in
def IccFilterCondition : Prop :=
  ∀ (f : ℤ[X]) (q X : ℕ), 1 ≤ q →
    |(((Finset.Icc 1 X).filter fun m : ℕ => (q : ℤ) ∣ f.eval (m : ℤ)).card : ℝ) -
        (rangeFilter_26 f q : ℝ) * X / q| ≤ rangeFilter_26 f q

def CastRingHomSeparableCondition_83 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ Y : ℕ, 1 ≤ Y →
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * rangeFilter_26 f (d ^ 2) / (d : ℝ) ^ 2 -
        rangeFilter_22 f 2| ≤ C * (Y : ℝ) ^ (-(1 / 2 : ℝ))

def DivisorsCardCondition_2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε

def CorollariesCondition_561 : Prop :=
  CastRingHomSeparableCondition_89 → IccFilterCondition → CastRingHomSeparableCondition_90 → CastRingHomSeparableCondition_83 → DivisorsCardCondition_2 →
    CastRingHomSeparableCondition_46

open Classical in
def PrimeIsCoprimeCondition_7 : Prop :=
  ∀ l : ℕ, l.Prime → ∀ a : ℤ, IsCoprime a l → ∀ X : ℕ, 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℤ) ≡ a [ZMOD (l : ℤ) ^ 2]),
        Real.log p ≤ ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (Real.log ((l : ℝ) ^ 2) + 5) + Real.log X

open Classical in
def CastRingHomSeparableCondition_70 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z X : ℕ, 2 ≤ z → 1 ≤ X →
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ ∃ l : ℕ, l.Prime ∧ z < l ∧ l ^ 2 ≤ X ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)),
      Real.log p ≤ C * ((X : ℝ) * Real.log z / z + Real.sqrt X * Real.log X + 1)

def CorollariesCondition_627 : Prop := PrimeIsCoprimeCondition_7 → CastRingHomSeparableCondition_70

open Classical in
noncomputable def primeLog_5 (S : ℕ → Prop) (s : ℝ) : ℝ :=
  ∑' p : ℕ, if p.Prime ∧ S p then Real.log p / (p : ℝ) ^ s else 0

def CastRingHomSeparableCondition_82 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∃ C : ℝ, ∀ z : ℕ, 2 ≤ z → ∃ C' : ℝ,
    ∀ s : ℝ, 1 < s → s ≤ 2 →
      primeLog_5 (fun p => ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval (p : ℤ)) s ≤
        C * (Real.log z / z) / (s - 1) + C'

def CorollariesCondition_657 : Prop := CastRingHomSeparableCondition_70 → CastRingHomSeparableCondition_90 → CastRingHomSeparableCondition_82

open Classical in
def CastRingHomSeparableCondition_71 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → PrimeIsCoprimeCondition_8 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, c₀ * (Nat.totient (rangeFilter_29 2 z) : ℝ) ≤
      (((Finset.range (rangeFilter_29 2 z)).filter fun a : ℕ => a.Coprime (rangeFilter_29 2 z) ∧
        ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (a : ℤ))).card : ℝ)

def CastRingHomSeparableCondition_87 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → PrimeIsCoprimeCondition_8 f → ∃ c₀ > (0 : ℝ),
    ∀ z : ℕ, ∃ C : ℝ, ∀ s : ℝ, 1 < s → s ≤ 2 →
      c₀ / (s - 1) - C ≤
        primeLog_5 (fun p => ∀ l : ℕ, l.Prime → l ≤ z → ¬ ((l : ℤ) ^ 2 ∣ f.eval (p : ℤ))) s

def CorollariesCondition_701 : Prop := CastRingHomSeparableCondition_71 → CastRingHomSeparableCondition_87

def CorollariesCondition_579 : Prop :=
  CastRingHomSeparableCondition_82 → CastRingHomSeparableCondition_87 → CastRingHomSeparableCondition_38

theorem corollariesInProof_397 (hC : CorollariesCondition_663)
    (hD : CorollariesCondition_624) (hL : CorollariesCondition_501) (hR : CastRingHomSeparableCondition_89)
    (hK : IccFilterCondition) (hP : CastRingHomSeparableCondition_83) (hT : DivisorsCardCondition_2)
    (hA : CorollariesCondition_561) : CorollariesCondition_506 :=
  fun hM => hA hR hK (hL (hD (hC hM))) hP hT

theorem gam_11 (hC : CorollariesCondition_663)
    (hD : CorollariesCondition_624) (hL : CorollariesCondition_501) (pderivInProof_11 : PrimeIsCoprimeCondition_7)
    (separableInProof_20 : CorollariesCondition_627) (hB : CorollariesCondition_657) (hS : CastRingHomSeparableCondition_71)
    (gam_3 : CorollariesCondition_701) (hF : CorollariesCondition_579) :
    CorollariesCondition_577 :=
  fun hM => hF (hB (separableInProof_20 pderivInProof_11) (hL (hD (hC hM)))) (gam_3 hS)

end Corollaries.AlgebraMapCondition_6
