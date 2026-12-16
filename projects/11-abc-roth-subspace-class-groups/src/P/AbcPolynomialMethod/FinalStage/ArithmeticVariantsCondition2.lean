import P.AbcPolynomialMethod.FinalStage.ArithmeticOneCondition

section

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.SymbolBound
open Polynomial NumberFieldAbc.FinalStage

section Defs
variable {L : Type} [Field L] [CharZero L]

def PowerSeriesCoeffCondition_2 (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ FinalStage.rangeCoeff_2 n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (powerSeriesCoeff s) ≤ 1

def PowerSeriesCoeffCondition_4 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ FinalStage.rangeCoeff_2 n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (powerSeriesCoeff s - ρ * e) < 1

def PowerSeriesMonicCondition_4 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCondition_2 w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (powerSeriesCoeff x) ≤ B

def PowerSeriesMonicCondition_3 (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → PowerSeriesCoeffCondition_2 w n g →
    PowerSeriesCoeffCondition_4 w q ρ n g → ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧
      w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧ w (powerSeriesCoeff x - ρ * e) < 1

end Defs

def PowerSeriesEvalCondition : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
    PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
        (∑ k ∈ Finset.range (g.natDegree + 1), (k : L) * (PowerSeries.coeff 0
            ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) * powerSeriesCoeff y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * powerSeriesCoeff
            ((hasseDeriv k g).eval a) = 0

def PowerSeriesMonicCondition : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
  P.Monic → (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def AbsoluteValueEvalCondition : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def CharZeroIsAlgClosedCondition_50 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ FinalStage.rangeCoeff_2 (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (derivativeInProof n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (aevalDerivative n k g).eval ((hasseDeriv k g).eval a) = 0)

def CharZeroAbsoluteValueCondition_4 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
  (m d : ℕ), m ≤ d → max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def AbsoluteValuePrimeCondition_2 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
  (e : ℕ → ℚ) (y : L), q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 →
      ∑ k ∈ Finset.range (N + 1), c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def CharZeroAbsoluteValueCondition_2 : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z padicAlgCl_2 : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (padicAlgCl_2 k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * padicAlgCl_2 i = 0 →
  w (j - ρ * (f : L)) < 1

def CharZeroIsAlgClosedCondition_68 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → PowerSeriesMonicCondition_4 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    PowerSeriesMonicCondition_4 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def CharZeroIsAlgClosedCondition_67 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (d n : ℕ), n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → PowerSeriesMonicCondition_4 w n 1 →
      PowerSeriesMonicCondition_4 w (n + 1) 1

def CharZeroIsAlgClosedCondition_66 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
  (q n : ℕ) (ρ : L), q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    PowerSeriesMonicCondition_3 w q ρ n → PowerSeriesMonicCondition_3 w q ρ (n + 1)

def ArithmeticVariantsCondition_5 : Prop := CharZeroIsAlgClosedCondition_24 → IsDomainAevalCondition → PowerSeriesMonicCondition → CharZeroIsAlgClosedCondition_50
def ArithmeticVariantsCondition_12 : Prop := CharZeroIsAlgClosedCondition_12 → PowerSeriesMonicCondition → PowerSeriesEvalCondition → AbsoluteValueEvalCondition → CharZeroIsAlgClosedCondition_50 →
    CharZeroAbsoluteValueCondition_4 → CharZeroIsAlgClosedCondition_68
def ArithmeticVariantsCondition_11 : Prop := CharZeroIsAlgClosedCondition_12 → PowerSeriesMonicCondition → PowerSeriesEvalCondition → AbsoluteValueEvalCondition → CharZeroIsAlgClosedCondition_50 →
    CharZeroIsAlgClosedCondition_67
def ArithmeticVariantsCondition_4 : Prop :=
  CharZeroIsAlgClosedCondition_12 → PowerSeriesMonicCondition → PowerSeriesEvalCondition → AbsoluteValueEvalCondition → CharZeroIsAlgClosedCondition_50 → AbsoluteValuePrimeCondition_2 → CharZeroAbsoluteValueCondition_2 →
      CharZeroIsAlgClosedCondition_66

section MaxCandidateOrderCondition
variable {L : Type} [Field L] [CharZero L]

private theorem polynomialEqOneOfMonicNatDegree_2 (w : AbsoluteValue L ℝ) (B : ℝ) : PowerSeriesMonicCondition_4 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem polynomialEqOneOfMonicNatDegree (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    PowerSeriesMonicCondition_3 w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end MaxCandidateOrderCondition

theorem boundMax (h₁ : PowerSeriesEvalCondition) (h₂ : PowerSeriesMonicCondition) (h₃ : AbsoluteValueEvalCondition)
    (h₄ : ArithmeticVariantsCondition_5)
    (h₅ : CharZeroAbsoluteValueCondition_4) (h₆ : AbsoluteValuePrimeCondition_2) (h₇ : CharZeroAbsoluteValueCondition_2) (h₈ : ArithmeticVariantsCondition_12) (h₉ : ArithmeticVariantsCondition_11)
    (h₁₀ : ArithmeticVariantsCondition_4) :
    ArithmeticOneCondition_2 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have existsSubalgebraIsAlgebraic := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg hdegImpl hx hx0 hsym
    have bound : ∀ m ≤ d, PowerSeriesMonicCondition_4 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have idealIdentity_2 : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 → ∀ m ≤ d, PowerSeriesMonicCondition_3 w q ρ m := by
      intro q ρ hq hDLtQ hna hwq hρ m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg hdegImpl hsym x hx hx0, ?_⟩
    intro q ρ hq hDLtQ hna hwq hρ hcong
    exact idealIdentity_2 q ρ hq hDLtQ hna hwq hρ n hn g hg hdegImpl hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg hdegImpl hx hna hd hsym
    have powDvdIdeal : ∀ m ≤ d, PowerSeriesMonicCondition_4 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact polynomialEqOneOfMonicNatDegree_2 w _
      | succ m ih => intro hm; exact existsSubalgebraIsAlgebraic L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [powerSeriesCoeff]
    · exact powDvdIdeal n hn g hg hdegImpl hsym x hx hx0

end ExplicitBounds.NumberFieldAbc.SymbolBound
