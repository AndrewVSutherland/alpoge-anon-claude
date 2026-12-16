import P.AbcPolynomialMethod.AllDegreesAbc.DerivativeConstant

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

abbrev ArithmeticCarrier (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev ArithmeticCarrier_3 (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

section
variable {ι κ φ : Type} {s : ℕ}

def aevalIff_5 : ArithmeticCarrier ι φ s := Sum.inr (Sum.inl ())
def inrInProof (j : Fin s) (f : φ) (a : Fin 4) : ArithmeticCarrier ι φ s := Sum.inr (Sum.inr ((j, f), a))

def mvPolynomialSupport (n k : ℕ) : ℕ := 4 * (n + 1) * k ^ 2
def mvPolynomialSupport_3 (k : ℕ) : ℝ := 1 / (40 * (k : ℝ) ^ 6)
def traceEqMul (k : ℕ) : ℕ := 1000 * k ^ 8
def mvPolynomialSupport_2 (k : ℕ) : ℕ := 4 * k
def zilberPinkHeightsIdentity (n k : ℕ) (τ : ι → ℝ) (l : ι) : ℕ := ⌈(mvPolynomialSupport n k : ℝ) * τ l⌉₊
def supportSup (w : ι → ℕ) (U : MvPolynomial ι ℤ) : ℕ := U.support.sup fun a => Finsupp.weight w a
def hom (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) : MvPolynomial (ArithmeticCarrier ι φ s) ℤ :=
  ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s)
      (E - Finsupp.weight w a))
    (U.coeff a)
def subgroupInProof_14 (n k : ℕ) : ℝ := (1 / (mvPolynomialSupport n k : ℝ) + mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k
def inlSubgroup (n k : ℕ) (τ : ι → ℝ) (u : ℕ → φ → MvPolynomial ι ℤ) : ArithmeticCarrier ι φ s → ℝ
  | Sum.inl l => zilberPinkHeightsIdentity n k τ l * subgroupInProof_14 n k
  | Sum.inr (Sum.inl _) => subgroupInProof_14 n k
  | Sum.inr (Sum.inr ((j, f), a)) => (![1 / (4 * (mvPolynomialSupport_2 k : ℝ)), supportSup (zilberPinkHeightsIdentity n k τ) (u j f) * subgroupInProof_14 n k,
      (1 / 4 + mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k, (1 / (mvPolynomialSupport n k : ℝ) + 2 * mvPolynomialSupport_3 k) / mvPolynomialSupport_2 k] : Fin 4 → ℝ) a
def inrAevalIff_2 (k : ℕ) (γ : ℕ → ℝ) (j : ℕ) : ℝ := (γ j + 1 / (2 * (k : ℝ))) / mvPolynomialSupport_2 k
def inrAevalIff (s : ℕ) (j : ℕ) (f : φ) : ArithmeticCarrier ι φ s := if h : j < s then inrInProof ⟨j, h⟩ f 0 else aevalIff_5

def logMvPolynomial (n k q : ℕ) (J : ℝ) : ℕ := ⌈J / ((mvPolynomialSupport n k : ℝ) * Real.log q)⌉₊
def mvPolynomialInProof_53 (n k : ℕ) (τ : ι → ℝ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    ArithmeticCarrier_3 κ φ s → MvPolynomial (ArithmeticCarrier ι φ s) ℤ
  | Sum.inl i => hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i)) (ρ i)
  | Sum.inr ((j, f), a) => (![hom (zilberPinkHeightsIdentity n k τ) (supportSup (zilberPinkHeightsIdentity n k τ) (u j f)) (u j f) - X (inrInProof j f 0) * X
                             (inrInProof j f 1),
      X (inrInProof j f 2) * X aevalIff_5 + X (inrInProof j f 3) * X (inrInProof j f 0) - 1] : Fin 2 → MvPolynomial (ArithmeticCarrier ι φ s) ℤ) a
end

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

def CardCondition_43 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  Fintype.card (ArithmeticCarrier ι φ s) ≤ traceEqMul k ∧ Fintype.card (ArithmeticCarrier_3 κ φ s) ≤ traceEqMul k ∧ Fintype.card φ ≤ traceEqMul k ∧ n ≤
      traceEqMul k ∧ s ≤ traceEqMul k ∧
    k < traceEqMul k ∧ 1 ≤ k

end Arithmetic.E.ConstantHAbcStatementCondition

end

end

namespace Arithmetic.E.ConstantHAbcStatementCondition

theorem cardCondition : CardCondition_43 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have pointsInProof_14 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [traceEqMul, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end Arithmetic.E.ConstantHAbcStatementCondition

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework MvPolynomial

namespace CardMvPolynomialCondition_3

theorem powIdentity_111 (n k : ℕ) : (mvPolynomialSupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [mvPolynomialSupport]

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (l : ι) (h : τ l ≤ 1 / 4) : zilberPinkHeightsIdentity n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity
  rw [Nat.ceil_le, powIdentity_111]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

end CardMvPolynomialCondition_3

end Arithmetic.E.ConstantHAbcStatementCondition

end

end
