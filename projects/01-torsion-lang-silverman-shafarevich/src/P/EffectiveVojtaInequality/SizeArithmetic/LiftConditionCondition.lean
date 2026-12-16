module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

def arithmeticEffectiveForm_21 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def arithmeticEffectiveForm_6 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def AlgOfSizeMvPolynomialCondition_2 : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (x : E.K), AlgOfSize g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), Bounded g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, Bounded (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def PolynomialMvPolynomialCondition_28 : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, Bounded g (W.coeff i)) → ∀ j, Bounded ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def MvPolynomialBoundedDegreeCondition_30 : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, Bounded s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def MvPolynomialPolynomialCondition_7 : Prop := PolynomialMvPolynomialCondition_28 → MvPolynomialBoundedDegreeCondition_30 →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, Bounded g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, Bounded (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → Exceptional (arithmeticEffectiveForm_6 g) z

def LiftCondition_243 : Prop := ∀ G G', Lift G G' → ∀ g, arithmeticEffectiveForm_6 g ≤ G' g

def LiftConditionCondition_35 : Prop := AlgOfSizeMvPolynomialCondition_2 → PolynomialMvPolynomialCondition_28 → MvPolynomialBoundedDegreeCondition_30 → MvPolynomialPolynomialCondition_7 → LiftCondition_243 → LiftCountCondition

end Arithmetic.V.EffectiveForm.SizeCalculus
