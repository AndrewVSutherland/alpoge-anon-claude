module

public import P.ArtinLFunctions.ArtinHolomorphy.Coeff

@[expose] public section

namespace ArtinLSeries

open NumberField

namespace NumberFieldToFunIdealModulusData

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
def ArithmeticPlaneOcticCondition (c : NumberFieldToFunIdealModulusData K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.CharZeroSchemeCondition then s - 1 else 1) * c.lSeriesCoeff s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def IdealIsCoprimeCondition_2 (c : NumberFieldToFunIdealModulusData K) (n : ℕ) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1

end NumberFieldToFunIdealModulusData

def NumberFieldCondition_25 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K), c.ArithmeticPlaneOcticCondition

namespace ArithmeticInterCondition.SubmoduleMatrixCondition_3

def ModulusCondition (E : ℂ → ℂ) : Prop :=
  ∃ (n : ℕ) (a : Fin n → ℂ) (b : Fin n → ℕ) (e : Fin n → ℤ), (∀ i, ‖a i‖ ≤ 1 ∧ 2 ≤ b i) ∧
    ∀ s : ℂ, E s = ∏ i, (1 - a i * (b i : ℂ) ^ (-s)) ^ e i

end ArithmeticInterCondition.SubmoduleMatrixCondition_3

end ArtinLSeries
