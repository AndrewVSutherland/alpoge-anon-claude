import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses

namespace DeductionImpl

section Primes

open NumberField IsDedekindDomain Filter Topology

noncomputable section

def idealAbsNorm_3 {K : Type} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K))) (x : ℝ) : ℕ :=
  {v ∈ S | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.ncard

def heightOneSpectrum_4 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (σ : Gal(L/K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = v.asIdeal ∧
    Q.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q}

end

end Primes

section Line

open NumberField NumberField.InfinitePlace IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

noncomputable section

open scoped Classical in
def NumberFieldToFunIdealModulusData.ArithmeticPlaneOcticCondition {K : Type*} [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K) : Prop :=
  ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
    (∀ s : ℂ, 1 < s.re → f s = (if c.CharZeroSchemeCondition then s - 1 else 1) * c.lSeriesCoeff s) ∧
    ∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2

def NumberFieldCondition_25 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : NumberFieldToFunIdealModulusData K), c.ArithmeticPlaneOcticCondition

end

end Line

end DeductionImpl
