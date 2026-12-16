module

public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IocPrimeExp
public import P.GaloisPrimeEstimates.ChebyshevIntegrals.IoiRexp

@[expose] public section

namespace ZeroFreeHalfPlane

open Real MeasureTheory Filter Topology

noncomputable def regularizedInv (y : ℝ) : ℝ :=
  (1 - (max (1 - y) 0) ^ 4) / y

noncomputable def regularizedLog (y : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..y, regularizedInv u

def DepBoxCondition (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
    ∑ p ∈ S, Real.log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

def AtTopIicCondition_2 (δ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in atTop, ∃ x' ≥ 2 * x, ∃ Z ≥ x' ^ 2,
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, Real.log p *
        (regularizedLog (x / p) / x - regularizedLog (x' / p) / x') ≤
      4 * Real.log (x' / x) + C * x ^ (-δ)

noncomputable def ioiRexp : ℝ → ℝ :=
  ioiRexp_2 ![12, -24, 12] ![1, 2, 3] iocPrimeExp

end ZeroFreeHalfPlane
