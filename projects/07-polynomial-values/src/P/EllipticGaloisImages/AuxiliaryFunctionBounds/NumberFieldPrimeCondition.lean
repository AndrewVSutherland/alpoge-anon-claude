module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.RealCondition

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Function.Periodic
open scoped MatrixGroups ModularForm Manifold

noncomputable def sqrtNumberField (D : ℕ) : ℝ :=
  Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) ^ 2)

noncomputable def primeFactorsInProof_2 (d : ℕ) (S₀ B : ℝ) : ℕ :=
  (3 * ⌈1000 * d * S₀ ^ 2 + 2 * B⌉₊) ^ d

def NumberFieldPrimeCondition_2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Finset ℕ) (S₀ : ℝ), (∀ l ∈ S, l.Prime) → 1 ≤ S₀ →
    ∑ l ∈ S, Real.log l ≤ S₀ →
    ∃ l : ℕ, l.Prime ∧ l ∉ S ∧
      l ≤ primeFactorsInProof_2 (finrank ℚ K)
        (S₀ + finrank ℚ K ^ 2 * Real.log (2 * sqrtNumberField (discr K).natAbs))
        (sqrtNumberField (discr K).natAbs) ∧
      ∃ q : Ideal (𝓞 K), q.IsMaximal ∧ (l : 𝓞 K) ∈ q ∧ Ideal.absNorm q = l

end Corollaries
