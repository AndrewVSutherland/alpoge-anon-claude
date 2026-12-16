import P.TranscendenceValuations.ProjectiveEndomorphisms.ArithmeticAction2
import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
set_option autoImplicit false

namespace EffectiveElimination
open MvPolynomial

def iteratedTower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ iteratedTower k x
def const (n : ℕ) : ℕ := iteratedTower (iteratedTower 99 n) 1
def eeInProof (N : ℕ) : ℕ := 2 ^ 2 ^ (21 * N + 200)

def NumberFieldMvPolynomialCondition_29 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ eeInProof N ∧
    ∀ x, x ≠ 0 → (const (N + δ) * Module.finrank ℚ K ^ eeInProof N : ℕ) * f.canon x ≤ 1 → eval x G = 0
def NumberFieldMvPolynomialCondition_90 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  ∃ (G : MvPolynomial (Fin (N + 1)) K) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧
    e ≤ const (N + δ) * Module.finrank ℚ K ^ eeInProof N ∧ ∀ x, x ≠ 0 → f.IsPreperiodicPt x → eval x G = 0
def NumberFieldFinrankCondition_83 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.IsPreperiodicPt x → 1 ≤ (δ : ℝ) ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250) * f.canon x
def NumberFieldProjectivizationCondition_2 : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.PderivGtCondition P.rep) →
    T.card ≤ const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250
def UniformImpl : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.submoduleInProof_22 P.rep) →
    T.card ≤ δ ^ (const δ * Module.finrank ℚ K ^ δ ^ 2 ^ 250)
def NumberFieldProjectivizationCondition : Prop := ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveDynamics.MvPolynomialIsHomogeneousAlgebraic K δ)
  (T : Finset (Projectivization K (Fin 3 → K))), (∀ P ∈ T, f.submoduleInProof_22 P.rep) →
    T.card ≤ iteratedTower (iteratedTower (250 * δ) 1) 1 * Module.finrank ℚ K ^ iteratedTower (250 * δ) 1

end EffectiveElimination
