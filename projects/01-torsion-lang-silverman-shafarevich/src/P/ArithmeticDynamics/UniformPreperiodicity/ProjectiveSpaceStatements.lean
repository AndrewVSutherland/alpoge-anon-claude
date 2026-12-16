import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveEndomorphisms
set_option autoImplicit false

namespace SmallPointsDescent

def Uniform : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | f.IsPreperiodicPt x.rep}.encard ≤ (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def Small : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ),
  {x : Projectivization K (Fin (N + 1) → K) | (ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.canon x.rep ≤ 1}.encard ≤
    (ack 7 (N + δ + Module.finrank ℚ K) : ℕ)
def HeightGap : Prop := ∀ N δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K), x ≠ 0 → ¬ f.IsPreperiodicPt x →
  1 < (ack 7 (N + δ + Module.finrank ℚ K) * δ ^ ack 7 (N + δ + Module.finrank ℚ K) : ℕ) * f.canon x

end SmallPointsDescent
