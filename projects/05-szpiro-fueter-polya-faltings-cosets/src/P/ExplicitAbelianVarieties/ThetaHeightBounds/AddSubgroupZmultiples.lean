import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import P.ExplicitAbelianVarieties.ThetaFunctions.PullbackCategory

namespace ExplicitBounds.ThetaFunctions

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

abbrev FinInProof (n : Type) : Type := (n → ℝ) × (n → ℝ)

def IsSymmPosDefCondition (Ω : Matrix n n ℂ) : Prop := Ω.IsSymm ∧ (Ω.map im).PosDef

noncomputable def expInProof_3 (t : ℂ) : ℂ := exp (Real.pi * I * t)

def explicitBounds_5 (a : n → ℝ) : n → ℂ := fun i => a i

noncomputable def explicitBounds_3 (Ω : Matrix n n ℂ) (a : FinInProof n) : n → ℂ :=
  Ω *ᵥ explicitBounds_5 a.1 + explicitBounds_5 a.2

def explicitBounds (a b : FinInProof n) : ℝ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def explicitBounds_2 (l : (n → ℤ) × (n → ℤ)) : FinInProof n := (fun i => l.1 i, fun i => l.2 i)

def ExplicitBoundsCondition_3 (a : FinInProof n) : Prop :=
  ∃ (m : ℕ) (l : (n → ℤ) × (n → ℤ)), m ≠ 0 ∧ (m : ℝ) • a = explicitBounds_2 l

def DifferentiableExpCondition (Ω : Matrix n n ℂ) (k : ℝ) (F : FinInProof n → ℂ) : Prop :=
  ∃ f : (n → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ a,
    F a = expInProof_3 (k * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)) * f (explicitBounds_3 Ω a)

noncomputable def expDifferentiable (k : ℝ) (b : FinInProof n) (F : FinInProof n →
    ℂ) (a : FinInProof n) : ℂ := expInProof_3 (k * explicitBounds b a) * F (a + b)

noncomputable def expInProof_21 (Ω : Matrix n n ℂ) (z : n → ℂ) : ℂ :=
  ∑' l : n → ℤ, expInProof_3 ((fun i => (l i : ℂ)) ⬝ᵥ (Ω *ᵥ (fun i => (l i : ℂ)) + 2 • z))

noncomputable def expInProof_6 (Ω : Matrix n n ℂ) (a : FinInProof n) : ℂ :=
  expInProof_3 (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a) * expInProof_21 Ω (explicitBounds_3 Ω a)

noncomputable def explicitBounds_4 {m : ℕ} (b : FactorialCarrier n m) : FinInProof n :=
  (fun i => (b.1 i : ℝ) / m, fun i => (b.2 i : ℝ) / m)

noncomputable def subalgebraOpens_2 (m : ℕ) (Ω : Matrix n n ℂ) (a : FinInProof n)
    (b : FactorialCarrier n m) : ℂ :=
  expDifferentiable 1 (explicitBounds_4 b) (expInProof_6 Ω) ((m : ℝ) • a)

noncomputable def expInProof_24 (m : ℕ) (Ω : Matrix n n ℂ) (z : n →
    ℂ) (b : FactorialCarrier n m) : ℂ :=
  expInProof_3 (explicitBounds_5 (explicitBounds_4 b).1 ⬝ᵥ (explicitBounds_3 Ω (explicitBounds_4 b) +
    (2 * m : ℂ) • z)) * expInProof_21 Ω ((m : ℂ) • z + explicitBounds_3 Ω (explicitBounds_4 b))

end ExplicitBounds.ThetaFunctions

namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

abbrev ExplicitBoundsCarrier (n : Type) : Type := (n → ℚ) × (n → ℚ)

def explicitBounds_7 (a b : ExplicitBoundsCarrier n) : ℚ := a.1 ⬝ᵥ b.2 - a.2 ⬝ᵥ b.1

def submoduleInProof_55 (n : Type) : AddSubgroup (ExplicitBoundsCarrier n) :=
  (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1).prod
    (AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1)

def explicitBounds_9 {m : ℕ} (b : FactorialCarrier n m) : ExplicitBoundsCarrier n :=
  (fun i => (b.1 i : ℚ) / m, fun i => (b.2 i : ℚ) / m)

def explicitBounds_6 (a : ExplicitBoundsCarrier n) : FinInProof n := (fun i => a.1 i, fun i => a.2 i)

structure EvenSubmoduleCardAddSubgroupData (r : ℕ) (e : ℚ → k) (θ : ExplicitBoundsCarrier n → k) : Prop where
  add : ∀ s t, e (s + t) = e s * e t
  one : e 1 = -1
  even : ∀ a, θ (-a) = θ a
  mapsToIdentity : ∀ a, ∀ l ∈ submoduleInProof_55 n, θ (a + l) = e (l.1 ⬝ᵥ l.2 + explicitBounds_7 a l) * θ a
  prodLeSum : ∃ c : FactorialCarrier n r → ℚ, ∀ a : Fin (2 * r) → ExplicitBoundsCarrier n,
    r ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b, e (c b + explicitBounds_7 (explicitBounds_9 b) (∑ j, a j)) * ∏ i,
        θ (a i + explicitBounds_9 b)

def SubmoduleCondition_25 (r : ℕ) (θ : ExplicitBoundsCarrier n → k) : Prop :=
  ∀ a, ∃ b, r • b ∈ submoduleInProof_55 n ∧ θ (a + b) ≠ 0

def explicitBounds_24 (m : ℕ) (e : ℚ → k) (θ : ExplicitBoundsCarrier n → k) (a : ExplicitBoundsCarrier n) (b : FactorialCarrier n m) :
    k :=
  e (explicitBounds_7 (explicitBounds_9 b) (m • a)) * θ (m • a + explicitBounds_9 b)

end ExplicitBounds.ThetaFunctions

namespace ExplicitBounds.ThetaFunctions

open Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def SubmoduleCondition_35 {k : Type} [Field k] (E : ℚ → k) (θ : ExplicitBoundsCarrier n → k) (g : k → k) (N : ℕ)
    (U : ExplicitBoundsCarrier n →ₗ[ℚ] ExplicitBoundsCarrier n) : Prop :=
  (∀ l ∈ submoduleInProof_55 n, U l ∈ submoduleInProof_55 n) ∧ ∀ a, N • a ∈ submoduleInProof_55 n →
    g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ submoduleInProof_55 n → g (E (explicitBounds_7 a b)) = E (explicitBounds_7 (U a) (U b))

end

end ExplicitBounds.ThetaFunctions

section
open ExplicitBounds.AbelianVarietyImpl ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediateFieldAlgebraicClosure_2} {e : algebraicClosureInProof →+* ℂ} {B : IrredInlCondition M}
    {w : B.X ⟶ B.X}
  {j : FinInProof (Fin g) →+ AdditiveOverSpecCarrier_2 B (e.comp (algebraMap M algebraicClosureInProof))} {σ : RingAut ℂ}

def _root_.ExplicitBounds.RingAutContinuousTheory.rootExplicitBounds {k : Type} [CommRing k] (s : Matrix (Fin g) (Fin g) ℤ)
    (a : (Fin g → k) × (Fin g → k)) :
    (Fin g → k) × (Fin g → k) := (s.map (↑) *ᵥ a.1, sᵀ.map (↑) *ᵥ a.2)

end ExplicitBounds.ThetaFunctions

end

namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k]

def IsPrimitiveRootCondition_2 (e : ℚ → k) : Prop := ∀ m : ℕ, (m : k) ≠ 0 → IsPrimitiveRoot (e (2 / m)) m

end ExplicitBounds.ThetaFunctions

namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
section

theorem evalIdentity_244 {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end

end ExplicitBounds.ThetaFunctions
