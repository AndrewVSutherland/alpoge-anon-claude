import P.TranscendenceValuations.ErgodicHeights.Quantitative

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial DynamicalSetting EqvSymCondition

section forms
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def Regular {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def GeneralType : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)
end forms

section existsSubalgebraDistCondition
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def ReadCondition (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev Pt (N d n : ℕ) (Ω : Type) : Type := LstSubgroupCondition N d ⊕ Fin n × Fin (N + 1) → Ω
def Pt.f (p : Pt N d n Ω) : LstSubgroupCondition N d → Ω := fun i => p (.inl i)
def Pt.γ (p : Pt N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def existsSubalgebraDistCondition (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (Pt N d n Ω) :=
  {p | p.f ∈ mvPolynomialMatrix N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, ReadCondition (p.γ v) (p.γ w) → v = w) ∧ ∀ v, ReadCondition (eNNRealIdentity p.f (p.γ v)) (p.γ (Φ v))}
def subgroupEquiv_2 (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def subsemiringDep (A : Subgroup (Equiv.Perm (Fin n))) (p q : Pt N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, eNNRealIdentity q.f (g x) = g (eNNRealIdentity p.f x)) ∧ ∀ v, ReadCondition (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def logBound_13 (A : Subgroup (Equiv.Perm (Fin n))) (p : Pt N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | subsemiringDep A p (σ ∘ p)})
def FilterCondition (Φ : Fin n → Fin n) (p : Pt N d n Ω) : Prop :=
  p ∈ existsSubalgebraDistCondition N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ existsSubalgebraDistCondition N d k Φ, eval q P = 0
def OrderReductionHypotheses (C μ : ℕ) (f : LstSubgroupCondition N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ subgroupEquiv_2 Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ existsSubalgebraDistCondition N d Ω Φ, p.f = f → ∀ K ≤ logBound_13 k A p, K.relfinrank (logBound_13 k A p) ∈ Set.Icc 1 μ → GeneralType k K
end existsSubalgebraDistCondition

def ForAllDataInProof (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def IsAlgClosedCharZeroCondition_26 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (existsSubalgebraDistCondition N d k Φ).Nonempty → Irred (existsSubalgebraDistCondition N d k Φ) (existsSubalgebraDistCondition N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : Pt N d n Ω), FilterCondition k Φ p ∧ AlgebraicIndependent k p.f
def ForAllDataFilterConditionCondition : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, ForAllDataInProof fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : Pt N d n Ω),
  FilterCondition k Φ p → GeneralType k (logBound_13 k ⊥ p) ∧ Algebra.trdeg k (logBound_13 k ⊥ p) + (N + 1) ^ 2 = Fintype.card (LstSubgroupCondition N d)
def IsAlgClosedCharZeroCondition_29 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : Pt N d n Ω),
    FilterCondition k Φ p ∧ (logBound_13 k (subgroupEquiv_2 Φ) p).FG ∧ ¬ GeneralType k (logBound_13 k (subgroupEquiv_2 Φ) p)
def HyperbolicImpl : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (LstSubgroupCondition N d) ℤ), Ψ ≠ 0 ∧
  ForAllDataInProof fun k Ω _ _ _ => ∀ f : LstSubgroupCondition N d → Ω, aeval f Ψ ≠ 0 → OrderReductionHypotheses k C μ f
def ForAllDataOrderReductionHypotheses : Prop := ∀ d μ, 2 ≤ d → ∃ C, ForAllDataInProof fun k Ω _ _ _ => ∀ f : LstSubgroupCondition 1 d → Ω, ¬ MvPolynomialIsHomogeneousCondition_59 f → OrderReductionHypotheses k C μ f
def IsAlgClosedCharZeroCondition : Prop := ∀ d μ, 2 ≤ d → ∃ C, ForAllDataInProof fun k Ω _ _ _ => ∀ f : LstSubgroupCondition 1 d → Ω, OrderReductionHypotheses k C μ f
def ForAllDataPolynomialCondition : Prop := ForAllDataInProof fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (GeneralType k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def QuantitativeImpl : Prop := IsAlgClosedCharZeroCondition_26 ∧ ForAllDataFilterConditionCondition ∧ IsAlgClosedCharZeroCondition_29 ∧ HyperbolicImpl ∧ ForAllDataOrderReductionHypotheses

end GT
