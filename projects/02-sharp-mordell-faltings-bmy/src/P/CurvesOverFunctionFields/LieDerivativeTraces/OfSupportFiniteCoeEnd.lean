import Mathlib

noncomputable section

namespace Arithmetic.FunctionFieldCurves.LieDerivativeTraces

open Module
open scoped Classical

variable {k A V B ι : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V] {r : ℕ}

def LinearMapRangeCondition_2 (E : A →ₗ[k] V) : Prop := Module.Finite k (LinearMap.range E)

def linearMapTrace (E : End k A) : k :=
  LinearMap.trace k (LinearMap.range E) (E.restrict fun x _ => LinearMap.mem_range_self E x)

def OfSupportFiniteCoeCondition_2 (p : A →ₗ[k] V) (s : V →ₗ[k] A) : Prop := LinearMapRangeCondition_2 (.id - s ∘ₗ p) ∧ LinearMapRangeCondition_2 (.id - p ∘ₗ s)

def ofSupportFiniteCoe_2 (p : A →ₗ[k] V) (s : V →ₗ[k] A) (T : End k A) (U : End k V) : k :=
  linearMapTrace ((.id - s ∘ₗ p) ∘ₗ T) + linearMapTrace (p ∘ₗ T ∘ₗ s - U)

def valuationSubringInProof_2 (j : ℕ) : ℤ := -((j : ℤ) + 1)

def ofSupportFiniteCoe (n : ℤ) : ℤ := 6 * n ^ 2 - 6 * n + 1

variable (k A B) in
structure EvenAevalIdentityValuationData where
  c : B → ℤ → A →ₗ[k] k
  t : B → ℤ → A
  fin : ∀ f, (Function.support fun x : B × ℕ => c x.1 (valuationSubringInProof_2 x.2) f).Finite
  dual : ∀ β i j, c β i (t β j) = if i = j then 1 else 0

namespace EvenAevalIdentityValuationData
variable (Y : EvenAevalIdentityValuationData k A B)

def mNePolynomial : A →ₗ[k] B × ℕ →₀ k where
  toFun f := .ofSupportFinite _ (Y.fin f)
  map_add' f g := by ext x; simp [Finsupp.ofSupportFinite_coe]
  map_smul' a f := by ext x; simp [Finsupp.ofSupportFinite_coe]

theorem valuationSubringIdentity (f : A) (x : B × ℕ) : Y.mNePolynomial f x = Y.c x.1 (valuationSubringInProof_2 x.2) f := rfl

def G (β : B) (i : ℤ) (f : A) : Prop := ∀ l < i, Y.c β l f = 0

def m (T : End k A) (β : B) (j l : ℤ) : k := Y.c β j (T (Y.t β l))

def detEqFromCols (T : End k A) : End k (B × ℕ →₀ k) :=
  Finsupp.linearCombination k fun x => (Y.mNePolynomial (T (Y.t x.1 (valuationSubringInProof_2 x.2)))).filter fun y => y.1 = x.1

def rankLeMinpoly (s : (B × ℕ →₀ k) →ₗ[k] A) (T : End k A) : k := ofSupportFiniteCoe_2 Y.mNePolynomial s T (Y.detEqFromCols T)

def OfSupportFiniteCoeCondition (T : End k A) (D : Finset B) (N : ℕ) : Prop :=
  (∀ β i f, Y.G β i f → Y.G β (i - N) (T f)) ∧ ∀ β ∉ D, ∀ f, Y.G β 0 f → Y.G β 0 (T f)

structure PermEquivPermData (n : ℤ) (T : End k A) (α : B → ℤ → k) : Prop where
  indicatorIdentity : ∃ D N, Y.OfSupportFiniteCoeCondition T D N
  entry : ∀ β j l, Y.m T β j l = α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k)
  fin : (Function.support fun x : B × ℕ => α x.1 (valuationSubringInProof_2 x.2)).Finite

structure MaxCandidateOrderCondition (n : ℤ) (argInProof_2 : Finset B) (Γ : Submodule k A) (π : ι → B) (D : Finset ι) (e : ι → ℕ → A)
    (q : Fin r → A) : Prop where
  pos : 1 ≤ n
  inj : Set.InjOn π D
  off : ∀ x ∈ D, π x ∉ argInProof_2
  low : ∀ f, (∀ β ∈ argInProof_2, Y.G β (1 - n) f) → f ∈ Γ
  up : ∀ f ∈ Γ, ∀ β ∈ argInProof_2, Y.G β (-n) f
  free : LinearIndependent k q
  span : ∀ f, f ∈ Submodule.span k (Set.range q) ↔ f ∈ Γ ∧ ∀ β ∉ argInProof_2, Y.G β 0 f
  pole : ∀ x ∈ D, ∀ j, e x j ∈ Γ ∧ ∀ β ∉ argInProof_2, ∀ i, Y.c β (valuationSubringInProof_2 i) (e x j) = if β = π x ∧ i = j then 1 else 0
  approx : ∀ v : B × ℕ →₀ k, ∃ f, ∀ y : B × ℕ, y.1 ∉ D.image π → Y.mNePolynomial f y = v y

end EvenAevalIdentityValuationData

def castGtDistinct (α α' : B → ℤ → k) : k := ∑ᶠ x : B × ℕ,
  ((x.2 : k) ^ 3 - x.2) * (α x.1 (1 - x.2) * α' x.1 (1 + x.2) - α' x.1 (1 - x.2) * α x.1 (1 + x.2))

def MatrixRangeCondition_2 (c : ι → ℤ → A → k) (T : A → A) (n : ℤ) (a : ι → k) (D : Finset ι) (N : ℕ) (e : ι → ℕ → A)
    (q : Fin r → A) (τ : k) : Prop := ∃ m : Matrix (Fin r) (Fin r) k,
  (∀ i, T (q i) = ∑ j, m i j • q j + ∑ x ∈ D, ∑ j ∈ Finset.range N, c x (valuationSubringInProof_2 j) (T (q i)) • e x j) ∧
    τ = m.trace + ∑ x ∈ D, ∑ j ∈ Finset.range N, (c x (valuationSubringInProof_2 j) (T (e x j)) - a x * ((valuationSubringInProof_2 j + n : ℤ) : k))

def LinearIndependentSubmoduleCondition (k : Type) {A : Type} [Field k] [AddCommGroup A] [Module k A] {r : ℕ} (q : Fin r → A)
    (W : Submodule k A) : Prop := LinearIndependent k q ∧ Submodule.span k (Set.range q) = W

end Arithmetic.FunctionFieldCurves.LieDerivativeTraces
