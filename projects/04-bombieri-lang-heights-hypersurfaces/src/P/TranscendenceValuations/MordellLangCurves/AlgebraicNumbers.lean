import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace GrpAlgebraicClosureTheory
abbrev AlgebraicNumbersImpl : Type := AlgebraicClosure ℚ

def PushLamCondition {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure filterInProof_11 (Ω : Type) [Field Ω] [Algebra AlgebraicNumbersImpl Ω] where
  S : IntermediateField AlgebraicNumbersImpl Ω
  K : IntermediateField AlgebraicNumbersImpl Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  hIff_2 : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  supportMemIdeal : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation AlgebraicNumbersImpl Ω Ω) (i : ι),
    AlgebraicIndependent AlgebraicNumbersImpl y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin AlgebraicNumbersImpl (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure PrimesPminLogPminData {Ω : Type} [Field Ω] [Algebra AlgebraicNumbersImpl Ω] (H : filterInProof_11 Ω) where
  f : AlgebraicNumbersImpl[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def oneLeFderiv {Ω : Type} [Field Ω] [Algebra AlgebraicNumbersImpl Ω] (f : AlgebraicNumbersImpl[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def AlgebraicIndependentCondition_4 (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def MvPolynomialInlCarrier {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → AlgebraicNumbersImpl) : Prop :=
  ∃ P : MvPolynomial ι AlgebraicNumbersImpl, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def fixedFieldMemIcc (f : AlgebraicNumbersImpl[X]) (x : AlgebraicNumbersImpl) (n : ℕ) : AlgebraicNumbersImpl := (fun a => f.eval a)^[n] x
def InjectiveCondition_10 (f : AlgebraicNumbersImpl[X]) (x : AlgebraicNumbersImpl) : Prop := Function.Injective (fixedFieldMemIcc f x)

def ReadCondition {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def ProjectiveVarietiesCondition {I : Type} (w : I → AlgebraicNumbersImpl) : Prop :=
  ∃ (r : ℕ) (β : Fin r → AlgebraicNumbersImpl) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def IsNeronIsProperCondition (f g : AlgebraicNumbersImpl[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : AlgebraicNumbersImpl) (m n : I → ℕ),
  InjectiveCondition_10 f x → InjectiveCondition_10 g y → Tendsto m U atTop → Tendsto n U atTop →
  MvPolynomialInlCarrier U ![fun t => fixedFieldMemIcc f x (m t), fun t => fixedFieldMemIcc g y (n t)] → ReadCondition U m n

def AlgebraicIndependentIntermediate {ι : Type} (f : ι → AlgebraicNumbersImpl[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → AlgebraicNumbersImpl)
  (n : ι → I → ℕ), (∀ i ∈ s, InjectiveCondition_10 (f i) (x i) ∧ Tendsto (n i) U atTop) →
  MvPolynomialInlCarrier U (fun i : {i // i ∈ s} => fun t => fixedFieldMemIcc (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', ReadCondition U (n i) (n j)) ∧ MvPolynomialInlCarrier U (fun i : {i // i ∈ s'} => fun t => fixedFieldMemIcc (f i.1) (x i.1) (n i.1 t))
end GrpAlgebraicClosureTheory
