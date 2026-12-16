module
public import Mathlib

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace AlgebraicFunctionFields.V

section
variable (k F : Type) [Field k] [Field F] [Algebra k F]

class submoduleInProof_4 : Prop where
  ex : ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F

def valuationSubringInProof := {v : Valuation F ℤᵐ⁰ //
  Function.Surjective v ∧ ∀ a : k, a ≠ 0 → v (algebraMap k F a) = 1}

abbrev Dv := valuationSubringInProof k F →₀ ℤ

variable {k F}

def valuationSubringInProof.valuationIdentity (P : valuationSubringInProof k F) (f : F) : ℤ := -WithZero.log (P.1 f)

abbrev mvPolynomialEqAeval (P : valuationSubringInProof k F) : Dv k F := Finsupp.single P 1

open Classical in
def valuationSubringInProof.ev (P : valuationSubringInProof k F) (f : F) : k :=
  if h : ∃ a : k, P.1 (f - algebraMap k F a) < 1 then h.choose else 0

def valuationSubringInProof.u (P : valuationSubringInProof k F) : F := (P.2.1 (WithZero.exp (-1))).choose

variable (k) in
open Classical in
def natDegreeBound (f : F) : Dv k F :=
  if h : (Function.support fun P : valuationSubringInProof k F => P.valuationIdentity f).Finite then
    Finsupp.ofSupportFinite _ h else 0

variable (k F) in
def submoduleInProof_244 : Submodule ℤ (Dv k F) := .span ℤ (Set.range (natDegreeBound k : F → Dv k F))

def AdImpl (D : Dv k F) : Submodule k (valuationSubringInProof k F → F) where
  carrier := {α | ∀ P, P.1 (α P) ≤ WithZero.exp (D P)}
  add_mem' ha hb P := Valuation.map_add_le _ (ha P) (hb P)
  zero_mem' P := by simp
  smul_mem' c α ha P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, P.2.2 c hc] using ha P

def pImpl (D : Dv k F) : Submodule k F := (AdImpl D).comap (LinearMap.pi fun _ => LinearMap.id)

def canonicalHeights_2 (D : Dv k F) : ℕ := finrank k (pImpl D)

variable (k F) in
def GenusImpl (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : Dv k F, N ≤ D.degree → (canonicalHeights_2 D : ℤ) + g = D.degree + 1

variable (k F) in
open Classical in
def genusImpl : ℕ := if h : ∃ g, GenusImpl k F g then h.choose else 0

structure ValuationSubringConstKillKData (ω : (valuationSubringInProof k F → F) →ₗ[k] k) (W : Dv k F) : Prop where
  const : ∀ f : F, ω (fun _ => f) = 0
  kill : ∀ D : Dv k F, (∀ α ∈ AdImpl D, ω α = 0) ↔ D ≤ W

def BaseBaseIsAlgebraicYData (W : Dv k F) : Prop :=
  ∀ D : Dv k F, (canonicalHeights_2 D : ℤ) + genusImpl k F = D.degree + 1 + canonicalHeights_2 (W - D)

def ValuationSubringValuationIdentity (d : Derivation k F F) (W : Dv k F) : Prop := ∀ P : valuationSubringInProof k F, W P = -P.valuationIdentity (d P.u)

end

@[ext] structure EncPrimrecCondition (k F k' E : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field E]
    [Algebra k' E] where
  φ : F →+* E
  σ : k ≃+* k'
  comm : ∀ a, φ (algebraMap k F a) = algebraMap k' E (σ a)

section
variable {k F k' E k'' G : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field E] [Algebra k' E]
  [Field k''] [Field G] [Algebra k'' G]

def EncPrimrecCondition.comp (n : EncPrimrecCondition k' E k'' G) (m : EncPrimrecCondition k F k' E) : EncPrimrecCondition k F k'' G :=
  ⟨n.φ.comp m.φ, m.σ.trans n.σ, fun a => by simp [m.comm, n.comm]⟩

instance : Monoid (EncPrimrecCondition k F k F) where
  mul := EncPrimrecCondition.comp
  one := ⟨RingHom.id F, RingEquiv.refl k, fun _ => rfl⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

def EncPrimrecCondition.natDegreeNeEval {E : Type} [Field E] [Algebra k E] (φ : F →ₐ[k] E) : EncPrimrecCondition k F k E :=
  ⟨φ, RingEquiv.refl k, φ.commutes⟩

def EncPrimrecCondition.asIdealEqP (m : EncPrimrecCondition k F k' E) : ℕ := finrank m.φ.fieldRange E

def EncPrimrecCondition.Over (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) (P : valuationSubringInProof k F) : Prop :=
  ∀ f, Q.1 (m.φ f) ≤ 1 ↔ P.1 f ≤ 1

def EncPrimrecCondition.finrankBound [Nonempty (valuationSubringInProof k F)] (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) : valuationSubringInProof k F :=
  Classical.epsilon (m.Over Q)

def EncPrimrecCondition.e [Nonempty (valuationSubringInProof k F)] (m : EncPrimrecCondition k F k' E) (Q : valuationSubringInProof k' E) : ℤ := Q.valuationIdentity (m.φ (m.finrankBound Q).u)

def EncPrimrecCondition.CharZeroMvPolynomialCondition_2 [Nonempty (valuationSubringInProof k F)] (m : EncPrimrecCondition k F k' E) : Prop := ∀ Q, m.e Q = 1

def EncPrimrecCondition.push [Nonempty (valuationSubringInProof k F)] (m : EncPrimrecCondition k F k' E) : Dv k' E →ₗ[ℤ] Dv k F :=
  Finsupp.lmapDomain ℤ ℤ m.finrankBound

def EncPrimrecCondition.pull [Nonempty (valuationSubringInProof k F)] (m : EncPrimrecCondition k F k' E) : Dv k F →ₗ[ℤ] Dv k' E :=
  Finsupp.linearCombination ℤ fun P => ∑ᶠ (Q) (_ : m.finrankBound Q = P), m.e Q • mvPolynomialEqAeval Q

def EncPrimrecCondition.dNotMemAdjoin (m : EncPrimrecCondition k F k' E) (f : E) : F :=
  letI := m.φ.toAlgebra
  Algebra.norm F f

end

end AlgebraicFunctionFields.V

end
