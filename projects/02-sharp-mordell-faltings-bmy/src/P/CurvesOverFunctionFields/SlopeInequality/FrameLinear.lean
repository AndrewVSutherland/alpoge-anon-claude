import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct
import P.CurvesOverFunctionFields.PlacesAndReductionData.ParRed

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

section Linear
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

def box (U : Submodule k V) (U' : Submodule k V') : Submodule k (V ⊗[k] V') :=
  Submodule.map₂ (TensorProduct.mk k V V') U U'

variable (k) in
def sumsImpl (A : Set V) (A' : Set V') : AddSubgroup (V ⊗[k] V') :=
  .closure (Set.image2 (fun v v' => v ⊗ₜ[k] v') A A')

def tailGt (ν : V → ℝ≥0) (W : Submodule k V) : Set V := {v | v ∈ W ∧ ν v ≤ 1}

def expLenTailGt (b : Valuation k ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0) (W : Submodule k V) (W' : Submodule k V') :
    V ⊗[k] V' → ℝ≥0 := expLen b (Set.image2 (fun v v' => v ⊗ₜ[k] v') (tailGt ν W) (tailGt ν' W'))

end Linear

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def idealIdentity (D : Derivation k F F) (i : ℕ) : F ⊗[k] F →ₗ[k] F :=
  LinearMap.mul' k F ∘ₗ LinearMap.lTensor F ((D : F →ₗ[k] F) ^ i)

def valuationBound_4 (D : Derivation k F F) (i : ℕ) : Submodule k (F ⊗[k] F) := ⨅ j < i, LinearMap.ker (idealIdentity D j)

def SSImpl (X : Frame k F) (a b : ℤ) (i : ℕ) : Submodule k (F ⊗[k] F) := box (X.R a 0) (X.R b 0) ⊓ valuationBound_4 X.D i

def detLog (P : PlaceImpl k F) (n : ℤ) : Submodule k F := .span k {f | P.oneLeFinrank n f}

def MatrixCondition_6 (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop :=
  ∀ e ∈ box ⊤ (X.R b 0) ⊓ valuationBound_4 X.D i, e ∈ Submodule.span F (SSImpl X a b i : Set (F ⊗[k] F))

def FullImpl (X : Frame k F) (a b : ℤ) (i : ℕ) : Prop := (SSImpl X a b i).map (idealIdentity X.D i) = X.R (a + b + i) 0

def ValuationIdentityAevalIffCondition (y : PlaceImpl k F) (d : Derivation ℤ k k) (a : Derivation ℤ F F) : Prop :=
  RedAlgebraMapMapAlgebraMapOnFunData d a ∧ y.valuationIdentity (a y.aevalIff_4) = -1 ∧ ∀ P : PlaceImpl k F, P ≠ y → P.oneLeFinrank 0 (a P.aevalIff_4)

def CondSuccCondition (b : Valuation k ℝ≥0) (m : Valuation F ℝ≥0) (ξ : F) (ρ : ℝ≥0) (n : ℕ) : Set F :=
  {a | ∃ α : ℤ →₀ k, (∀ j, b (α j) ≤ ρ ^ j.natAbs) ∧ m (a - α.sum fun j e => e • ξ ^ j) ≤ ρ ^ n}

def sumsTailGt (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : Set (F ⊗[k] F) :=
  {s | s ∈ sumsImpl k (tailGt (sSupInProof X a b) (X.R a 0)) (tailGt (sSupInProof X a' b) (X.R a' 0)) ∧ s ∈ valuationBound_4 X.D i}

def logInProof (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) : ℝ := drop (sSupInProof X (a + a' + i) b)
  (adjoinRootMaximalIdeal (expLenTailGt b (sSupInProof X a b) (sSupInProof X a' b) (X.R a 0) (X.R a' 0)) (idealIdentity X.D i) (SSImpl X a a' i)) (X.R (a + a' + i) 0)

structure LenSubfieldCondition (X : Frame k F) (b : Valuation k ℝ≥0) (a a' : ℤ) (i : ℕ) {r : ℕ} (e : Fin r → F)
    (c : Fin r → k) : Prop where
  span : Submodule.span k (Set.range e) = X.R (a + a' + i) 0
  on : UnivSupCondition b (sSupInProof X (a + a' + i) b) e
  size : ∀ l, c l ≠ 0 ∧ b (c l) ≤ 1
  lead : ∀ l, ∃ s ∈ sumsTailGt X b a a' i, idealIdentity X.D i s = c l • e l

structure FrameDerivationCondition_2 (X : Frame k F) where
  Φ : Type
  G : Type
  [frameInProof_117 : Field Φ]
  [frameInProof_111 : Field G]
  [frameInProof_119 : Algebra k Φ]
  [hBallGt : Algebra k G]
  [alg : Algebra Φ G]
  [towerImpl : IsScalarTower k Φ G]
  [aevalEqAlgebraMap : IrreducibleSubmoduleCondition Φ G]
  i : F →ₐ[k] Φ
  j : F →ₐ[k] G
  Y : Frame Φ G
  isAlgebraicAdjoin : ∀ c : Φ, ∃ p : Polynomial F, p ≠ 0 ∧ p.eval₂ i.toRingHom c = 0
  genusIdentity : genusImpl Φ G = genusImpl k F
  inj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Φ G) j)
  frame : Y.x = j X.x ∧ ∀ f, Y.D (j f) = j (X.D f)
  maximalIdealEqLog : ∀ P' : PlaceImpl Φ G, (∃ P : PlaceImpl k F, ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f) ∨ ∀ f, P'.oneLeFinrank 0 (j f)
  above : ∀ P : PlaceImpl k F, ∃! P' : PlaceImpl Φ G, ∀ f, P'.valuationIdentity (j f) = P.valuationIdentity f
  aevalEqPolynomial : ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F), RedAlgebraMapMapAlgebraMapOnFunData d a →
    ∃ (a' : Derivation ℤ Φ Φ) (A : Derivation ℤ G G), RedAlgebraMapMapAlgebraMapOnFunData a' A ∧ (∀ f, a' (i f) = i (a f)) ∧ ∀ f, A (j f) = j (a f)

attribute [instance] FrameDerivationCondition_2.frameInProof_117 FrameDerivationCondition_2.frameInProof_111 FrameDerivationCondition_2.frameInProof_119 FrameDerivationCondition_2.hBallGt FrameDerivationCondition_2.alg FrameDerivationCondition_2.towerImpl FrameDerivationCondition_2.aevalEqAlgebraMap

namespace FrameDerivationCondition_2
variable {X : Frame k F} (Q : FrameDerivationCondition_2 X)

def ι : F ⊗[k] F →ₐ[k] Q.G := Algebra.TensorProduct.productMap ((IsScalarTower.toAlgHom k Q.Φ Q.G).comp Q.i) Q.j

def HermiteCondition (P' : PlaceImpl Q.Φ Q.G) (P : PlaceImpl k F) : Prop := ∀ f, P'.valuationIdentity (Q.j f) = P.valuationIdentity f

def AlgebraMapCondition_6 (P' : PlaceImpl Q.Φ Q.G) : Prop := ∀ f, P'.oneLeFinrank 0 (Q.j f)

def ZModRangeCondition (Δ : PlaceImpl Q.Φ Q.G) : Prop := Q.AlgebraMapCondition_6 Δ ∧ ∀ f, Δ.val (Q.j f) = Q.i f

def KeepCondition (a : Derivation ℤ F F) (a' : Derivation ℤ Q.Φ Q.Φ) (A : Derivation ℤ Q.G Q.G) : Prop :=
  RedAlgebraMapMapAlgebraMapOnFunData a' A ∧ (∀ f, a' (Q.i f) = Q.i (a f)) ∧ ∀ f, A (Q.j f) = Q.j (a f)

def LeadInlCarrier (Δ : PlaceImpl Q.Φ Q.G) (a b : ℤ) (i : ℕ) : Prop := ∀ P' : PlaceImpl Q.Φ Q.G, ∃ s ∈ SSImpl X a b i, s ≠ 0 ∧
  P'.valuationIdentity (Q.ι s) + (b • Q.Y.K + -Finsupp.single Δ (i : ℤ) : EqnLocallyOpensToBaseData Q.Φ Q.G) P' = 0

end FrameDerivationCondition_2

def FrameCondition_12 (p : ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], Prop) :
    Prop := ∀ (k V V' : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V'], p k V V'

def AlgebraMapCondition (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F), p k F X

def FrameGenusCondition_6 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F), FrameDerivationCondition_2 X → Prop) :
    Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] (X : Frame k F), 2 ≤ genusImpl k F →
  ∀ Q : FrameDerivationCondition_2 X, p k F X Q

end Arithmetic.FunctionFieldCurves.SlopeInequality
