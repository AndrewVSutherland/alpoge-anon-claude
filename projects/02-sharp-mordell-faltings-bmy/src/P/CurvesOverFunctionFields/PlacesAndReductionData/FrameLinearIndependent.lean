import P.CurvesOverFunctionFields.PlacesAndReductionData.Regular

noncomputable section

namespace Arithmetic.ModuliHeights.ArithmeticActionCondition

open FunctionFieldCurves LieDerivativeTraces
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def pderivDivisibility (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def AevalNormCondition (n : ℤ) (y : PlaceImpl k F) (q : F) : Prop := y.oneLeFinrank (1 - n * X.K y) q

def formallySmoothIsLocalRing (n : ℕ) : Set (PlaceImpl k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), LinearIndependentSubmoduleCondition k e (X.R n 0) ∧ AevalNormCondition X (wt n r) y (pderivDivisibility X.D e)}

def pts (T : Finset (PlaceImpl k F)) : EqnLocallyOpensToBaseData k F := ∑ y ∈ T, Finsupp.single y 1

def normLePadicAlgCl (S : Set (PlaceImpl k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (PlaceImpl k F), ↑T ⊆ S ∧ X.R 3 (-pts T) = k ∙ q}

def mvPolynomialGtBit (S : Set (PlaceImpl k F)) : Set k := {c | ∃ q ∈ normLePadicAlgCl X S, ∃ q' ∈ normLePadicAlgCl X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬AevalNormCondition X 3 y q' ∧ ¬AevalNormCondition X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure SrcSubMembershipConstSrcData (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : PlaceImpl k F → PlaceImpl k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  aevalEqPolynomial : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).valuationIdentity u = X.K P ∧ ∀ f, (π P).valuationIdentity (j f) = P.valuationIdentity f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.valuationIdentity u = 0 ∧ ∀ f, P'.valuationIdentity (j f) = 0
  val : ∀ P f, P.oneLeFinrank 0 f → (π P).val (j f) = i (P.val f)
  formsImpl : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def NumberFieldSmoothCurveCondition_12 (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (PlaceImpl k F → PlaceImpl k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field k'] [Field F'] [Algebra k' F']
    [IrreducibleSubmoduleCondition k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : PlaceImpl k F → PlaceImpl k' F')
    (u : F'), SrcSubMembershipConstSrcData X X' i j π u → p k F k' F' X X' i π

def SubmoduleSystemBasisSubmoduleRetData (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : IrreducibleSubmoduleCondition k₀ F₀) (j : F₀ →+* F), AlgebraMapSubmoduleCondition (algebraMap k₀ k) j

end Arithmetic.ModuliHeights.ArithmeticActionCondition
