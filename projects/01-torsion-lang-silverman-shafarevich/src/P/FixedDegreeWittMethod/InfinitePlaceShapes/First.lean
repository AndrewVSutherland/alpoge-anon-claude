import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition3

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.RelativeForm
open Arithmetic.One (lead adjugateEqPerm)
open AbcStatement (ht)
open Fintype (card)

structure NumberFieldMatrixInfinitePlaceData (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  infinitePlaceInProof : InfinitePlace F → DepTauCardDepData (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → DepTauCardDepData (Fin s ⊕ Fin r)

structure ShapeOrderClsShapeData (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → DepTauCardDepData (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : DepTauCardDepData (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace NumberFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r)

def evalIff : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def logEvalIff : ℝ := Real.log d.evalIff

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.logEvalIff⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.logEvalIff⌉₊

def polynomialMvPolynomial_2 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    polynomialMvPolynomial_2 (j + 1) + (2 * polynomialMvPolynomial_2 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def sizeInProof_6 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def sizeInProof_7 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def existsSubalgebraAlgebraicIndependent (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.polynomialMvPolynomial_2 j + 3) * d.sizeInProof_6 j -
      d.T * d.sizeInProof_6 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.polynomialMvPolynomial_2 j * d.sizeInProof_7 j -
      d.polynomialMvPolynomial_2 (j - 1) * d.sizeInProof_7 j

end NumberFieldMatrixInfinitePlaceData

namespace NumberFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r) {φ : Type}

def fieldIdentity (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def factorialInProof_19 (b : Bool) : F := if b then ((d.evalIff : ℕ) : F)⁻¹ else 1

def matrixInProof_173 (ch : ShapeOrderClsShapeData s r φ) (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  matrixInProof_138 κ (d.u κ.real) * d.fieldIdentity (ch.π j) j *
    Matrix.diagonal fun k => d.factorialInProof_19 κ.real ^ d.size j k
end NumberFieldMatrixInfinitePlaceData

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def ComputableMatrixCondition (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, QuotOfSize ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def mulEqFactorial (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => ComputableMatrixCondition M τ p.1 p.2 else (M, 1)

def epsilonFinSumFinEquiv {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.adjugateEqPerm M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace NumberFieldMatrixInfinitePlaceData
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : NumberFieldMatrixInfinitePlaceData F s r) {φ : Type}

def matrixInProof_155 (ch : ShapeOrderClsShapeData s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  mulEqFactorial (d.matrixInProof_173 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def cardBound_3 (ch : ShapeOrderClsShapeData s r φ) : ShapeKindData s r φ :=
  ⟨d.first, ch.π, d.size, d.polynomialMvPolynomial_2, d.existsSubalgebraAlgebraicIndependent, ch.shape, ch.l₁⟩

def finrankEqLogHeight (ch : ShapeOrderClsShapeData s r φ) (e : ℕ) : IterateClass s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.factorialInProof_19
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.matrixInProof_155 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.matrixInProof_155 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.matrixInProof_155 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.matrixInProof_155 ch f j).2 i i) ^
          (d.T - 2 * d.polynomialMvPolynomial_2 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).valuationEqOne_2 d.D d.W *
          d.factorialInProof_19 (ch.shape f).real ^ d.existsSubalgebraAlgebraicIndependent j)

def clsInfinitePlace (ch : ShapeOrderClsShapeData s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.infinitePlaceInProof w) fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.infinitePlaceInProof w) j)

def clsMatrix (ch : ShapeOrderClsShapeData s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => epsilonFinSumFinEquiv w.1 (d.matrixInProof_173 ch (d.κ₁ w) j)
end NumberFieldMatrixInfinitePlaceData
end Arithmetic.FixedDegree
