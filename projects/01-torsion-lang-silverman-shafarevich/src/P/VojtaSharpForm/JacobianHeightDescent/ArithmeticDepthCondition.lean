module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.MvPolynomialEffectiveFormCondition
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.Tangent

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.One Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

section
variable {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]

def CoeffCondition_6 (w : Option Nat.Primes) (ε : ℝ) (x u : ι → ℚ) : Prop :=
  w.elim (∀ l, elimPadicNorm none (u l / x l) ≤ ε) fun q => IdealAbsNormCondition q x u

def ComputableFactorialCondition (x : ι → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (G : ℝ) : Prop :=
  ∃ o : Option Nat.Primes → ℝ, (Function.support o).Finite ∧ G ≤ ∑ᶠ w, o w ∧ ∀ w (C' : Matrix β κ ℚ) (C : Matrix β β ℚ),
    (∀ a, CoeffCondition_6 w 1 x ((C' * V + C * U) a)) → elimPadicNorm w C.det ≤ Real.exp (-o w)

def PolynomialNatDegreeCondition_2 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) (θ : κ → ℚ) : Prop :=
  ∀ w c, CoeffCondition_6 w 1 x (c ᵥ* V) → elimPadicNorm w (c ⬝ᵥ θ) ≤ w.elim ε fun _ => 1

def ArithmeticDepthCondition (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop := ∃ θ, θ ≠ 0 ∧ PolynomialNatDegreeCondition_2 x V ε θ

def MatrixDetCondition_3 (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ) : Prop :=
  ∃ e : Matrix κ κ ℚ, e.det ≠ 0 ∧ ∀ w i, CoeffCondition_6 w ε x ((e * V) i)

def matrixInProof_80 {F : Type} [Field F] (x : ι → F) (V : Matrix κ ι F) (I : κ → ι) : Matrix κ κ F :=
  Matrix.of fun a b => V a (I b) / x (I b)
end

def matrixEmpty (ι : Type) : Matrix Empty ι ℚ := 0

def PrimesMatrixCondition_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (x : ι → ℚ), (∀ l, x l ≠ 0) →
  (∃ M : Option Nat.Primes → Matrix ι ι ℚ, (Set.range M).Finite ∧ ∀ w, (M w).det ≠ 0 ∧
    ∀ u, CoeffCondition_6 w 1 x u ↔ ∀ l, elimPadicNorm w ((u ᵥ* M w) l) ≤ 1) ∧
  ∀ w ε u, (CoeffCondition_6 w ε x u → ∀ l, (elimPadicNorm w (x l) ≤ 1 → elimPadicNorm w (u l) ≤ w.elim ε fun _ => 1) ∧
      elimPadicNorm w (u l / x l) ≤ w.elim ε fun q => ((q : ℕ) : ℝ)) ∧
    ((∀ l, elimPadicNorm w (u l / x l) ≤ 1) → CoeffCondition_6 w 1 x u)

def CharZeroValuationSubringCondition_7 : Prop := ∀ (F ι κ : Type) [Field F] [Fintype ι] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ)
  (x : ι → F) (V : Matrix κ ι F), (∀ l, x l ≠ 0) → LinearIndependent F V.row →
    ∃ I, (matrixInProof_80 x V I).det ≠ 0 ∧ ∀ a l, w (((matrixInProof_80 x V I)⁻¹ * V) a l / x l) ≤ 1

def MatrixCondition_19 : Prop := (∀ (ι ι' κ κ' β β' : Type) [Fintype κ] [Fintype κ'] [Fintype β] [Fintype β'] [DecidableEq β]
    [DecidableEq β'] (x' : ι' → ℚ) (j : ι → ι') (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (V' : Matrix κ' ι' ℚ)
    (U' : Matrix β' ι' ℚ) (P : Matrix κ' κ ℚ) (Q : Matrix β' κ ℚ) (R : Matrix β' β' ℚ) (e : β' ≃ β) (G G' : ℝ), G' ≤ G →
    V'.submatrix id j = P * V → U'.submatrix id j = Q * V + R * U.submatrix e id → R.det ≠ 0 →
      ComputableFactorialCondition (x' ∘ j) V U G → ComputableFactorialCondition x' V' U' G') ∧
  ∀ (ι κ : Type) [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (G : ℝ),
    (ComputableFactorialCondition x V (matrixEmpty ι) G ↔ G ≤ 0) ∧ (ComputableFactorialCondition x (matrixEmpty ι) V G → FinitePlaceInfinitePlaceCondition x V G)

def MatrixLinearIndependentCondition_4 : Prop := ∀ (ι κ μ β : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq μ] [DecidableEq β]
  (x : ι → ℚ) (V : Matrix κ ι ℚ) (W : Matrix μ ι ℚ) (U : Matrix β ι ℚ) (G G' : ℝ), (∀ l, x l ≠ 0) →
  LinearIndependent ℚ (fromRows (fromRows V W) U).row → ComputableFactorialCondition x (fromRows V W) U G → ComputableFactorialCondition x V W G' →
    ComputableFactorialCondition x V (fromRows W U) (G + G' - 4 * (card κ + card μ + card β + 1 : ℕ) ^ 2)

def MatrixPrimesCondition_2 : Prop := ∀ (ι κ β : Type) [Fintype κ] [Fintype β] [DecidableEq β] (x : ι → ℚ) (V : Matrix κ ι ℚ)
  (U : Matrix β ι ℚ) (B : Matrix β β ℚ) (b : Option Nat.Primes → ℝ), B.det ≠ 0 → (Function.support b).Finite →
  (∀ w c c' y y', CoeffCondition_6 w 1 x (c ᵥ* V + y ᵥ* U) → CoeffCondition_6 w 1 x (c' ᵥ* V + y' ᵥ* U) →
    elimPadicNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (b w)) → ComputableFactorialCondition x V U (-(card β / 2 * ∑ᶠ w, b w) - card β ^ 2)

def SubmoduleCondition_12 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (ε : ℝ),
  (∀ l, x l ≠ 0) → LinearIndependent ℚ V.row → 0 < ε → ArithmeticDepthCondition x V ε ∨ MatrixDetCondition_3 x V (12 ^ card κ / ε)

def MatrixExpCondition_3 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ)
  (G Λ : ℝ), (∀ l, x l ≠ 0) → 0 ≤ Λ → PolynomialNatDegreeCondition_2 x V (Real.exp Λ) θ → ¬ ComputableFactorialCondition x (matrixEmpty ι) V G → ∀ I,
  (matrixInProof_80 x V I).det ≠ 0 → logHeight ((matrixInProof_80 x V I)⁻¹ *ᵥ θ) ≤ G + 2 * ∑ l, logHeight₁ (x l) + Λ + card κ ^ 2

def PrimesPadicValRatCondition : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℚ) (R : ℕ), ∃ S : Finset Nat.Primes,
  (∀ q ∉ S, ∀ l, |padicValRat q (x l)| ≤ R) ∧ R * ∑ q ∈ S, Real.log (q : ℕ) ≤ 2 * ∑ l, logHeight₁ (x l)

def MatrixConditionSubmoduleCondition_2 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → MatrixCondition_19
def SubmoduleConditionCondition_34 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → PrimesMatrixCondition_2 → MatrixLinearIndependentCondition_4
def SubmoduleConditionCondition_37 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → MatrixPrimesCondition_2
def LiftBoundConditionCondition : Prop := PlaceDeterminants.NumberFieldPlaceCondition → PrimesMatrixCondition_4 → PrimesMatrixCondition_2 → CharZeroValuationSubringCondition_7 → SubmoduleCondition_12
def ArithmeticDepthCondition_2 : Prop := PlaceDeterminants.NumberFieldPlaceCondition → PrimesMatrixCondition_2 → MatrixExpCondition_3

end Arithmetic.V.SharpForm
