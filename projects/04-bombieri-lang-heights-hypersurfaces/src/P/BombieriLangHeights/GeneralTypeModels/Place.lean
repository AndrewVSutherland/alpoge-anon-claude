import Mathlib

noncomputable section

open Polynomial Finset Function
open scoped Classical

namespace Arithmetic.MinimalPeriodExistsTheory

structure lamInProof {L : Type} [Field L] (v : AbsoluteValue L ℝ) : Prop where
  hyperfilterNeMul : IsNonarchimedean v
  nat : ∀ m : ℕ, m ≠ 0 → v (m : L) = 1

section Points
variable {L ι : Type} [Field L] [Fintype ι] (v : AbsoluteValue L ℝ) (B : ι → L)

def valuationEqOne_2 (r : ι → L) (z : L) : L := ∑ p, r p / (z - B p)
def localizationAwayMap (z : L) : ℝ := ⨅ p, v (z - B p)
def MatrixDerivationCondition (r : ι → L) (κ : ℝ) : Prop := ∀ z, (∀ p, z ≠ B p) → v (valuationEqOne_2 B r z) * localizationAwayMap v B z ^ 2 ≤ κ
def PointsCondition_7 (β : ι → L) : Prop := ∀ p q, v (β p - β q) ≤ v (B p - B q)
end Points

def matrixCons_5 {L : Type} [Field L] {e : ℕ} (f : L[X]) (g : Fin e → L[X]) : L :=
  (Matrix.of fun (i j : Fin (e + 2)) =>
    ((Fin.cons (1 - derivative f) (Fin.cons (f - X * derivative f) g : Fin (e + 1) → L[X]) :
      Fin (e + 2) → L[X]) i).coeff j).det

structure FinSubfieldOverData (L : Type) [Field L] (e n : ℕ) where
  f : L[X]
  x : ZMod n → L
  pos : 1 ≤ e
  two : 2 ≤ n
  deg : f.natDegree = e + 1
  inj : Injective x
  step : ∀ a, f.eval (x a) = x (a + 1)

namespace FinSubfieldOverData
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : FinSubfieldOverData L e n)

def aevalEqPolynomial (a : ZMod n) : L := (derivative Z.f).eval (Z.x a)
def finInf : L := ∏ a, Z.aevalEqPolynomial a
def TangentImpl (g : L[X]) (β : ZMod n → L) : Prop :=
  g.natDegree ≤ e + 1 ∧ ∀ a, β (a + 1) = g.eval (Z.x a) + Z.aevalEqPolynomial a * β a
def homogeneousComponentMemV (S : Finset (ZMod n)) : L := ∏ a ∈ S, ∏ b ∈ S with a.val < b.val, (Z.x a - Z.x b)
def sumMemSubmodule_2 (p : ZMod n × Finset (ZMod n)) : Finset (ZMod n) := ((univ \ p.2).erase p.1).erase (p.1 + 1)
def valuationEqAlgebraMap (p : ZMod n × Finset (ZMod n)) : L := Z.homogeneousComponentMemV p.2 * ∏ t ∈ sumMemSubmodule_2 p, Z.aevalEqPolynomial t
end FinSubfieldOverData

def zMod_104 (e n : ℕ) [NeZero n] : Finset (ZMod n × Finset (ZMod n)) :=
  {p | #p.2 = e + 1 ∧ p.1 ∉ p.2 ∧ p.1 + 1 ∉ p.2}
def GenusBoxCondition (e n : ℕ) [NeZero n] (S : Finset (ZMod n)) : Prop :=
  (0, S) ∈ zMod_104 e n ∧ (Even n → ∃ j ∈ S, j + (n / 2 : ℕ) ∈ S)
def expBound (e n : ℕ) [NeZero n] : ℕ := #(zMod_104 e n) * (n + 1)

namespace FinSubfieldOverData
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : FinSubfieldOverData L e n) (v : AbsoluteValue L ℝ)

def aevalIdentity_4 (S : Finset (ZMod n)) : L :=
  (∏ j, Z.valuationEqAlgebraMap (j, S.image (· + j))) * (1 - Z.finInf⁻¹) ^ (n - (e + 3))
def existsMatrixTrace (S : Finset (ZMod n)) : L := Z.aevalIdentity_4 S ^ #(zMod_104 e n) * ∏ p ∈ zMod_104 e n, Z.valuationEqAlgebraMap p
def nonnegativeInProof (a : ZMod n) : ℝ := ⨅ b : {b // b ≠ a}, v (Z.x a - Z.x b)
def OrderDualCondition : Prop := (∀ k, v (Z.f.coeff k) ≤ 1) ∧ v Z.f.leadingCoeff = 1 ∧ (∀ a, v (Z.x a) ≤ 1) ∧
  ∀ a b, a ≠ b → v (Z.x a - Z.x b) = 1
end FinSubfieldOverData

structure LocGeneralPositionCondition (L : Type) [Field L] (e n : ℕ) extends FinSubfieldOverData L e n where
  c : Fin e → L
  split : derivative f = C ((e + 1 : ℕ) * f.leadingCoeff) * ∏ j, (X - C (c j))
  matrixInProof_15 : Injective (Sum.elim x fun j => f.eval (c j))

namespace LocGeneralPositionCondition
variable {L : Type} [Field L] {e n : ℕ} [NeZero n] (Z : LocGeneralPositionCondition L e n) (v : AbsoluteValue L ℝ)

def B : ZMod n ⊕ Fin e → L := Sum.elim Z.x fun j => Z.f.eval (Z.c j)
def ext (g : L[X]) (β : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim β fun j => g.eval (Z.c j)
def push (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim (fun a => r (a - 1) / Z.aevalEqPolynomial (a - 1))
  fun j => valuationEqOne_2 Z.x r (Z.c j) / (derivative (derivative Z.f)).eval (Z.c j)
def zMod_187 (r : ZMod n → L) : ZMod n ⊕ Fin e → L := Sum.elim r 0 - Z.push r
def zModInr_2 : L := ∏ i, ∏ j with i < j, (Z.c i - Z.c j)
def isOpenMemTarget (j : Fin e) : ℝ :=
  ⨅ p : {p : ZMod n ⊕ Fin e // ∀ i, p = Sum.inr i → i < j}, v (Z.B (Sum.inr j) - Z.B p)
def powerSeries_16 (z : L) (s : ℝ) : ℝ := v Z.f.leadingCoeff * ∏ j, max s (v (z - Z.c j))
def rangeConditionImage (z : L) (s : ℝ) : ℝ := s * Z.powerSeries_16 v z s
def boundLeadingCoeff (z : L) (s : ℝ) : ℕ := #{j | v (z - Z.c j) ≤ s}
def bound : ℝ := v Z.f.leadingCoeff ^ 2 * (∏ j, Z.isOpenMemTarget v j) / (v Z.finInf * v Z.zModInr_2)
def mvPolynomialInProof_4 (p : ZMod n × Finset (ZMod n)) : ℝ :=
  Z.powerSeries_16 v (Z.x p.1) (v (Z.x p.1 - Z.x (p.1 + 1))) * ∏ t ∈ FinSubfieldOverData.sumMemSubmodule_2 p, Z.powerSeries_16 v (Z.x t) (Z.nonnegativeInProof v t)
def valuationPrimes (S : Finset (ZMod n)) : Prop := ∀ a s, 0 < s →
  #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.boundLeadingCoeff v (Z.x a) s ∨ #{b ∈ S | v (Z.x a - Z.x b) ≤ s} = Z.boundLeadingCoeff v (Z.x a) s + 1
def Top (r : ZMod n → L) (M : ℝ) (a : ZMod n) (s : ℝ) : Prop :=
  0 < s ∧ ∃ z, v (z - Z.x a) = s ∧ localizationAwayMap v Z.x z = s ∧ v (valuationEqOne_2 Z.x r z) * s ^ 2 = M
structure CondSuccCondition (r : ZMod n → L) (M : ℝ) : Prop where
  sum : ∑ a, r a = 0
  small : MatrixDerivationCondition v Z.x r M
  relativeInequalityAt_6 : ∃ κ, 0 ≤ κ ∧ κ < M ∧ MatrixDerivationCondition v Z.B (Z.zMod_187 r) κ
structure MvPolynomialReflMoveIntegerCases (idealMembership : ZMod n → ℝ) : Prop where
  val : ∀ a, ∃ s : L, s ≠ 0 ∧ v s = idealMembership a
  step : ∀ a, Z.rangeConditionImage v (Z.x a) (idealMembership a) = idealMembership (a + 1)
  existsMonicNatDegree : ∃ a, 0 < Z.boundLeadingCoeff v (Z.x a) (idealMembership a)
structure Integral (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  pair : ∀ a b, a ≠ b → ∃ z : ℤ, v (Z.x a - Z.x b) = q ^ z
  aevalEqPolynomial : ∀ a, ∃ z : ℤ, v (Z.aevalEqPolynomial a) = q ^ z
  powerSeries_16 : ∀ a b, a ≠ b → ∃ z : ℤ, Z.powerSeries_16 v (Z.x a) (v (Z.x a - Z.x b)) = q ^ z
structure PlaceImpl (q W : ℝ) : Prop where
  powDvdIdeal : lamInProof v
  three : 2 ≤ e
  long : e + 3 ≤ n
  zero : Z.x 0 = 0
  one : Z.x 1 = 1
  int : Z.Integral v q
  valuationIdentity_2 : ∃ t : L, v t = q
  pow : ∃ z : ℤ, W = q ^ z
  le : W ≤ Z.bound v
  good : Z.OrderDualCondition v → W ≤ q
def size (W : ℝ) (p : ZMod n × Finset (ZMod n)) : ℝ :=
  W * v (Z.homogeneousComponentMemV p.2) * ∏ t ∈ FinSubfieldOverData.sumMemSubmodule_2 p, Z.powerSeries_16 v (Z.x t) (Z.nonnegativeInProof v t)
def FinInfCondition (q : ℝ) (m : ℕ) : Prop := m ∣ n ∧ e + 1 ≤ m ∧ m < n ∧ (∀ a, v (Z.x a) ≤ 1) ∧ (∀ a, v (Z.aevalEqPolynomial a) = 1) ∧
  (∀ a b, v (Z.x a - Z.x b) < 1 ↔ ∃ k : ℕ, b = a + (k * m : ℕ)) ∧ v (Z.finInf - 1) ≤ q ^ (n / m)
end LocGeneralPositionCondition

end Arithmetic.MinimalPeriodExistsTheory
