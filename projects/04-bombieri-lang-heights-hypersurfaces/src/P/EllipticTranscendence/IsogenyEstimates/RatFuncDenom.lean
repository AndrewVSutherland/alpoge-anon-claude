import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates

open Polynomial WeierstrassCurve.Affine

noncomputable section

section MvPolynomialPolynomialConstBallData

variable {submoduleInProof : Type*} [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof]

def f (l : submoduleInProof) : submoduleInProof[X] := X * (X - 1) * (X - Polynomial.C l)

def arrIdentity (l : submoduleInProof) : submoduleInProof := -(1 + l)

def weierstrassCurveSubmodule (l : submoduleInProof) : WeierstrassCurve submoduleInProof := { a₁ := 0, a₂ := arrIdentity l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero submoduleInProof] [DecidableEq submoduleInProof] in
theorem toAffineNonsingular_2 {l : submoduleInProof} (hl : l ≠ 0) : (weierstrassCurveSubmodule l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, weierstrassCurveSubmodule], Or.inl ?_⟩
  simpa [weierstrassCurveSubmodule] using hl

def toAffinePoint_6 (l : submoduleInProof) (hl : l ≠ 0) : (weierstrassCurveSubmodule l).toAffine.Point := .some 0 0 (toAffineNonsingular_2 hl)

def pointSubmodule {W : WeierstrassCurve.Affine submoduleInProof} : W.Point → submoduleInProof
  | .zero => 0
  | .some x _ _ => x

variable (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)

abbrev toAffinePoint_12 : Set (weierstrassCurveSubmodule l).toAffine.Point := (C : Set (weierstrassCurveSubmodule l).toAffine.Point) \ {0}

def valuationIdentity : ℕ := Nat.card C

def mvPolynomialBound_2 : submoduleInProof := ∑ᶠ T ∈ toAffinePoint_12 l C, pointSubmodule T

def sf : submoduleInProof := ∑ᶠ T ∈ toAffinePoint_12 l C, (f l).eval (pointSubmodule T)

def MvPolynomialIsHomogeneousCondition_2 : submoduleInProof[X] := ∏ᶠ T ∈ toAffinePoint_12 l C, (X - Polynomial.C (pointSubmodule T))

def ratFuncSubmodule_3 (z : RatFunc submoduleInProof) : RatFunc submoduleInProof :=
  algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) z.denom) ^ 2

def submoduleRatFunc : RatFunc submoduleInProof :=
  algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (MvPolynomialIsHomogeneousCondition_2 l C)) /
    ((valuationIdentity l C : RatFunc submoduleInProof) * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (MvPolynomialIsHomogeneousCondition_2 l C))

def M (z : RatFunc submoduleInProof) : RatFunc submoduleInProof :=
  algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (f l)) * z +
    2 * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) * ratFuncSubmodule_3 z

def linearIndependentIff : submoduleInProof := ∑ᶠ T ∈ toAffinePoint_12 l C, (derivative (f l)).eval (pointSubmodule T)

def spanIff : submoduleInProof :=
  ∑ᶠ T ∈ toAffinePoint_12 l C, (2 * (f l).eval (pointSubmodule T) + pointSubmodule T * (derivative (f l)).eval (pointSubmodule T))

def g : submoduleInProof[X] :=
  X ^ 3 + Polynomial.C (arrIdentity l) * X ^ 2 + Polynomial.C (l - 5 * linearIndependentIff l C) * X +
    Polynomial.C (-4 * arrIdentity l * linearIndependentIff l C - 7 * spanIff l C)

def submoduleInProof_71 : submoduleInProof[X] :=
  (g l C).comp (Polynomial.C (valuationIdentity l C : submoduleInProof) * X - Polynomial.C (arrIdentity l / 3)) *
    Polynomial.C (1 / (valuationIdentity l C : submoduleInProof) ^ 3)

def Q : submoduleInProof := (arrIdentity l ^ 2 - 3 * (l - 5 * linearIndependentIff l C)) / (9 * (valuationIdentity l C : submoduleInProof) ^ 2)

def R : submoduleInProof :=
  (2 * arrIdentity l ^ 3 / 27 - arrIdentity l * (l - 5 * linearIndependentIff l C) / 3 + (-4 * arrIdentity l * linearIndependentIff l C - 7 * spanIff l C)) /
    (2 * (valuationIdentity l C : submoduleInProof) ^ 3)

def p : submoduleInProof := (arrIdentity l / 3 - mvPolynomialBound_2 l C) / (valuationIdentity l C : submoduleInProof)

def P : submoduleInProof := p l C + l

def a : submoduleInProof := 1 / (2 * l * (l - 1))

def elimGt : Fin 5 → submoduleInProof := ![l, a l, P l C, Q l C, R l C]

theorem submoduleEqPolynomial (hn : (valuationIdentity l C : submoduleInProof) ≠ 0) :
    submoduleInProof_71 l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite submoduleInProof := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [submoduleInProof_71, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero submoduleInProof] [DecidableEq submoduleInProof] in
theorem algebraMapIdentity_178 (q : submoduleInProof[X]) :
    ratFuncSubmodule_3 (algebraMap submoduleInProof[X] (RatFunc submoduleInProof) q) = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative q) := by
  simp [ratFuncSubmodule_3, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end MvPolynomialPolynomialConstBallData

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev CharpolyCarrier : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := CharpolyCarrier ℤ

def charpolyCarrier : CharpolyCarrier k := X 0
def YaImpl : CharpolyCarrier k := X 1
def charpolyCarrier_2 : CharpolyCarrier k := X 2
def charpolyCarrier_4 : CharpolyCarrier k := X 3
def charpolyCarrier_3 : CharpolyCarrier k := X 4

def e : Derivation k (CharpolyCarrier k) (CharpolyCarrier k) :=
  (charpolyCarrier_2 k ^ 2 - charpolyCarrier_4 k) • pderiv 2 + (4 * (charpolyCarrier_2 k * charpolyCarrier_4 k - charpolyCarrier_3 k)) • pderiv 3 +
    (6 * (charpolyCarrier_2 k * charpolyCarrier_3 k - charpolyCarrier_4 k ^ 2)) • pderiv 4

def h : Derivation k (CharpolyCarrier k) (CharpolyCarrier k) :=
  (2 * charpolyCarrier_2 k) • pderiv 2 + (4 * charpolyCarrier_4 k) • pderiv 3 + (6 * charpolyCarrier_3 k) • pderiv 4

def rangeIdentity_3 : Derivation k (CharpolyCarrier k) (CharpolyCarrier k) := pderiv 2

def ratFunc_6 : CharpolyCarrier k := YaImpl k * charpolyCarrier k * (charpolyCarrier k - 1)

def D : Derivation k (CharpolyCarrier k) (CharpolyCarrier k) :=
  pderiv 0 - (2 * YaImpl k ^ 2 * (2 * charpolyCarrier k - 1)) • pderiv 1 + YaImpl k • e k + ratFunc_6 k • rangeIdentity_3 k

def tendstoGtAtTop : CharpolyCarrier k := 2 * charpolyCarrier k * (charpolyCarrier k - 1) * YaImpl k - 1

def HasDerivAtCondition_2 : CharpolyCarrier k := charpolyCarrier_4 k ^ 3 - charpolyCarrier_3 k ^ 2

def ValuationCondition {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (tendstoGtAtTop ℤ) = 0 ∧ aeval y (HasDerivAtCondition_2 ℤ) ≠ 0

theorem oneIdentity_50 : D k (charpolyCarrier k) = 1 := by
  simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem powIdentity_186 : D k (YaImpl k) = -(2 * YaImpl k ^ 2 * (2 * charpolyCarrier k - 1)) := by
  simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem algebraMapIdentity_105 : D k (charpolyCarrier_2 k) = YaImpl k * (charpolyCarrier_2 k ^ 2 - charpolyCarrier_4 k) + ratFunc_6 k := by
  simp [D, e, rangeIdentity_3, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem mulIdentity_434 : D k (charpolyCarrier_4 k) = YaImpl k * (4 * (charpolyCarrier_2 k * charpolyCarrier_4 k - charpolyCarrier_3 k)) := by
  simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

theorem powIdentity_198 : D k (charpolyCarrier_3 k) = YaImpl k * (6 * (charpolyCarrier_2 k * charpolyCarrier_3 k - charpolyCarrier_4 k ^ 2)) := by
  simp [D, e, rangeIdentity_3, ratFunc_6, charpolyCarrier, YaImpl, charpolyCarrier_2, charpolyCarrier_4, charpolyCarrier_3, pderiv_X]

end Ring

end

end IsogenyEstimates
