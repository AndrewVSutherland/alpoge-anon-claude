import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.C.AddYEquationTheory

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {uniformPointsIffValuationSubring : WeierstrassCurve.Affine F} {IsOpenConvexCondition : WeierstrassCurve.Affine K}

def pointInProof (X : F → K) (Y : F → F → K)
    (evalEqOne : ∀ x y, uniformPointsIffValuationSubring.Nonsingular x y → IsOpenConvexCondition.Nonsingular (X x) (Y x y)) : uniformPointsIffValuationSubring.Point → IsOpenConvexCondition.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (evalEqOne x y h)

theorem pointEqZero_2 (X : F → K) (Y : F → F → K)
    (evalEqOne : ∀ x y, uniformPointsIffValuationSubring.Nonsingular x y → IsOpenConvexCondition.Nonsingular (X x) (Y x y)) :
    pointInProof X Y evalEqOne 0 = 0 := rfl

theorem pointIdentity_5 (X : F → K) (Y : F → F → K)
    (evalEqOne : ∀ x y, uniformPointsIffValuationSubring.Nonsingular x y → IsOpenConvexCondition.Nonsingular (X x) (Y x y)) (x y : F)
    (h : uniformPointsIffValuationSubring.Nonsingular x y) : pointInProof X Y evalEqOne (.some x y h) = .some (X x) (Y x y) (evalEqOne x y h) := rfl

theorem pointIdentity_2 [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (evalEqOne : ∀ x y, uniformPointsIffValuationSubring.Nonsingular x y → IsOpenConvexCondition.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (uniformPointsIffValuationSubring.negY x y) = IsOpenConvexCondition.negY (X x) (Y x y))
    (injectiveInProof_277 : Function.Injective X) (injectiveInProof_275 : ∀ x, Function.Injective (Y x))
    (equationInProof : ∀ x1 x2Impl y1Impl y2, uniformPointsIffValuationSubring.Equation x1 y1Impl → uniformPointsIffValuationSubring.Equation x2Impl y2 →
      ¬(x1 = x2Impl ∧ y1Impl = uniformPointsIffValuationSubring.negY x2Impl y2) →
      IsOpenConvexCondition.slope (X x1) (X x2Impl) (Y x1 y1Impl) (Y x2Impl y2) = L (uniformPointsIffValuationSubring.slope x1 x2Impl y1Impl y2))
    (addXInProof : ∀ x1 x2Impl l, X (uniformPointsIffValuationSubring.addX x1 x2Impl l) = IsOpenConvexCondition.addX (X x1) (X x2Impl) (L l))
    (nonsingularInProof_4 : ∀ x1 x2Impl y1Impl l,
      Y (uniformPointsIffValuationSubring.addX x1 x2Impl l) (uniformPointsIffValuationSubring.addY x1 x2Impl y1Impl l) = IsOpenConvexCondition.addY (X x1) (X x2Impl) (Y x1 y1Impl) (L l))
    (P Q : uniformPointsIffValuationSubring.Point) : pointInProof X Y evalEqOne (P + Q) = pointInProof X Y evalEqOne P + pointInProof X Y evalEqOne Q := by
  rcases P with _ | ⟨x1, y1Impl, h1⟩ <;> rcases Q with _ | ⟨x2Impl, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = x2Impl ∧ y1Impl = uniformPointsIffValuationSubring.negY x2Impl y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, pointIdentity_5, pointIdentity_5,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X x2Impl ∧ Y x1 y1Impl = IsOpenConvexCondition.negY (X x2Impl) (Y x2Impl y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := injectiveInProof_277 hx
        subst hx'
        exact hxy ⟨rfl, injectiveInProof_275 x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, pointIdentity_5, pointIdentity_5, pointIdentity_5, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [equationInProof x1 x2Impl y1Impl y2 h1.1 h2.1 hxy, addXInProof, nonsingularInProof_4]
      exact ⟨rfl, rfl⟩

theorem injectivePoint (X : F → K) (Y : F → F → K)
    (evalEqOne : ∀ x y, uniformPointsIffValuationSubring.Nonsingular x y → IsOpenConvexCondition.Nonsingular (X x) (Y x y))
    (injectiveInProof_277 : Function.Injective X) (injectiveInProof_275 : ∀ x, Function.Injective (Y x)) :
    Function.Injective (pointInProof X Y evalEqOne) := by
  rintro (_ | ⟨x1, y1Impl, h1⟩) (_ | ⟨x2Impl, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [pointIdentity_5, Point.some.injEq] at h
    have hx := injectiveInProof_277 h.1
    subst hx
    have hy := injectiveInProof_275 x1 h.2
    subst hy
    rfl

end IsogenyEstimates.C.AddYEquationTheory
