import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom
import P.EllipticTranscendence.IsogenyEstimates.RatFuncToAffine
import P.EllipticTranscendence.IsogenyEstimates.Frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.C

open Polynomial WeierstrassCurve.Affine

noncomputable section

def SubmoduleCharZeroCondition_2 : Prop :=
  ∀ (submoduleInProof submoduleCharZero : Type) [Field submoduleInProof] [Field submoduleCharZero] [CharZero submoduleInProof] [DecidableEq submoduleInProof] [DecidableEq submoduleCharZero]
    (φ : submoduleInProof →+* submoduleCharZero) (l : submoduleInProof),
    ∃ m : (weierstrassCurveSubmodule l).toAffine.Point →+ (weierstrassCurveSubmodule (φ l)).toAffine.Point, Function.Injective m ∧
      ∀ (x y : submoduleInProof) (h : (weierstrassCurveSubmodule l).toAffine.Nonsingular x y),
        ∃ h' : (weierstrassCurveSubmodule (φ l)).toAffine.Nonsingular (φ x) (φ y),
          m (.some x y h) = .some (φ x) (φ y) h'

def NumberFieldWeierstrassCurveCondition_106 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    fr.lam ≠ 0 ∧ fr.lam ≠ 1

def NumberFieldWeierstrassCurveCondition_66 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    (∀ (x y : AlgebraicClosure K), (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y →
        (weierstrassCurveSubmodule fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) ∧
      (∀ P Q : Pt W, fr.mvPolynomialEqAeval (P + Q) = fr.mvPolynomialEqAeval P + fr.mvPolynomialEqAeval Q) ∧ Function.Bijective fr.mvPolynomialEqAeval

def NumberFieldWeierstrassCurveCondition_84 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), (∀ i, σ (fr.e i) = fr.e i) →
    ∀ P : Pt W,
      pointSubmodule (fr.mvPolynomialEqAeval (overSpec W σ P)) = σ (pointSubmodule (fr.mvPolynomialEqAeval P)) ∧
        F.pointSubmodule_2 (fr.mvPolynomialEqAeval (overSpec W σ P)) = σ fr.s / fr.s * σ (F.pointSubmodule_2 (fr.mvPolynomialEqAeval P))

def NumberFieldWeierstrassCurveCondition_101 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : F.Frame W),
    algebraMap K (AlgebraicClosure K) W.j = (weierstrassCurveSubmodule fr.lam).c₄ ^ 3 / (weierstrassCurveSubmodule fr.lam).Δ

def SubmoduleCharZeroCondition_8 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ S T : (weierstrassCurveSubmodule l).toAffine.Point, S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      pointSubmodule (S + T) * pointSubmodule (S - T) * (pointSubmodule S - pointSubmodule T) ^ 2 = (pointSubmodule S * pointSubmodule T - l) ^ 2 ∧
        (pointSubmodule (S + T) + pointSubmodule (S - T)) * (pointSubmodule S - pointSubmodule T) ^ 2 =
          2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l) + 4 * arrIdentity l * pointSubmodule S * pointSubmodule T

def SubmoduleDerivativeCondition : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] (l RowSubmoduleCondition sqrtInProof_3 : submoduleInProof),
    2 * (RowSubmoduleCondition + sqrtInProof_3) * (RowSubmoduleCondition * sqrtInProof_3 + l) + 4 * arrIdentity l * RowSubmoduleCondition * sqrtInProof_3 =
      2 * sqrtInProof_3 * (RowSubmoduleCondition - sqrtInProof_3) ^ 2 + 2 * (derivative (f l)).eval sqrtInProof_3 * (RowSubmoduleCondition - sqrtInProof_3) + 4 * (f l).eval sqrtInProof_3

def SubmoduleCharZeroCondition_13 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ T : (weierstrassCurveSubmodule l).toAffine.Point, T ≠ 0 → 2 • T ≠ 0 →
      (f l).eval (pointSubmodule T) ≠ 0 ∧ pointSubmodule (2 • T) = (pointSubmodule T ^ 2 - l) ^ 2 / (4 * (f l).eval (pointSubmodule T))

def SubmoduleCharZeroCondition_26 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof) (hl : l ≠ 0), l ≠ 1 →
    ∀ T : (weierstrassCurveSubmodule l).toAffine.Point, T ≠ 0 → T ≠ toAffinePoint_6 l hl → pointSubmodule (T + toAffinePoint_6 l hl) = l / pointSubmodule T

def SubmoduleCharZeroCondition_21 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ S T : (weierstrassCurveSubmodule l).toAffine.Point, S ≠ 0 → T ≠ 0 → pointSubmodule S * pointSubmodule T ≠ l →
      (S + T ≠ 0 → pointSubmodule (S + T) ≠ 0) ∧ (S - T ≠ 0 → pointSubmodule (S - T) ≠ 0) ∧
        Polynomial.C ((pointSubmodule S * pointSubmodule T - l) ^ 2) * (X - Polynomial.C (pointSubmodule (S + T))⁻¹) *
            (X - Polynomial.C (pointSubmodule (S - T))⁻¹) =
          Polynomial.C ((pointSubmodule S * pointSubmodule T - l) ^ 2) * X ^ 2 -
            Polynomial.C (2 * (pointSubmodule S + pointSubmodule T) * (pointSubmodule S * pointSubmodule T + l) + 4 * arrIdentity l * pointSubmodule S * pointSubmodule T) * X +
            Polynomial.C ((pointSubmodule S - pointSubmodule T) ^ 2)

def SubmoduleCharZeroCondition_3 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (Γ₀ : Type)
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation submoduleInProof Γ₀) (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (T : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      v (pointSubmodule T) * v (n : submoduleInProof) ^ 2 ≤ max 1 (v l)

def ToAffinePointCondition_3 : Prop :=
  ∀ l : ℂ, l ≠ 0 → l ≠ 1 →
    ∀ (T : (weierstrassCurveSubmodule l).toAffine.Point) (n : ℕ), 0 < n → n • T = 0 → T ≠ 0 →
      ‖pointSubmodule T‖ ≤ 15 * (n : ℝ) ^ 2 * max 1 ‖l‖

def SubmoduleCharZeroCondition_5 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (O : ValuationSubring submoduleInProof) (l : submoduleInProof)
    (n : ℕ), 0 < n → O.valuation (2 * (n : submoduleInProof)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (weierstrassCurveSubmodule l).toAffine.Point, n • T = 0 → T ≠ 0 →
      O.valuation (pointSubmodule T) ≤ 1 ∧ O.valuation (V.pointSubmodule_2 T) ≤ 1

def SubmoduleCharZeroCondition_6 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (O : ValuationSubring submoduleInProof) (l : submoduleInProof)
    (n : ℕ), 0 < n → O.valuation (2 * (n : submoduleInProof)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ T : (weierstrassCurveSubmodule l).toAffine.Point, n • T = 0 → T ≠ 0 → 2 • T ≠ 0 →
      O.valuation (V.pointSubmodule_2 T) = 1

def SubmoduleCharZeroCondition_4 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (O : ValuationSubring submoduleInProof) (l : submoduleInProof)
    (n : ℕ), 0 < n → O.valuation (2 * (n : submoduleInProof)) = 1 → O.valuation l = 1 →
    O.valuation (1 - l) = 1 →
    ∀ S T : (weierstrassCurveSubmodule l).toAffine.Point, n • S = 0 → n • T = 0 → S ≠ 0 → T ≠ 0 → S ≠ T → S ≠ -T →
      O.valuation (pointSubmodule S - pointSubmodule T) = 1

def matrixLeSubmodule : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (w : AddValuation submoduleInProof (WithTop ℤ))
    (l : submoduleInProof) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (K0 : Subfield submoduleInProof) (e wl : ℕ),
      w (2 * (valuationIdentity l C : submoduleInProof)) = 0 → w l = ((wl : ℤ) : WithTop ℤ) → 0 < wl → l ∈ K0 →
      (∀ i : ℕ, (MvPolynomialIsHomogeneousCondition_2 l C).coeff i ∈ K0) →
      (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) →
        ∃ C0 : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point,
          (∀ T, T ∈ C0 ↔ T ∈ C ∧ (T = 0 ∨ w (pointSubmodule T) = 0)) ∧ toAffinePoint_6 l hl ∉ C0 ∧
            valuationIdentity l C * e ≤ 4 * wl * Nat.card C0 ^ 2

def SubmoduleCharZeroCondition_20 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C], toAffinePoint_6 l hl ∉ C →
      V.gam l C = (valuationIdentity l C : submoduleInProof) * l +
        ∑ᶠ T ∈ toAffinePoint_12 l C, (2 * arrIdentity l * pointSubmodule (T + toAffinePoint_6 l hl) + 3 * pointSubmodule (T + toAffinePoint_6 l hl) ^ 2)

def SubmoduleCharZeroCondition_14 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C], toAffinePoint_6 l hl ∉ C →
      ∀ K0 : Subfield submoduleInProof, l ∈ K0 → (∀ i : ℕ, (MvPolynomialIsHomogeneousCondition_2 l C).coeff i ∈ K0) → V.gam l C ∈ K0

def SubmoduleCharZeroCondition_15 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (w : AddValuation submoduleInProof (WithTop ℤ))
    (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      (∀ T ∈ toAffinePoint_12 l C, w (pointSubmodule T) = 0) → w (V.gam l C) = valuationIdentity l C • w l

end

end IsogenyEstimates.C
