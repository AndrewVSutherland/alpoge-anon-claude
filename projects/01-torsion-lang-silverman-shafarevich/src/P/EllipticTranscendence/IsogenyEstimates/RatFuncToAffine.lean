import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight
import P.EllipticTranscendence.IsogenyEstimates.RatFuncDenom

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.V

open Polynomial WeierstrassCurve.Affine

noncomputable section

section periodPair_42

variable {submoduleInProof : Type*} [Field submoduleInProof] [DecidableEq submoduleInProof]

def pointSubmodule_2 {W : WeierstrassCurve.Affine submoduleInProof} : W.Point → submoduleInProof
  | .zero => 0
  | .some _ y _ => y

variable (l : submoduleInProof) (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point)

def submoduleZMod_4 : RatFunc submoduleInProof :=
  RatFunc.X + ∑ᶠ T ∈ toAffinePoint_12 l C,
    (algebraMap submoduleInProof (RatFunc submoduleInProof) ((derivative (f l)).eval (pointSubmodule T)) /
        (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) +
      2 * algebraMap submoduleInProof (RatFunc submoduleInProof) ((f l).eval (pointSubmodule T)) /
        (RatFunc.X - algebraMap submoduleInProof (RatFunc submoduleInProof) (pointSubmodule T)) ^ 2)

def ratFuncSubmodule_2 : RatFunc submoduleInProof :=
  (submoduleZMod_4 l C + algebraMap submoduleInProof (RatFunc submoduleInProof) (arrIdentity l / 3)) / (valuationIdentity l C : RatFunc submoduleInProof)

def ratFuncSubmodule_4 (ξ : RatFunc submoduleInProof) : RatFunc submoduleInProof :=
  2 * algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) * ratFuncSubmodule_3 ξ -
    algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (derivative (f l)) * ξ

def gam : submoduleInProof := l * ∏ᶠ T ∈ toAffinePoint_12 l C, l / pointSubmodule T ^ 2

def submoduleInProof_283 : Fin 6 → submoduleInProof := ![1, l, a l, P l C, Q l C, R l C]

abbrev toAffinePoint (L : Type*) [Field L] [Algebra submoduleInProof L] [DecidableEq L] :
    (weierstrassCurveSubmodule l).toAffine.Point →+ ((weierstrassCurveSubmodule l).toAffine⁄L).Point :=
  Point.baseChange (W' := (weierstrassCurveSubmodule l).toAffine) submoduleInProof L

end periodPair_42

def SubmoduleCharZeroCondition_16 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof)
    (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
    ratFuncSubmodule_2 l C = RatFunc.X + algebraMap submoduleInProof (RatFunc submoduleInProof) (p l C) - M l (submoduleRatFunc l C)

def SubmoduleCharZeroCondition_22 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra submoduleInProof L] [DecidableEq L] (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ toAffinePoint l L T) →
        RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule S) (submoduleZMod_4 l C) =
          pointSubmodule S + ∑ᶠ T ∈ toAffinePoint_12 l C, (pointSubmodule (S + toAffinePoint l L T) - algebraMap submoduleInProof L (pointSubmodule T))

def SubmoduleCharZeroCondition_23 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra submoduleInProof L] [DecidableEq L] (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ toAffinePoint l L T) →
        pointSubmodule_2 S * RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule S) (ratFuncSubmodule_3 (submoduleZMod_4 l C)) =
          ∑ᶠ T ∈ (C : Set (weierstrassCurveSubmodule l).toAffine.Point), pointSubmodule_2 (S + toAffinePoint l L T)

def SubmoduleCharZeroCondition_9 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C]
      (L : Type) [Field L] [Algebra submoduleInProof L] [DecidableEq L] (S : ((weierstrassCurveSubmodule l).toAffine⁄L).Point),
      (∀ T ∈ C, S ≠ toAffinePoint l L T) → ∀ U ∈ C,
        RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule (S + toAffinePoint l L U)) (submoduleZMod_4 l C) =
            RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule S) (submoduleZMod_4 l C) ∧
          pointSubmodule_2 (S + toAffinePoint l L U) *
                   RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule (S + toAffinePoint l L U)) (ratFuncSubmodule_3 (submoduleZMod_4 l C)) =
            pointSubmodule_2 S * RatFunc.eval (algebraMap submoduleInProof L) (pointSubmodule S) (ratFuncSubmodule_3 (submoduleZMod_4 l C))

def SubmoduleCharZeroCondition_17 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) * ratFuncSubmodule_3 (submoduleZMod_4 l C) ^ 2 = aeval (submoduleZMod_4 l C) (g l C)

def SubmoduleCharZeroCondition_10 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) * ratFuncSubmodule_3 (ratFuncSubmodule_2 l C) ^ 2 =
        (valuationIdentity l C : RatFunc submoduleInProof) * aeval (ratFuncSubmodule_2 l C) (submoduleInProof_71 l C)

def SubmoduleCharZeroCondition_25 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] (l : submoduleInProof) (ξ : RatFunc submoduleInProof),
    ratFuncSubmodule_4 l ξ = algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l) * M l (ξ / algebraMap submoduleInProof[X] (RatFunc submoduleInProof) (f l))

def SubmoduleCharZeroCondition_18 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (z : RatFunc submoduleInProof) (α β : submoduleInProof),
      M l z = algebraMap submoduleInProof (RatFunc submoduleInProof) α + algebraMap submoduleInProof (RatFunc submoduleInProof) β * RatFunc.X →
        z = 0 ∧ α = 0 ∧ β = 0

def SubmoduleCharZeroCondition_19 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] (δ : Derivation ℤ submoduleInProof submoduleInProof), δ l = 1 →
      ∀ i : Fin 5, δ (elimGt l C i) = MvPolynomial.aeval (elimGt l C) (D ℤ (MvPolynomial.X i))

def ContainsSpecialLinearCardCondition_9 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C C' : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C] [Finite C'],
      valuationIdentity l C = valuationIdentity l C' → elimGt l C = elimGt l C' → C = C'

def ContainsSpecialLinearCardCondition_6 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      MvPolynomial.aeval (elimGt l C) (HasDerivAtCondition_2 ℤ) ≠ 0

def SubmoduleCharZeroCondition_11 : Prop :=
  ∀ (submoduleInProof : Type) [Field submoduleInProof] [CharZero submoduleInProof] [DecidableEq submoduleInProof] (l : submoduleInProof), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C], ValuationCondition (elimGt l C)

def NumberFieldAddSubgroupCondition_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F), l ≠ 0 → l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C],
      Height.logHeight (submoduleInProof_283 l C) / (Module.finrank ℚ F : ℝ) ≤
        5 * affineHeightImpl l + 25 * Real.log (6 * (valuationIdentity l C : ℝ))

def NumberFieldAddSubgroupCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (l : F) (hl : l ≠ 0), l ≠ 1 →
    ∀ (C : AddSubgroup (weierstrassCurveSubmodule l).toAffine.Point) [Finite C], toAffinePoint_6 l hl ∉ C →
      affineHeightImpl (gam l C) ≤ 2 * affineHeightImpl l + 20 * Real.log (2 * (valuationIdentity l C : ℝ))

end

end IsogenyEstimates.V
