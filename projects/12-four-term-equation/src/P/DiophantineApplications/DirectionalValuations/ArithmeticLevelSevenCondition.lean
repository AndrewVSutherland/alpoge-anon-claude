import P.DiophantineApplications.DirectionalValuations.DirRatFunc

namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers

def SubmoduleGenCondition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ GamEquivCondition D w δ q (u ∘ σ) E ∧ isUnitIffEval w (u ∘ σ) E = dEqAdd D w δ u

def LocValCondition : Prop := Loc → Val fun D u w δ q => w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → SubmoduleGenCondition D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = dEqAdd D w δ u
def LocValCondition_2 : Prop := Loc → Val fun D u w δ q => pairedWronskianRatio D w u < maxWronskianRatio D w u → w (u 0) = maxCoordinateValuation w u → SubmoduleGenCondition D w δ q u 0 →
  SubmoduleGenCondition D w δ q u 1
def LocValCondition_3 : Prop := Loc → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → SubmoduleGenCondition D w δ q u 0 → SubmoduleGenCondition D w δ q u 1 →
  ¬ SubmoduleGenCondition D w δ q u 2 → ¬ SubmoduleGenCondition D w δ q u 3 → w (u 0) = maxCoordinateValuation w u ∧ w (u 1) = maxCoordinateValuation w u ∧
    (w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u → w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 0 / u 3)))
def SubmonoidEndNonnegativeCondition : Prop := submonoidEnd_2 fun D u => ∀ w, pairedWronskianRatio D w u < maxWronskianRatio D w u → w (u 0 + u 1) < maxCoordinateValuation w u ∧
  ((∀ i, w (u i) = maxCoordinateValuation w u) → w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 0 / u 3)))
def ArithmeticLevelSevenCondition_2 : Prop := LocValCondition → LocValCondition_2 → LocValCondition_3 → SubmonoidEndNonnegativeCondition → PlaceMaxCondition_3

end Arithmetic.LevelSeven
