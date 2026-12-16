import P.DiophantineApplications.PadicValuationGraphs.SeventhPowerValuationData
import P.DiophantineApplications.PadicValuationGraphs.Place

noncomputable section
namespace Arithmetic.FourTermEighthPowers
open Classical Arithmetic.FourTermSeventhPowers

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure SubMatrixRelEqCases (a : Fin 4 → F) : Prop where
  eq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8
  ne : ∀ i, a i ≠ 0
  off : a 0 ^ 8 ≠ a 1 ^ 8 ∧ a 0 ^ 8 ≠ a 2 ^ 8 ∧ a 0 ^ 8 + a 3 ^ 8 ≠ 0
  atTopAlgebraMap : ∀ i j, i ≠ j → coordinateWronskian D a i j ≠ 0

def evalEqZero_3 (ζ : F) (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 0, a 2, a 1, a 3], ![a 0, ζ * a 3, a 2, ζ * a 1]] i
def resultantIffRoots (s : Bool) (a : Fin 4 → F) : Fin 4 → F := if s then existsFrameFlat a else a
def equivPermLam (k : Fin 4) (a : Fin 4 → F) : Fin 4 → F :=
  ![a, ![a 1, a 0, a 3, a 2], existsFrameFlat a, ![a 3, a 2, a 1, a 0]] k
def eighthPowerDifference (a : Fin 4 → F) : F := a 0 ^ 8 - a 1 ^ 8
def lam (a : Fin 4 → F) : F := coordinateWronskian D a 3 1 / (a 1 * a 3)
def essFiniteTypeEqTrdeg (a : Fin 4 → F) : F := lam D a ^ 2 * eighthPowerDifference a / (2 * a 1 ^ 4 * a 3 ^ 4)

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
def scaledDifferentialMinor (k : Fin 4) : F := 4 * deletedCoordinateMinor D a (δ ∘ a) k
def equivPermLam_2 : F := eighthPowerDifference a * lam D a * symbol D δ (eighthPowerDifference a / a 3 ^ 8) (a 1 / a 3) / (2 * a 1 ^ 4 * a 3 ^ 4)
def equivPerm_6 : F := (scaledDifferentialMinor D δ a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) / a 0 ^ 7
def equivPerm_8 : F := (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
  coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)) / a 2 ^ 14

def firstPairValuationRatio : Γ := max (w (a 0)) (w (a 1)) / maxCoordinateValuation w a
def eighthPowerGapRatio : Γ := w (eighthPowerDifference a) / maxCoordinateValuation w a ^ 8
def firstWronskianRatio : Γ := w (coordinateWronskian D a 0 1) / maxCoordinateValuation w a ^ 2
def scaledMinorValuationRatio (k : Fin 4) : Γ := w (scaledDifferentialMinor D δ a k) / maxCoordinateValuation w a ^ 3
def maxScaledMinorRatio : Γ := Finset.univ.sup (scaledMinorValuationRatio D w δ a)
def ToMultisetCondition : Prop := if firstPairValuationRatio w a < 1 then firstWronskianRatio D w a < firstPairValuationRatio w a * maxWronskianRatio D w a ∧ scaledMinorValuationRatio D w δ a 2 < firstPairValuationRatio w a * maxWronskianRatio D w a
  else firstPairValuationRatio w (existsFrameFlat a) = 1 ∧ eighthPowerGapRatio w a < 1 ∧ pairedWronskianRatio D w a < maxWronskianRatio D w a ∧ maxScaledMinorRatio D w δ a < maxWronskianRatio D w a
def weightedWronskianRatio : Γ := maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2 / (firstPairValuationRatio w a ^ 4 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8))
def maxNonnegative_3 : Γ := max (max ((pairedWronskianRatio D w a * maxWronskianRatio D w a) ^ 2) (weightedWronskianRatio D w a))
  (if eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8 then w (equivPermLam_2 D δ a) ^ 2 else 0)
def derivativeInProof_2 : Γ := maxCoordinateValuation w a * if w (a 0) = maxCoordinateValuation w a then w (equivPerm_6 D δ a)
  else if w (a 2) = maxCoordinateValuation w a then w (equivPerm_8 D δ a) else w (equivPerm_8 D δ ![a 0, a 2, a 1, a 3])
def univSup_4 : Γ := Finset.univ.sup fun k => derivativeInProof_2 D w δ (equivPermLam k a)
def maxNonnegativeNonnegative : Γ := if maxNonnegative_3 D w δ a ≤ (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2 then pairedWronskianRatio D w a * maxWronskianRatio D w a
  else univSup_4 D w δ a
def inlIdentityInr : Γ := maxWronskianRatio D w a / smallerPairValuationRatio w a
def CondSuccCondition : Prop := eighthPowerGapRatio w a < w 4 * smallerPairValuationRatio w a ^ 8
def MaxNonnegativeFullCondition (X : Γ) : Prop := ∃ s, ToMultisetCondition D w δ (resultantIffRoots s a) ∧ maxNonnegative_3 D w δ (resultantIffRoots s a) = X ^ 2 ∧
  maxNonnegativeNonnegative D w δ (resultantIffRoots s a) ≤ w 2 * X
def FullImpl (X : Γ) : Prop := MaxNonnegativeFullCondition D w δ a X ∧ (eighthPowerGapRatio w a = smallerPairValuationRatio w a ^ 8 ∨ w (equivPermLam_2 D δ a) = X)

variable (ζ : F)
def subMemSubmodule (q : Fin 3 × Bool) : Fin 4 → F := resultantIffRoots q.2 (evalEqZero_3 ζ q.1 a)
def xi2 : Γ := if h : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) then maxNonnegative_3 D w δ (subMemSubmodule a ζ h.choose)
  else if h : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 then
    max (firstWronskianRatio D w (subMemSubmodule a ζ h.choose) * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ (subMemSubmodule a ζ h.choose) 2 ^ 2) ^ 2
  else max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) ^ 4
def padicIntIffValuation : Γ := if h : ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q) then maxNonnegativeNonnegative D w δ (subMemSubmodule a ζ h.choose)
  else if h : ∃ q, firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 then univSup_4 D w δ (subMemSubmodule a ζ h.choose) else univSup_4 D w δ a
def PostCarrier (X : Γ) : Prop := (¬ ∃ q, ToMultisetCondition D w δ (subMemSubmodule a ζ q)) ∧ xi2 D w δ a ζ = X ^ 2 ∧ padicIntIffValuation D w δ a ζ ≤ w 2 * X

def algebraMapIdentity : Set F := {g | ∃ i j, g = a i ∨ g = a i ^ 8 + a j ^ 8 ∨ g = a i ^ 8 - a j ^ 8 ∨ g = coordinateWronskian D a i j}
def rangeEqTop : List F := 2 :: List.ofFn a ++ (List.finRange 4).flatMap (fun i => List.ofFn (coordinateWronskian D a i)) ++
  (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun k =>
    let b := equivPermLam k (evalEqZero_3 ζ i a)
    [eighthPowerDifference b, equivPermLam_2 D δ b, equivPerm_6 D δ b, equivPerm_8 D δ b, equivPerm_8 D δ ![b 0, b 2, b 1, b 3]] ++ List.ofFn (scaledDifferentialMinor D δ b)
def algebraMapIff : Set F := univImage 200 (rangeEqTop D δ a ζ)

end Arithmetic.FourTermEighthPowers
