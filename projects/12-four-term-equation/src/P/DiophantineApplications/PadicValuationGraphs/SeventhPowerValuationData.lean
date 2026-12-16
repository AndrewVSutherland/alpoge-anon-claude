import P.DiophantineApplications.PadicValuationGraphs.Complex

noncomputable section
namespace Arithmetic.FourTermSeventhPowers
open Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)

structure SubMatrixRelEqCases (a : Fin 4 → F) : Prop where
  eq : ∑ i, a i ^ 7 = 0
  ne : ∀ i, a i ≠ 0
  off : ∀ i j, i ≠ j → a i ^ 7 + a j ^ 7 ≠ 0
  atTopAlgebraMap : ∃ i j, a i * D (a j) - a j * D (a i) ≠ 0

def coordinateWronskian (a : Fin 4 → F) (i j : Fin 4) : F := a i * D (a j) - a j * D (a i)
def deletedCoordinateMinor (a b : Fin 4 → F) (k : Fin 4) : F :=
  (Matrix.of fun (i j : Fin 3) => ![a (k.succAbove i), D (a (k.succAbove i)), b (k.succAbove i)] j).det
def symbol (δ : F → F) (g h : F) : F := (δ g * D h - δ h * D g) / (g * h)
def lastPairSeventhPowerSum (a : Fin 4 → F) : F := a 2 ^ 7 + a 3 ^ 7
def submoduleSymbol (δ : F → F) (a : Fin 4 → F) : F :=
  lastPairSeventhPowerSum a * symbol D δ (lastPairSeventhPowerSum a / a 3 ^ 7) (a 1 / a 3) / (7 * a 1 ^ 5 * a 3 ^ 5)
def polynomialInProof_46 (a : Fin 4 → F) : F := coordinateWronskian D a 2 3 ^ 5 * (coordinateWronskian D a 1 2 ^ 7 + coordinateWronskian D a 1 3 ^ 7) / a 1 ^ 24
def toFunInvFun (i : Fin 3) (a : Fin 4 → F) : Fin 4 → F := a ∘ Equiv.swap 1 i.succ
def existsFrameFlat (a : Fin 4 → F) : Fin 4 → F := ![a 2, a 3, a 0, a 1]

variable (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)

def maxCoordinateValuation : Γ := Finset.univ.sup fun i => w (a i)
def maxWronskianRatio : Γ := (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) / maxCoordinateValuation w a ^ 2
def pairedWronskianRatio : Γ := max (w (coordinateWronskian D a 0 1)) (w (coordinateWronskian D a 2 3)) / maxCoordinateValuation w a ^ 2
def smallerPairValuationRatio : Γ := min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / maxCoordinateValuation w a
def maxMinorValuationRatio : Γ := (Finset.univ.sup fun k => w (deletedCoordinateMinor D a (δ ∘ a) k)) / maxCoordinateValuation w a ^ 3
def maxNonnegative : Γ :=
  if w (a 0 + a 1) < w (a 1) ∧ w (a 2 + a 3) < w (a 3) then w (submoduleSymbol D δ a) * maxCoordinateValuation w a ^ 3
  else w (deletedCoordinateMinor D a (δ ∘ a) (if max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a then 2 else 0)) / maxCoordinateValuation w a ^ 3
def maxNonnegative_2 : Γ := max (max ((maxWronskianRatio D w a * pairedWronskianRatio D w a) ^ 12)
    ((w (lastPairSeventhPowerSum a) / maxCoordinateValuation w a ^ 7 * maxWronskianRatio D w a ^ 2) ^ 12 / smallerPairValuationRatio w a ^ 59))
  (max (smallerPairValuationRatio w a ^ 11 * maxWronskianRatio D w a ^ 10 * maxNonnegative D w δ a ^ 14) (smallerPairValuationRatio w a * maxNonnegative D w δ a ^ 24))
def dEqAdd : Γ :=
  if h : ∃ i, pairedWronskianRatio D w (toFunInvFun i a) < maxWronskianRatio D w a then maxNonnegative_2 D w δ (toFunInvFun h.choose a)
  else max (maxWronskianRatio D w a) (maxMinorValuationRatio D w δ a) ^ 24
def residueEqZero : Γ := ((∏ i, pairedWronskianRatio D w (toFunInvFun i a)) / maxWronskianRatio D w a) ^ 12

def algebraMapIdentity : Set F := {g | (∃ i, g = a i) ∨ ∃ i j, g = a i + a j ∨ g = a i ^ 7 + a j ^ 7 ∨ g = coordinateWronskian D a i j}
def rangeEqTop : List F := List.ofFn a ++ List.ofFn (deletedCoordinateMinor D a (δ ∘ a)) ++
  (List.finRange 4).flatMap (fun i => List.ofFn (coordinateWronskian D a i) ++ List.ofFn fun j => a i + a j) ++
  (List.finRange 3).flatMap fun i =>
    [lastPairSeventhPowerSum (toFunInvFun i a), submoduleSymbol D δ (toFunInvFun i a), polynomialInProof_46 D (toFunInvFun i a), polynomialInProof_46 D (existsFrameFlat (toFunInvFun i a))]
def algebraMapIff : Set F := univImage 400 (rangeEqTop D δ a)

def arithmeticInProof_224 {R : Type} [CommRing R] (U V W : R) : Fin 6 → Fin 4 → R :=
  ![![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + U*W, 0, 0],
    ![6*U*W + 6*V*W + 5*W^2, 0, 2*U^2 + U*V + U*W, 0],
    ![6*U*V + 5*V^2 + 6*V*W, 2*U^2 + U*V + 6*V*W + 5*W^2, U*V + 2*V^2 + V*W, 0],
    ![5*U^2 + 6*U*V + 2*U*W + 4*V^2 + 6*V*W + 3*W^2, 3*U*V, U^2 + 4*U*V, U],
    ![2*U*V + 5*V^2 + 6*V*W, 6*U^2 + 5*V^2 + 2*V*W + 3*W^2, 4*U*V + V^2, V],
    ![6*U*V + 2*U*W + 5*V^2 + 5*V*W + 5*W^2, 2*U^2 + U*V + 2*V*W + 5*W^2,
      6*U^2 + 5*U*V + 6*V^2 + 5*W^2, W]]
def sig (k : Fin 4) (i : Fin 6) : F :=
  let u := 4 * (a 0 + a 1); let v := 4 * (a 0 + a 2); let t := 4 * (a 0 + a 3)
  let m := arithmeticInProof_224 (u^2) (v^2) (t^2) i
  let x := 4 * u * m 0; let y := 4 * v * m 1; let z := 4 * t * m 2; let s := 3 * u * v * t * m 3
  deletedCoordinateMinor D a (![x+y+z+s, x-y-z+s, -x+y-z+s, -x-y+z+s] + (4 * (m 0 + m 1 + m 2)) • (δ ∘ a)) k / a k ^ 6
def algebraMapLeMul {R : Type} [CommRing R] (s : Fin 6 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![s 0 + 3*s 2 + s 4, 5*s 0 + 4*s 1 + 6*s 3, 3*s 0;
     4*s 1 + 6*s 2 + s 5, 3*s 1, 2*s 1 + 6*s 3;
     4*s 0 + 3*s 2, 2*s 0 + 6*s 1 + 4*s 2 + s 5, 6*s 0 + 2*s 2 + 6*s 4]
def NumberFieldFractionalIdealCondition_3 : Prop := ∀ k, w (a k) = maxCoordinateValuation w a → ∀ i j,
  w ((algebraMapLeMul (sig D δ a k)).adjugate i j) < (maxWronskianRatio D w a * maxCoordinateValuation w a) ^ 2

end Arithmetic.FourTermSeventhPowers
