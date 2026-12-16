import P.DiophantineApplications.PadicValuationGraphs.SeventhPowerValuationData

noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers

variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)

def MaxCondition_4 (t : F) : Prop := t ≠ 0 ∧ (∀ a b, w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2)) ∧
  ∀ g, ∃ a b, w (g - a ^ 2 - t * b ^ 2) ≤ w 2 * w g

structure BoundMaxOfFnData : Prop where
  bound : ∀ g, w (q g) ≤ w g ^ 2
  add : ∀ g h, w (q (g + h) - q g - q h - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤
    w 2 * max (w g) (w h) ^ 2
  mul : ∀ g h, w (q (g * h) - g ^ 2 * q h - h ^ 2 * q g - ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤
    w 2 * (w g * w h) ^ 2

def subringIdentity (g : F) : F := D g / g
def jjImpl (g h : F) : F := symbol D δ g h / 2
def natDegreeIdentity (g h : F) : F :=
  jjImpl D δ g h ^ 2 + q g / g ^ 2 * subringIdentity D h ^ 2 + q h / h ^ 2 * subringIdentity D g ^ 2 + subringIdentity D g * subringIdentity D h
def size (g h : F) : Γ := max (w (jjImpl D δ g h)) (max (w (subringIdentity D g)) (w (subringIdentity D h)))
def prodMemF : F := natDegreeIdentity D δ q (-u 1 / u 3) (-u 2 / u 3)
def gam_3 : F := let b := (u 0 + u 1) / u 3; let U := -u 1 / u 3
  (b ^ 2 * natDegreeIdentity D δ q U b + b * subringIdentity D U * (subringIdentity D b - subringIdentity D U)) / (1 + b) ^ 2
def gam : F := subringIdentity D (u 0 / u 1) + subringIdentity D (u 2 / u 3)

structure SubMatrixRelEqCases : Prop where
  eq : ∑ i, u i = 0
  ne : ∀ i, u i ≠ 0
  off : ∀ i j, i ≠ j → u i + u j ≠ 0
  atTopAlgebraMap : ∃ i j, D (u i / u j) ≠ 0

def pp (i j : Fin 4) : Γ := w (u i * u j * subringIdentity D (u i / u j) ^ 7) / maxCoordinateValuation w u ^ 2
def maxWronskianRatio : Γ := Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
def pairedWronskianRatio : Γ := max (pp D w u 0 1) (pp D w u 2 3)
def matrixIdentityEqToP : Γ := w ((∏ i, u i) * jjImpl D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / maxCoordinateValuation w u ^ 4
def nonnegativeMaxNonnegative : F := (u 0 + u 1) * jjImpl D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / (u 1 * u 3)
def CondSuccCondition : Prop := pairedWronskianRatio D w u < maxWronskianRatio D w u ∧ w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3)
def maxNonnegative : Γ := if CondSuccCondition D w u then w ((∏ i, u i) * nonnegativeMaxNonnegative D δ u ^ 7) * maxCoordinateValuation w u ^ 3
  else if w (u 0) = maxCoordinateValuation w u then matrixIdentityEqToP D w δ u else matrixIdentityEqToP D w δ (existsFrameFlat u)
def maxNonnegative_2 : Γ := max (max ((maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7)
    (((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7))
  (max ((smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8) (maxNonnegative D w δ u ^ 14))
def NonnegativeMaxNonnegativeCondition : Prop := ∃ i, pairedWronskianRatio D w (toFunInvFun i u) < maxWronskianRatio D w u
def dEqAdd : Γ := if h : NonnegativeMaxNonnegativeCondition D w u then maxNonnegative_2 D w δ (toFunInvFun h.choose u)
  else max (maxWronskianRatio D w u) (Finset.univ.sup fun k => matrixIdentityEqToP D w δ (u ∘ Equiv.swap 0 k)) ^ 14

def GamEquivCondition (E : F) : Prop := (CondSuccCondition D w u ∧ E = gam_3 D δ q u / u 0) ∨ ((∀ i, ¬ CondSuccCondition D w (toFunInvFun i u)) ∧
  ((w (u 0) = maxCoordinateValuation w u ∧ E = prodMemF D δ q u / u 0) ∨ (w (u 0) < maxCoordinateValuation w u ∧ w (u 2) = maxCoordinateValuation w u ∧ w (u 3) = maxCoordinateValuation w u ∧
    E = u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2)))
def isUnitIffEval (E : F) : Γ := w ((∏ i, u i) ^ 2 * E ^ 7 / u 0) ^ 7
def SubmoduleCondition : Prop := ∀ (σ : Equiv.Perm (Fin 4)) E, GamEquivCondition D w δ q (u ∘ σ) E → isUnitIffEval w (u ∘ σ) E < dEqAdd D w δ u
def ArithmeticLevelSevenCondition : Prop := ∀ i j, w (u i + u j) < maxCoordinateValuation w u

def algebraMapIdentity : Set F := {g | (∃ i, g = u i) ∨ ∃ i j, g = u i + u j}
def rangeEqTop : List F := 2 :: List.ofFn u ++
  (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++ List.ofFn (fun j => subringIdentity D (u i / u j)) ++
    (List.finRange 4).flatMap fun j => List.ofFn fun k => jjImpl D δ (u i / u k) (u j / u k)) ++
  List.ofFn fun i => nonnegativeMaxNonnegative D δ (toFunInvFun i u)
def algebraMapIff : Set F := univImage 400 (rangeEqTop D δ u)

def normedFieldEqNorm (k : Fin 4) : Γ := if h : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧ GamEquivCondition D w δ q (u ∘ c.1) c.2
  then isUnitIffEval w (u ∘ h.choose.1) h.choose.2 else 0
def gamEquiv : List F := [gam_3 D δ q u, prodMemF D δ q u,
  u 0 * prodMemF D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + subringIdentity D (u 1 / u 3) * gam D u / u 2,
  u 0 * subringIdentity D (u 0 / u 3) ^ 7 - u 1 * subringIdentity D (u 1 / u 3) ^ 7]
def univImageUniv : Set F := univImage 400 (rangeEqTop D δ u ++
  (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => gamEquiv D δ q (u ∘ σ))
def valuationIdentity (i : Fin 4) : ℤ := primrecSucc (w (u i)) - primrecSucc (maxCoordinateValuation w u)

end Arithmetic.LevelSeven
