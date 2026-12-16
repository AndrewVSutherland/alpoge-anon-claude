import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := subringIdentity D (u 1 / u 3)
def tA : F := subringIdentity D (u 0 / u 1) / lam D u
def mvPolynomialInProof_56 : F := jjImpl D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def adjoinEqA (c : F) : F := tA D u + D (tA D u) / lam D u + c * tA D u ^ 2
def pointSubmodule_2 (c : F) : F := δ (tA D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (tA D u) / lam D u + c * tA D u * 2 * mvPolynomialInProof_56 D δ u
def pderivDivisibility : F := deletedCoordinateMinor D u (fun i => D (D (u i))) 0
def sumIdentityUnfoldEq : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def finCasesExacts : Γ := w (u 0 * u 1 * u 3 * adjoinEqA D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def maxInProof : Γ := w (u 0 * u 1 * pointSubmodule_2 D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / maxCoordinateValuation w u ^ 2
def zzImpl : Γ := if w (u 2) = w (u 3) then finCasesExacts D w (sumIdentityUnfoldEq w u) else finCasesExacts D w (existsFrameFlat (sumIdentityUnfoldEq w u))
def maxMatrix : Γ := maxInProof D w δ (sumIdentityUnfoldEq w u)
def matrixInProof_43 : Γ := max (maxMatrix D w δ u) (maxMatrix D w δ (existsFrameFlat u))
def SubDegLowFlagData (Θ : Γ) : Prop := w (u 3) = maxCoordinateValuation w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * tA D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * mvPolynomialInProof_56 D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (sumIdentityUnfoldEq w u)) = L ∧ w (u 0 + u 1) < maxCoordinateValuation w u ∧
  SubDegLowFlagData D w δ (sumIdentityUnfoldEq w u) Θ ∧ SubDegLowFlagData D w δ (existsFrameFlat (sumIdentityUnfoldEq w u)) Θ
def subringIdentityPderivDivisibility : Set F := algebraMapIdentity u ∪ {g | (∃ i j, g = subringIdentity D (u i / u j)) ∨ g = pderivDivisibility D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def univImageUniv_2 : Set F := univImage 100 (rangeEqTop D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  mvPolynomialInProof_56 D δ (u ∘ σ) :: nonnegativeMaxNonnegative D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [adjoinEqA D (u ∘ σ) c, pointSubmodule_2 D δ (u ∘ σ) c])
variable (K) in
def PlacePrimrecSuccCondition_5 (r : ℤ) (v : Valuation F Γ) : Prop := PlaceImpl K v ∧ (∃ t, primrecSucc (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : DualNumberInProof 2 K F D)
def PrimrecSuccOneCondition (L Θ : Γ) : Prop := L ≠ 0 ∧ primrecSucc L = 0 ∧ Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ ≤ S.finsuppStrictBound 2 ∧ One D S.finsuppStrictBound S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def DirPrimrecSuccCondition (Θ : Γ) : Prop := zzImpl D S.finsuppStrictBound u ≤ S.finsuppStrictBound 8 ^ 4 * Θ ^ 2 ∧ ∀ d, zzImpl D (S.w d) u ≤ S.finsuppStrictBound 8 ^ 4 * Θ ^ 2
def MatrixCondition_34 (Θ : Γ) : Prop := S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u ∧ ∀ d, matrixInProof_43 D (S.w d) (S.δ d) u ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u
end

def ValuationEvalCondition.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : ValuationEvalCondition D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v hvImpl hb => have ⟨x, d, a, b⟩ := C.marks v hvImpl hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }

def SubmonoidEndBaseConditionCondition_2 : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => PairSpaceCondition D → BaseCondition_3 D → PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, PlacePrimrecSuccCondition_5 K u 1 v → ∀ v', PlaceImpl K v' → (∃ t, primrecSucc (v' t) = 1) → ∑ i, valuationIdentity v' u i ∣ 8 ∨ ∀ i, valuationIdentity v' u i = 0
def SubmonoidEndBaseConditionCondition_3 : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => BaseCondition_3 D → PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ PlacePrimrecSuccCondition_5 K u 7 v

def LieRingLieAlgebraCondition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DualNumberInProof 2 K F D → Γ → Prop) : Prop :=
  submonoidEnd_2 fun {K F} _ _ _ D u => ∀ (S : DualNumberInProof 2 K F D) L Θ, PrimrecSuccOneCondition u S L Θ → P u S Θ
def SubmonoidEndCondition_3 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → DualNumberInProof 2 K F D) → Γ → Prop) : Prop :=
  submonoidEnd_2 fun {K _} _ _ _ D u => PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, subringIdentityPderivDivisibility D u ⊆ B →
    ∀ (C : ValuationEvalCondition D B fun δ _ => univImageUniv_2 D δ u) L Θ, (∀ x, PrimrecSuccOneCondition u (C.S x) L Θ) → P u C.S Θ

def PrimCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => CoeffFinsuppCondition u C ∅ ∧ ∀ x d k,
  normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * dEqAdd D ((C.S x).w d) ((C.S x).δ d) u
def ENNRealOfRealCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {_} u {_} C => ∀ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, PrimrecSuccOneCondition u (C.S y) L Θ
def MaxCondition_40 : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, logLeNatAbs (max (zzImpl D (S.w d) u) (S.finsuppStrictBound 8 ^ 4 * Θ ^ 2)) = logLeNatAbs (max (zzImpl D S.finsuppStrictBound u) (S.finsuppStrictBound 8 ^ 4 * Θ ^ 2))) ∧
  (S.finsuppStrictBound 8 ^ 4 * Θ ^ 2 < zzImpl D S.finsuppStrictBound u → (∀ d, zzImpl D (S.w d) u ≤ zzImpl D S.finsuppStrictBound u) → ∀ d, zzImpl D (S.w d) u = zzImpl D S.finsuppStrictBound u)
def MatrixPrimrecSuccCondition : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ => DirPrimrecSuccCondition u S Θ → (MatrixAlgCondition u S → S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ Y < max (matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (S.finsuppStrictBound 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, existsFrameFlat u],
    logLeNatAbs (max (maxMatrix D (S.w d) (S.δ d) b) Y) = logLeNatAbs (max (maxMatrix D S.finsuppStrictBound S.δ0 b) Y)
def MaxMatrixMatrixCondition : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ => DirPrimrecSuccCondition u S Θ → MatrixCondition_34 u S Θ → ¬ MatrixAlgCondition u S → ∀ b ∈ [u, existsFrameFlat u],
  maxMatrix D S.finsuppStrictBound S.δ0 b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u → ∀ d, maxMatrix D (S.w d) (S.δ d) b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u
def MaxMatrixMatrixCondition_2 : Prop := LieRingLieAlgebraCondition fun {_ _} _ _ _ {D} u S Θ => DirPrimrecSuccCondition u S Θ → MatrixCondition_34 u S Θ → MatrixAlgCondition u S →
  ∃ b ∈ [u, existsFrameFlat u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ maxMatrix D (S.w d) (S.δ d) b = matrixInProof_43 D S.finsuppStrictBound S.δ0 u
def PrimrecSuccMaxCondition_2 : Prop := LieRingLieAlgebraCondition fun {K _} _ _ _ {D} u S _ => PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  ValuationPlaceCondition S q (univImageUniv_2 D (S.δ d) u) d → 0 ≤ primrecSucc (zzImpl D (S.w d) u) ∧ ∀ b ∈ [sumIdentityUnfoldEq (S.w d) u, existsFrameFlat (sumIdentityUnfoldEq (S.w d) u)],
    primrecSucc (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ primrecSucc (maxInProof D (S.w d) (S.δ d) b) ∧
    (8 ∣ primrecSucc (S.w d (b 0 / b 1)) → 0 ≤ primrecSucc (S.w d (b 0 / b 1 * tA D b ^ 8)) ∧
      0 ≤ primrecSucc (S.w d (b 0 / b 1 * mvPolynomialInProof_56 D (S.δ d) b ^ 8))) ∧ (primrecSucc (S.w d (b 0 / b 1)) ≠ 0 →
    (maxInProof D (S.w d) (S.δ d) b ≠ 0 → primrecSucc (maxInProof D (S.w d) (S.δ d) b) = 0 → primrecSucc (S.w d (b 0 / b 1)) = 8 ∧
      maxInProof D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (tA D b * mvPolynomialInProof_56 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      zzImpl D (S.w d) u = S.w d (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (zzImpl D (S.w d) u ≠ 0 → primrecSucc (zzImpl D (S.w d) u) = 0 → primrecSucc (S.w d (b 0 / b 1)) = 8 ∧
      zzImpl D (S.w d) u = S.w d (b 0 * b 1 * (tA D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def PderivDivisibilityCountCondition : Prop := SubmonoidEndCondition_3 fun {_ _} _ _ _ {D _} u S Θ => (∀ x, DirPrimrecSuccCondition u (S x) Θ) ∨
  (pderivDivisibility D u ≠ 0 ∧ D (pderivDivisibility D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).finsuppStrictBound 2 ^ 7 < Θ)
def SubmonoidEndEdgeCondition : Prop := SubmonoidEndCondition_3 fun u S Θ => ¬ ∀ x, DirPrimrecSuccCondition u (S x) Θ
def CountImpl : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => PairSpaceCondition D → PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → pderivDivisibility D u ≠ 0 →
  D (pderivDivisibility D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, PlaceImpl K v → (∃ t, primrecSucc (v t) = 1) →
    ∑ i, valuationIdentity v u i ∣ 8 ∨ ∀ i, valuationIdentity v u i = 0

def PermConditionValConditionCondition : Prop := PermCondition → NumberFieldMvPolynomialCondition_53 → UnivPermCondition → PermNonnegativeCondition → ArithmeticLevelSevenCondition_3 → ArithmeticLevelSevenCondition_4 → PrimCondition
def ValCondition_4 : Prop := placeMax → PrimCondition → ENNRealOfRealCondition
def MaxConditionCountCondition : Prop := MaxCondition_40 → PrimrecSuccMaxCondition_2 → PderivDivisibilityCountCondition
def PlaceMaxCondition_5 : Prop := MatrixPrimrecSuccCondition → MaxMatrixMatrixCondition → MaxMatrixMatrixCondition_2 → PrimrecSuccMaxCondition_2 → SubmonoidEndEdgeCondition
def ModelConditionCondition_14 : Prop := ENNRealOfRealCondition → PderivDivisibilityCountCondition → SubmonoidEndEdgeCondition → CountImpl → SubmonoidEndBaseConditionCondition_2 ∧ SubmonoidEndBaseConditionCondition_3

end Arithmetic.LevelSeven
