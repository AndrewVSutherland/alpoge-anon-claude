import P.DiophantineApplications.PadicValuationGraphs.BaseConditionCondition

noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv

def IrreducibleNatDegreeCondition_2 (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def NumberFieldFinrankCondition_16 : Prop := ∀ (k : Type) [Field k] [CharZero k], IrreducibleNatDegreeCondition_2 k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def PlacePrimrecSuccCondition (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, PlaceImpl K v → (∃ t, primrecSucc (v t) = 1) → ∀ i, P i (valuationIdentity v u i)
def IsHomogeneousEvalCondition_2 (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def PlacePrimrecSuccCondition_3 (v : Valuation F Γ) : Prop := PlaceImpl K v ∧ (∃ t, primrecSucc (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (subringIdentity D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : DualNumberInProof 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def MatrixAlgCondition : Prop := ∃ i j, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u ∧ ∀ c : K, ¬ S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1
def valuationIdentity_5 (d : S.Dir) : ℤ := primrecSucc (dEqAdd D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, valuationIdentity_5 u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, valuationIdentity_5 u S d = 0
def IrreducibleAlgebraicNumbersCondition (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
  (k ∉ I → ∃ Y, primrecSucc Y = 0 ∧ normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < dEqAdd D S.finsuppStrictBound S.δ0 u)
end

def submonoidEnd_2 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), SubMatrixRelEqCases D u → P D u
def SubmonoidEndBaseConditionCondition_4 : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => BaseCondition_3 D → PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, IsHomogeneousEvalCondition_2 k → ¬ PlacePrimrecSuccCondition K u fun i e => (k i : ℤ) ∣ e
def SubmonoidEndBaseConditionCondition : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => BaseCondition_3 D → PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ PlacePrimrecSuccCondition_3 D u v

def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  submonoidEnd_2 fun D u => ∀ w δ q, w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → P D u w δ q
def ForAllDataInProof (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : DualNumberInProof 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  submonoidEnd_2 fun {K F} _ _ _ D u => ∀ (S : DualNumberInProof 2 K F D) q0 q, (∃ t, FieldCharZeroCharZeroQuotData S t) → BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 →
    (∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) → P u S q0 q
def SubmonoidEndCondition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    ValuationEvalCondition D B (fun δ q => univImageUniv D δ q u) → Prop) : Prop :=
  submonoidEnd_2 fun {K _} _ _ _ D u => PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, algebraMapIdentity u ⊆ B →
    ∀ C : ValuationEvalCondition D B (fun δ q => univImageUniv D δ q u), P u C

def IsAlgClosedCharZeroCondition_23 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : DualNumberInProof 2 K (RatFunc K) D), D RatFunc.X = 1 → S.AlgOfSizeQuotOfSizeCondition → (∃ t, FieldCharZeroCharZeroQuotData S t) ∧ ∀ d, ∃ t, MaxCondition_4 (S.w d) t
def SubmonoidEndValuationCondition : Prop := submonoidEnd_2 fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → MaxCondition_4 w t →
  ∃ q, BoundMaxOfFnData w δ q
def ModelCondition : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (natDegreeIdentity D δ q (-1) h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 ∧
  w (natDegreeIdentity D δ q h h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * natDegreeIdentity D δ q g (1 + h) - h ^ 2 * natDegreeIdentity D δ q g h - h * subringIdentity D g * (subringIdentity D h - subringIdentity D g)) ≤
      w 2 * max (w (jjImpl D δ g (1 + h))) (w (subringIdentity D g)) * w (subringIdentity D g))
def CenterInvariant : Prop := Val fun D u w δ q => w (u 3) = maxCoordinateValuation w u →
  w (u 1 * jjImpl D δ (u 1 / u 3) (u 2 / u 3) + u 0 * jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * subringIdentity D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * prodMemF D δ q u + u 0 ^ 2 * prodMemF D δ q (u ∘ swap 0 1) - u 0 * u 1 * subringIdentity D (u 2 / u 3) * gam D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * subringIdentity D (u 2 / u 3))) ^ 2
def ForAllDataSizeCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) g h - natDegreeIdentity D S.δ0 q0 g h) ≤ S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 g h ^ 2
def EquivPermCondition_2 : Prop := Val fun D u w δ _ => dEqAdd D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u) ∧
  (pairedWronskianRatio D w u < maxWronskianRatio D w u → dEqAdd D w δ u = maxNonnegative_2 D w δ u)
def ForAllDataValCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ _ => ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u)
def HeightOneSpectrumValuationCondition : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ GamEquivCondition D w δ q (u ∘ σ) E) ∧
  ∀ E, GamEquivCondition D w δ q u E → isUnitIffEval w u E ≤ dEqAdd D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → GamEquivCondition D w δ q (u ∘ σ) E' →
    isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * dEqAdd D w δ u
def InsertUnionCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  GamEquivCondition D S.finsuppStrictBound S.δ0 q0 u E → GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  isUnitIffEval S.finsuppStrictBound u (E - E') ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u
def FilterConditionLogBoundCondition : Prop := Val fun D u w δ q => SubmoduleCondition D w δ q u → pairedWronskianRatio D w u < maxWronskianRatio D w u →
  pairedWronskianRatio D w u < smallerPairValuationRatio w u ^ 2 * maxWronskianRatio D w u ∧ (¬ CondSuccCondition D w u → smallerPairValuationRatio w u < 1 ∧ dEqAdd D w δ u = (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 14) ∧
  (CondSuccCondition D w u → dEqAdd D w δ u = (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8 ∧ maxNonnegative D w δ u < smallerPairValuationRatio w u * maxWronskianRatio D w u ∧
    (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u ∧
    ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 < dEqAdd D w δ u)
def ForAllDataSubCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 _ => ¬ SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → Sub u S
def ForAllDataSubCondition_3 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 _ => SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u → ¬ ArithmeticLevelSevenCondition S.finsuppStrictBound u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u) ∧ (MatrixAlgCondition u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def ForAllDataSubCondition_2 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 _ => SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u → ArithmeticLevelSevenCondition S.finsuppStrictBound u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u)
def ForAllDataNonnegativeCondition : Prop := ForAllDataInProof fun {K F} _ _ _ {D} u S q0 _ => SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u →
  Sub u S ∧ (Flat u S → S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) → S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u →
    (∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, primrecSucc (S.w d (subringIdentity D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def ForAllDataValuationIdentityCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ d B, algebraMapIdentity u ⊆ B → (S.LeadInlCarrier B d → 0 ≤ valuationIdentity_5 u S d) ∧
  (SubalgebraBaseCondition S (q d) B d → ∀ k, 0 ≤ primrecSucc (normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k))
def SubmonoidEndPlaceCondition : Prop := submonoidEnd_2 fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), PlaceImpl K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, valuationIdentity v u i = 0 ∨ a ≤ valuationIdentity v u i) → (∀ g ∈ algebraMapIff D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ primrecSucc (dEqAdd D w δ u)
def ForAllDataPrimrecSuccCondition : Prop := ForAllDataInProof fun {K _} _ _ _ {D} u S _ q => PlacePrimrecSuccCondition K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  ValuationPlaceCondition S (q d) (univImageUniv D (S.δ d) (q d) u) d → normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ primrecSucc (normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k) ∧
  (primrecSucc (normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ valuationIdentity (S.w d) u i)
def SubmonoidEndCondition_2 : Prop := submonoidEnd_2 fun D u => ∀ w w' δ q, ((∀ g ∈ algebraMapIff D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ algebraMapIff D δ u, dEqAdd D w δ u = w g ∧ dEqAdd D w' δ u = w' g) ∧ algebraMapIff D δ u ⊆ univImageUniv D δ q u ∧
  ((∀ g ∈ univImageUniv D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (normedFieldEqNorm D w δ q u k = 0 ∧ normedFieldEqNorm D w' δ q u k = 0) ∨ ∃ g ∈ univImageUniv D δ q u, normedFieldEqNorm D w δ q u k = w g ∧ normedFieldEqNorm D w' δ q u k = w' g)
def InfinitePlaceFinitePlaceCondition_7 : Prop := ForAllDataInProof fun u S _ _ => Sub u S
def SubmonoidEndDualNumberCondition : Prop := submonoidEnd_2 fun {K F} _ _ _ D _ => ∀ (S : DualNumberInProof 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  PrimrecSuccBaseCondition S X → S.finsuppStrictBound g = 1 → (∀ a : K, ¬ S.finsuppStrictBound (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.finsuppStrictBound (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (primrecSucc (S.w d g) < 0 → (l : ℤ) ∣ primrecSucc (S.w d g)) ∧ ∀ i, 0 < primrecSucc (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ primrecSucc (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def ForAllDataPermCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → IrreducibleAlgebraicNumbersCondition u S q I → MatrixAlgCondition u S →
  (∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u) → ∃ σ : Perm (Fin 4), pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < maxWronskianRatio D S.finsuppStrictBound u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def PointImpl : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, PlacePrimrecSuccCondition_3 D u v → generatorsCondition 2 K (univImageUniv D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * dEqAdd D w δ u < normedFieldEqNorm D w δ q u k

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
def IsPrimeTrdegCondition (k : Fin 4 → ℕ) : Prop := ∀ x d, ValuationPlaceCondition (C.S x) (C.q x d) (univImageUniv D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ valuationIdentity ((C.S x).w d) u i
def CoeffFinsuppCondition (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u = X) ∧ ∀ x, IrreducibleAlgebraicNumbersCondition u (C.S x) (C.q x) I
end

def PermCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => (∃ I, CoeffFinsuppCondition u C I) ∧ (IsPrimeTrdegCondition u C (fun _ => 7) ∨ ∀ x d k,
  normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * dEqAdd D ((C.S x).w d) ((C.S x).δ d) u)
def NumberFieldMvPolynomialCondition_53 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → CoeffFinsuppCondition u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  MatrixAlgCondition u (C.S x) ∧ pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < maxWronskianRatio D (C.S x).finsuppStrictBound u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def UnivPermCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => CoeffFinsuppCondition u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  MatrixAlgCondition u (C.S x) → ¬ pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < maxWronskianRatio D (C.S x).finsuppStrictBound u
def PermNonnegativeCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, CoeffFinsuppCondition u C {σ 0, σ 1} →
  MatrixAlgCondition u (C.S x) → ¬ pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < maxWronskianRatio D (C.S x).finsuppStrictBound u
def ArithmeticLevelSevenCondition_3 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => CoeffFinsuppCondition u C ∅ → (∃ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) →
  ∀ k, IsHomogeneousEvalCondition_2 k → ¬ IsPrimeTrdegCondition u C k
def ArithmeticLevelSevenCondition_4 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => CoeffFinsuppCondition u C ∅ → (∀ x, NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) →
  ∀ k, IsHomogeneousEvalCondition_2 k → ¬ IsPrimeTrdegCondition u C k

def AlgImpl : Prop := SubmonoidEndValuationCondition ∧ ModelCondition ∧ CenterInvariant ∧ ForAllDataSizeCondition
def Loc : Prop := AlgImpl ∧ EquivPermCondition_2 ∧ ForAllDataValCondition ∧ HeightOneSpectrumValuationCondition ∧ InsertUnionCondition ∧ FilterConditionLogBoundCondition
def placeMax : Prop := Loc ∧ ForAllDataSubCondition ∧ ForAllDataSubCondition_3 ∧ ForAllDataSubCondition_2 ∧ ForAllDataNonnegativeCondition ∧ InfinitePlaceFinitePlaceCondition_7 ∧ ForAllDataValuationIdentityCondition ∧ SubmonoidEndPlaceCondition ∧ ForAllDataPrimrecSuccCondition ∧ SubmonoidEndCondition_2
def CenterInvariantDualCondition : Prop := ModelCondition → CenterInvariant
def LiftCondition_81 : Prop := AlgImpl → EquivPermCondition_2
def AlgPlaceMaxCondition : Prop := AlgImpl → EquivPermCondition_2 → ForAllDataValCondition
def AlgPlaceMaxCondition_2 : Prop := AlgImpl → EquivPermCondition_2 → HeightOneSpectrumValuationCondition
def AlgPlaceMaxCondition_3 : Prop := AlgImpl → EquivPermCondition_2 → HeightOneSpectrumValuationCondition → InsertUnionCondition
def ArithmeticPointsCondition : Prop := AlgImpl → EquivPermCondition_2 → FilterConditionLogBoundCondition
def PlaceMaxPadicAlgClCondition : Prop := EquivPermCondition_2 → ForAllDataSubCondition → ForAllDataSubCondition_3 → ForAllDataSubCondition_2 → ForAllDataNonnegativeCondition → InfinitePlaceFinitePlaceCondition_7
def AbcStatementRelativeInequalityAt : Prop := IsAlgClosedCharZeroCondition → IsAlgClosedCharZeroCondition_23 → placeMax → IrreducibleNatDegreeCondition_2 (PadicAlgCl 2)
def SpanCondition_4 : Prop := IrreducibleNatDegreeCondition_2 (PadicAlgCl 2) → NumberFieldFinrankCondition_16
def LiftPairConditionCondition : Prop := PermCondition → NumberFieldMvPolynomialCondition_53 → UnivPermCondition → PermNonnegativeCondition → ArithmeticLevelSevenCondition_3 → ArithmeticLevelSevenCondition_4 → SubmonoidEndCondition_2 → PointImpl → SubmonoidEndBaseConditionCondition_4 ∧ SubmonoidEndBaseConditionCondition
def LocPointCondition_3 : Prop := Loc → ForAllDataSubCondition
def LocPointCondition : Prop := Loc → ForAllDataSubCondition_3
def LocPointCondition_2 : Prop := Loc → ForAllDataSubCondition_2
def LocPointCondition_4 : Prop := Loc → ForAllDataNonnegativeCondition
def LocPointCondition_5 : Prop := Loc → ForAllDataPermCondition
def LocPointCondition_6 : Prop := Loc → PointImpl
def PlaceMaxPermConditionCondition : Prop := placeMax → PermCondition
def ArithmeticCondition_159 : Prop := placeMax → ForAllDataPermCondition → NumberFieldMvPolynomialCondition_53
def PlaceMaxCondition_4 : Prop := placeMax → UnivPermCondition
def PlaceMaxCondition_3 : Prop := placeMax → PermNonnegativeCondition
def PlaceMaxCondition_8 : Prop := placeMax → SubmonoidEndDualNumberCondition → ArithmeticLevelSevenCondition_3
def PlaceMaxCondition_7 : Prop := placeMax → SubmonoidEndDualNumberCondition → ArithmeticLevelSevenCondition_4

theorem hyperbolicGtAck (l : IsAlgClosedCharZeroCondition) (a1 : IsAlgClosedCharZeroCondition_23) (a2 : SubmonoidEndValuationCondition) (a3 : ModelCondition) (a4Impl : CenterInvariantDualCondition) (ackBound_2 : ForAllDataSizeCondition) (b1Impl : LiftCondition_81)
    (b2Impl : AlgPlaceMaxCondition) (b3Impl : AlgPlaceMaxCondition_2) (b4Impl : AlgPlaceMaxCondition_3) (pointSubmoduleLePow : ArithmeticPointsCondition) (c1 : LocPointCondition_3) (c2 : LocPointCondition)
    (c3Impl : LocPointCondition_2) (ofNatCond : LocPointCondition_4) (ofNatCond_2 : PlaceMaxPadicAlgClCondition) (d1 : ForAllDataValuationIdentityCondition) (d2 : SubmonoidEndPlaceCondition) (d3 : ForAllDataPrimrecSuccCondition)
    (mulLePow : SubmonoidEndCondition_2) (e1 : AbcStatementRelativeInequalityAt) (e2 : SpanCondition_4) (f1 : SubmonoidEndDualNumberCondition) (f2 : LocPointCondition_5) (f3Impl : LocPointCondition_6)
    (g1 : PlaceMaxPermConditionCondition) (g2 : ArithmeticCondition_159) (continuousLinearMapInProof : PlaceMaxCondition_4) (subgroupInProof_2 : PlaceMaxCondition_3)
    (decayLog : PlaceMaxCondition_8) (liftExistsNatGe : PlaceMaxCondition_7) (impLieMem : LiftPairConditionCondition) : NumberFieldFinrankCondition_16 ∧ SubmonoidEndBaseConditionCondition_4 ∧ SubmonoidEndBaseConditionCondition :=
  have A : AlgImpl := ⟨a2, a3, a4Impl a3, ackBound_2⟩
  have L : Loc := ⟨A, b1Impl A, b2Impl A (b1Impl A), b3Impl A (b1Impl A), b4Impl A (b1Impl A) (b3Impl A (b1Impl A)), pointSubmoduleLePow A (b1Impl A)⟩
  have G : placeMax := ⟨L, c1 L, c2 L, c3Impl L, ofNatCond L, ofNatCond_2 (b1Impl A) (c1 L) (c2 L) (c3Impl L) (ofNatCond L), d1, d2, d3, mulLePow⟩
  ⟨e2 (e1 l a1 G), impLieMem (g1 G) (g2 G (f2 L)) (continuousLinearMapInProof G) (subgroupInProof_2 G) (decayLog G f1) (liftExistsNatGe G f1) mulLePow (f3Impl L)⟩

end Arithmetic.LevelSeven
