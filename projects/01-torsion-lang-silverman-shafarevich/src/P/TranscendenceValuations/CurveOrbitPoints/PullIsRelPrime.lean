import P.TranscendenceValuations.CurveOrbitPoints.Lift
import P.TranscendenceValuations.ProjectiveEndomorphisms.DPosPull
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial IntermediateField FunctionFieldHeights Matrix
open ValuationHeightToolkit (totalDegreeEqAeval algebraicIndependentEqZero)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition CharZeroValuationSubringCondition_3 Lift MvPolynomialAevalCondition IsAlgClosedMvPolynomialCondition_2 IsAlgClosedCharZeroCondition_4 EncArrCondition AnalyticOnNhdMapsToCondition PolynomialDifferentiableCondition)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def PderivGtCondition (f : EncPrimrecCondition κ 2) (q : addSubmonoidInProof κ 2) : Prop := Prime q ∧ SubfieldWittVectorCondition q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def SubElimCondition (f : EncPrimrecCondition κ 2) (A : addSubmonoidInProof κ 2) : Prop := SubfieldWittVectorCondition A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, PderivGtCondition f q ∧ E ∣ (f.pow m).pull q
def IsClosedIsOpenCondition (f : EncPrimrecCondition κ 2) : Prop := ∀ G : addSubmonoidInProof κ 2, G ≠ 0 → ∃ E, Prime E ∧ SubElimCondition f E ∧ ¬ E ∣ G
def AddSubmonoidIsHomogeneousCondition_2 (f : EncPrimrecCondition κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → addSubmonoidInProof κ 2) (ψ : EncPrimrecCondition κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure mvPolynomialInProof_2 (f : EncPrimrecCondition κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (totalDegreeEqAeval x)) u
  matrixInProof_96 : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : EncPrimrecCondition κ 2) : addSubmonoidInProof Ω 2 →ₐ[Ω] addSubmonoidInProof Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def SubalgebraCondition (f : EncPrimrecCondition κ 2) (b : ℕ) (q : addSubmonoidInProof Ω 2) : Prop :=
  Prime q ∧ SubfieldWittVectorCondition q ∧ ∀ i, ∃ r, SubfieldWittVectorCondition r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def prodGt (q : addSubmonoidInProof Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure PrImpl (m : ℕ) (ι : Fin 3 → addSubmonoidInProof κ 1) (q : addSubmonoidInProof κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def mvPolynomialEqAeval (ι : Fin 3 → addSubmonoidInProof κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev ContainsSpecialLinearCardCondition_6 : Type := Fin 3 ⊕ Fin 2
def IsWeightedHomogeneousElimCondition_2 (P : MvPolynomial ContainsSpecialLinearCardCondition_6 κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def AevalMatrixCondition (R : Finset (MvPolynomial ContainsSpecialLinearCardCondition_6 κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure EvalDistinctExpSymCondition (f : EncPrimrecCondition κ 2) (l : ℕ) (ψ : EncPrimrecCondition κ 1) (R : Finset (MvPolynomial ContainsSpecialLinearCardCondition_6 κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  hMem_15 : ∀ P ∈ R, ∃ e, IsWeightedHomogeneousElimCondition_2 P e
  fwd : ∀ (y : Fin 3 → κ) s, AevalMatrixCondition R y s → AevalMatrixCondition R ((f.pow l).eNNRealIdentity y) (ψ.eNNRealIdentity s)
  base : ∀ y : Fin 3 → κ, (∀ s, AevalMatrixCondition R ((f.pow l).eNNRealIdentity y) s) → ∀ s, AevalMatrixCondition R y s
def NumberFieldSubringCondition (f : EncPrimrecCondition κ 2) (Y : Set (ContainsSpecialLinearCardCondition_6 → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial ContainsSpecialLinearCardCondition_6 κ) e, EvalDistinctExpSymCondition f l ψ R →
  (∀ i, IsWeightedHomogeneousElimCondition_2 (A i) e) → (∀ z ∈ Y, AevalMatrixCondition R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, AevalMatrixCondition R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def SubmoduleCondition_10 (Y : Set (ContainsSpecialLinearCardCondition_6 → κ)) : Prop := ∀ G : addSubmonoidInProof κ 2, SubfieldWittVectorCondition G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def submoduleInProof_26 (f : EncPrimrecCondition κ 2) (kt : Subfield κ) (Y : Set (ContainsSpecialLinearCardCondition_6 → κ)) : Prop := ∀ A B, SubElimCondition f A → SubElimCondition f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure MatrixIntermediateFieldCondition_6 (f : EncPrimrecCondition κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → addSubmonoidInProof κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.eNNRealIdentity (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  evalDistinct : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.arithmeticEqMvPolynomial ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, SubfieldWittVectorCondition A → SubfieldWittVectorCondition B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, SubfieldWittVectorCondition A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  isRelPrimeBind : ∀ j (A B : addSubmonoidInProof κ 2), SubfieldWittVectorCondition A → SubfieldWittVectorCondition B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, SubfieldWittVectorCondition H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev frameInProof (κ : Type) [Field κ] : Type := FractionRing (addSubmonoidInProof κ 2)
def finrankIdentity (A B : addSubmonoidInProof κ 2) : frameInProof κ := algebraMap _ _ A / algebraMap _ _ B
def intermediateFieldFrame (κ : Type) [Field κ] : IntermediateField κ (frameInProof κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => finrankIdentity (X i.1) (X i.2))
structure MatrixSymCondition (f : EncPrimrecCondition κ 2) (T : Set (addSubmonoidInProof κ 2)) (O : IntermediateField κ (frameInProof κ)) : Prop where
  lt : O < intermediateFieldFrame κ
  proveClosedDistanceConstraints : ∀ a ∈ intermediateFieldFrame κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, finrankIdentity A B ∈ O → finrankIdentity (f.pull A) (f.pull B) ∈ O
  boundedDegreeRename_2 : ∀ (r m : ℕ) (A : Fin (r + 1) → addSubmonoidInProof κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, finrankIdentity (A i) (A 0) ∈ O

structure AddSubmonoidStepPullPullData (f : EncPrimrecCondition κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → addSubmonoidInProof Ω 1) (q : ℕ → addSubmonoidInProof Ω 2) (φ : ℕ → EncPrimrecCondition Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ PrImpl (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : EncPrimrecCondition κ 2) (ι : Fin 3 → addSubmonoidInProof Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (addSubmonoidInProof κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, SubfieldWittVectorCondition G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).eNNRealIdentity y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (mvPolynomialEqAeval ι t) G = 0 ∧ aeval (mvPolynomialEqAeval ι t') G = 0) → ∃ c : Ω, t' = c • t
structure lamInProof_5 (f : EncPrimrecCondition κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → addSubmonoidInProof κ 1) (q : ℕ → addSubmonoidInProof κ 2)
    (φ : ℕ → EncPrimrecCondition κ 1) (Y : ℕ → Set (ContainsSpecialLinearCardCondition_6 → κ)) : Prop where
  chartAtEqFderiv : AddSubmonoidStepPullPullData f b m ι q φ
  subfieldIdentity_2 : ∀ j i, subalgebraInProof kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  addIdentity_265 : ∀ j, (∀ z ∈ Y j, z ∘ .inl = mvPolynomialEqAeval (ι j) (z ∘ .inr)) ∧ ∀ G : addSubmonoidInProof κ 1, SubfieldWittVectorCondition G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, NumberFieldSubringCondition f (Y j)
structure subgroupInProof_3 (f : EncPrimrecCondition κ 2) (kt : Subfield κ) (subfieldInProof_130 : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → addSubmonoidInProof Ω 1)
    (q : ℕ → addSubmonoidInProof Ω 2) (φ : ℕ → EncPrimrecCondition Ω 1) : Prop where
  chartAtEqFderiv : AddSubmonoidStepPullPullData f b m ι q φ
  proveClosedDistanceConstraints : IsAlgebraicSubfieldCondition subfieldInProof_130
  subfieldIdentity_2 : ∀ j i, subalgebraInProof subfieldInProof_130 ((φ j).F i)
  pts : MvPolynomialAevalCondition kt (Subtype.val : subfieldInProof_130 → Ω)
  gen : ∀ G : addSubmonoidInProof κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), EvalDistinctExpSymCondition f l ψ R → M.det ≠ 0 → (∀ t, AevalMatrixCondition R (mvPolynomialEqAeval (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → EncPrimrecCondition Ω 1) : ℕ → EncPrimrecCondition Ω 1
  | 0 => EncPrimrecCondition.ackMembership Ω 1
  | n + 1 => (comp φ n).pullDPos (φ n)
def SubIffFamCondition_2 (Φ : EncPrimrecCondition Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.arithmeticEqMvPolynomial = 0

def submoduleMatrix_10 (P : ∀ (κ : Type) [Field κ], EncPrimrecCondition κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : EncPrimrecCondition κ 2), 2 ≤ f.d → P κ f
def submoduleMatrix_4 (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], EncPrimrecCondition κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : EncPrimrecCondition κ 2), 2 ≤ f.d → P κ Ω f

def IsAlgClosedPrimeCondition_6 : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : EncPrimrecCondition κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (SubfieldWittVectorCondition p → SubfieldWittVectorCondition q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def SpanAdjoinCondition : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → addSubmonoidInProof κ 1) q, PrImpl m ι q →
  (∀ G, SubfieldWittVectorCondition G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (totalDegreeEqAeval (mvPolynomialEqAeval ι t))) ∧
  (∀ ι', PrImpl m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, mvPolynomialEqAeval ι' t = mvPolynomialEqAeval ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], PrImpl m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : EncPrimrecCondition κ 2) (φ : EncPrimrecCondition κ 1) (ι' : Fin 3 → addSubmonoidInProof κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.eNNRealIdentity t' = a • φ.eNNRealIdentity t →
      mvPolynomialEqAeval ι t' = a' • mvPolynomialEqAeval ι t → eval (mvPolynomialEqAeval ι t) f.arithmeticEqMvPolynomial ≠ 0 → ∃ a'' : κ, t' = a'' • t
def SubmoduleMatrixPrimeCondition : Prop := submoduleMatrix_10 fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def SubmoduleMatrixMvPolynomialCondition : Prop := submoduleMatrix_10 fun _ _ f => SubElimCondition f f.arithmeticEqMvPolynomial → IsClosedIsOpenCondition f ∨ AddSubmonoidIsHomogeneousCondition_2 f
def NumberFieldSubringCondition_3 : Prop := submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → mvPolynomialInProof_2 (f.pow l) x φ u → u ∈ adjoin κ (totalDegreeEqAeval x) → AddSubmonoidIsHomogeneousCondition_2 f
def SubmoduleMatrixAlgebraicCondition_2 : Prop := submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : addSubmonoidInProof Ω 2, G ≠ 0 ∧ ∀ q, SubalgebraCondition f b q → eval x q = 0 → q ∣ G
def SubmoduleMatrixAlgebraicCondition : Prop := submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, SubalgebraCondition f b q → eval x q = 0 → (∀ c ∈ prodGt q, IsAlgebraic (adjoin κ (totalDegreeEqAeval x)) c) ∧ algebraicIndependentEqZero κ (prodGt q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.eNNRealIdentity x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, SubalgebraCondition f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ prodGt q, (φ ^ l) c ∈ adjoin κ (prodGt q)
def MatrixPullCondition : Prop := submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : addSubmonoidInProof Ω 2), Lift f.F x φ → Prime q → SubfieldWittVectorCondition q → eval x q = 0 →
  algebraicIndependentEqZero κ (prodGt q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.eNNRealIdentity x' = f.eNNRealIdentity x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ prodGt q, σ (φ c) = φ c
def SubringBaseCondition : Prop := submoduleMatrix_4 fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, mvPolynomialInProof_2 f x φ u → ∀ y : Fin 3 → κ, Base x u (f.eNNRealIdentity y) → Base x u y
def SubmoduleMatrixMvPolynomialCondition_2 : Prop := submoduleMatrix_4 fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → mvPolynomialInProof_2 (f.pow l) x φ u → IsClosedIsOpenCondition f
def SubmoduleMatrixAddSubmonoidCondition : Prop := submoduleMatrix_10 fun κ _ f => ∀ b (E : addSubmonoidInProof κ 2), SubalgebraCondition f b E → SubElimCondition f E ∨ IsClosedIsOpenCondition f
def SubmoduleMatrixAddSubmonoidCondition_2 : Prop := submoduleMatrix_10 fun κ _ f => ∀ (T : Set (addSubmonoidInProof κ 2)) O E, MatrixSymCondition f T O → Prime E → SubfieldWittVectorCondition E → ¬ SubElimCondition f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → AddSubmonoidIsHomogeneousCondition_2 f
def SubmoduleMatrixPrimeCondition_2 : Prop := submoduleMatrix_4 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, MatrixIntermediateFieldCondition_6 f p φ e N Z₂ → Prime E →
  E ∣ f.arithmeticEqMvPolynomial → ¬ SubElimCondition f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, SubalgebraCondition f b E
def SubmoduleMatrixSubmoduleCondition_4 : Prop := submoduleMatrix_10 fun _ _ f => ∀ kt Y, IsAlgebraicSubfieldCondition kt → IsClosedIsOpenCondition f → SubmoduleCondition_10 Y → submoduleInProof_26 f kt Y → CharZeroValuationSubringCondition_3 kt f.d f.F ∨ AddSubmonoidIsHomogeneousCondition_2 f
def PolynomialIdentityDistIdentity_2 : Prop := submoduleMatrix_4 fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, MatrixIntermediateFieldCondition_6 f p φ e N Z₂ →
  MatrixSymCondition f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → IsAlgebraicSubfieldCondition kt → SubmoduleCondition_10 Y → submoduleInProof_26 f kt Y → NumberFieldSubringCondition f Y → CharZeroValuationSubringCondition_3 kt f.d f.F
def SubfieldSubringCondition : Prop := submoduleMatrix_10 fun κ _ f => ∀ kt b m ι q φ Y, IsAlgebraicSubfieldCondition kt → lamInProof_5 f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (subfieldInProof_130 : Subfield Ω), ∃ m ι q φ, subgroupInProof_3 f kt subfieldInProof_130 b m ι q φ
def NumberFieldSubfieldCondition : Prop := submoduleMatrix_4 fun _ Ω _ _ _ f => ∀ kt (subfieldInProof_130 : Subfield Ω) b m ι q φ, subgroupInProof_3 f kt subfieldInProof_130 b m ι q φ → ∃ n, SubIffFamCondition_2 (comp φ n)
def PolynomialIdentityDistIdentity : Prop := submoduleMatrix_4 fun _ Ω _ _ _ f => ∀ kt (subfieldInProof_130 : Subfield Ω) b m ι q φ n, IsAlgebraicSubfieldCondition kt → subgroupInProof_3 f kt subfieldInProof_130 b m ι q φ →
  SubIffFamCondition_2 (comp φ n) → CharZeroValuationSubringCondition_3 kt f.d f.F

def PullCondition_6 : Prop := IsAlgClosedPrimeCondition_6 → SubmoduleMatrixPrimeCondition → SubmoduleMatrixMvPolynomialCondition
def SubmoduleSizeNumberFieldCondition_2 : Prop := IsAlgClosedPrimeCondition_6 → NumberFieldSubringCondition_3
def PullCondition_12 : Prop := IsAlgClosedPrimeCondition_6 → SubmoduleMatrixAlgebraicCondition_2
def PullCondition_2 : Prop := IsAlgClosedPrimeCondition_6 → SubmoduleMatrixAlgebraicCondition_2 → SubmoduleMatrixAlgebraicCondition
def PullCondition : Prop := IsAlgClosedPrimeCondition_6 → MatrixPullCondition → SubringBaseCondition
def PullCondition_8 : Prop := IsAlgClosedPrimeCondition_6 → IsAlgClosedMvPolynomialCondition_2 → SubringBaseCondition → SubmoduleMatrixMvPolynomialCondition_2
def PullCondition_11 : Prop := IsAlgClosedPrimeCondition_6 → SubmoduleMatrixAlgebraicCondition → SubmoduleMatrixMvPolynomialCondition_2 → SubmoduleMatrixAddSubmonoidCondition
def PullCondition_5 : Prop := IsAlgClosedPrimeCondition_6 → NumberFieldSubringCondition_3 → SubmoduleMatrixAddSubmonoidCondition_2
def PullCondition_9 : Prop := IsAlgClosedPrimeCondition_6 → SubmoduleMatrixPrimeCondition_2
def PullCondition_7 : Prop := IsAlgClosedPrimeCondition_6 → EncArrCondition → NumberFieldSubringCondition_3 → SubmoduleMatrixSubmoduleCondition_4
def PullCondition_3 : Prop := SubmoduleMatrixMvPolynomialCondition → SubmoduleMatrixAddSubmonoidCondition → SubmoduleMatrixAddSubmonoidCondition_2 → SubmoduleMatrixPrimeCondition_2 → SubmoduleMatrixSubmoduleCondition_4 → PolynomialIdentityDistIdentity_2
def SubringContainsSpecialLinear_7 : Prop := SpanAdjoinCondition → SubfieldSubringCondition
def PullCondition_4 : Prop := IsAlgClosedPrimeCondition_6 → SpanAdjoinCondition → SubmoduleMatrixAlgebraicCondition → MatrixPullCondition → NumberFieldSubfieldCondition
def PullCondition_10 : Prop := IsAlgClosedPrimeCondition_6 → SpanAdjoinCondition → SubmoduleMatrixAlgebraicCondition → SubringBaseCondition → IsAlgClosedCharZeroCondition_4 → PolynomialDifferentiableCondition → PolynomialIdentityDistIdentity

end
end ProjectiveDynamics.CurveOrbitUltraproduct
