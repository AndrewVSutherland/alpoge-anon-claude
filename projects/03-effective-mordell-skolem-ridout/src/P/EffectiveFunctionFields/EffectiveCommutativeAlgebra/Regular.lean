module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm Fintype Matrix
open scoped Nat

def SubmoduleSpanCondition_22 {k σ μ ι : Type} [Field k] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ k)) (β : ℕ) : Prop :=
  (∀ x, A *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β}) ∧
    ∀ (x : ι → MvPolynomial σ k) (e : ℕ), (∀ m, ((A *ᵥ x) m).totalDegree ≤ e) →
      ∃ x', A *ᵥ x' = A *ᵥ x ∧ ∀ i, (x' i).totalDegree ≤ e + β

def InfiniteMatrixCondition (n : ℕ) (β : ℕ → ℕ) : Prop := ∀ (g : ℕ) (k μ ι : Type) [Field k] [Infinite k] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial (Fin n) k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) → SubmoduleSpanCondition_22 A (β g)

def degreeBoundImpl : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => degreeBoundImpl n (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def InfiniteMvPolynomialCondition_5 : Prop := ∀ (k : Type) [Field k] [Infinite k] (n : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P ≠ 0 →
  ∃ ψ : MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k, (∀ Q, (ψ Q).totalDegree = Q.totalDegree) ∧
    (ψ P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0

def MvPolynomialCoeffCondition_5 : Prop := ∀ (k : Type) [Field k] (n : ℕ) (P Q : MvPolynomial (Fin (n + 1)) k),
  P.coeff (Finsupp.single 0 P.totalDegree) ≠ 0 → ∃ q r, Q = P * q + r ∧ q.totalDegree ≤ Q.totalDegree ∧
    r.totalDegree ≤ Q.totalDegree ∧ (r = 0 ∨ r.degreeOf 0 < P.totalDegree)

def MatrixMvPolynomialCondition_26 : Prop := ∀ (k σ μ ι : Type) [Field k] [Fintype μ] [Fintype ι] [DecidableEq ι] (g : ℕ)
  (A : Matrix μ ι (MvPolynomial σ k)), card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
  ∃ (T : Finset ι) (Δ : MvPolynomial σ k) (a : Matrix T μ (MvPolynomial σ k)), Δ ≠ 0 ∧ Δ.totalDegree ≤ g ^ 2 ∧
    (∀ i m, (a i m).totalDegree ≤ g ^ 2) ∧ (∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2) ∧
    (∀ i j : T, (a * A) i j = if i = j then Δ else 0) ∧ ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0

def ArithmeticCondition_537 : Prop := ∀ n β, InfiniteMatrixCondition n β → InfiniteMatrixCondition (n + 1) fun g => β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3

def MatrixMvPolynomialCondition_18 : Prop := ∀ (g : ℕ) (k σ μ ι : Type) [Field k] [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ k)), card μ + card ι ≤ g → (∀ m i, (A m i).totalDegree ≤ g) →
    SubmoduleSpanCondition_22 A (degreeBoundImpl (card σ) g)

def MatrixDerivationCondition (g : ℕ) {σ μ ι : Type} [Fintype σ] [Fintype μ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)) : Prop :=
  card σ + card μ + card ι ≤ g ∧ ∀ m i, Bounded g (A m i)

abbrev mvPolynomialInProof_39 (Λ : Type) [CommRing Λ] {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ Λ := map (Int.castRingHom Λ)

abbrev idealMvPolynomial_13 (Λ : Type) [CommRing Λ] {σ κ : Type} (f : κ → MvPolynomial σ ℤ) : Ideal (MvPolynomial σ Λ) :=
  Ideal.span (Set.range fun j => mvPolynomialInProof_39 Λ (f j))

variable (G : ℕ → ℕ)

def DegreeBoundCondition : Prop := ∀ n g, n ≤ g → degreeBoundImpl n g ≤ G g

def MatrixMvPolynomialCondition_28 (P : ∀ (Λ : Type) [CommRing Λ], Prop) : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ]
  [Fintype ι] (A : Matrix μ ι (MvPolynomial σ ℤ)), MatrixDerivationCondition g A → ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)),
    MatrixDerivationCondition (G g) B ∧ A * B = 0 ∧ ∀ (Λ : Type) [CommRing Λ], P Λ → IsUnit ((G g)! : Λ) →
      ∀ x, A.map (mvPolynomialInProof_39 Λ) *ᵥ x = 0 → ∃ z, B.map (mvPolynomialInProof_39 Λ) *ᵥ z = x

def ArithmeticCondition_372 : Prop := MatrixMvPolynomialCondition_28 G fun _ _ => True

def MatrixMvPolynomialCondition_31 : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)), MatrixDerivationCondition g A → ∀ (n : ℕ) (b : μ → MvPolynomial σ ℤ), n ≠ 0 →
    (∃ x, A *ᵥ x = n • b) → ∃ (a : ℕ) (x : ι → MvPolynomial σ ℤ), A *ᵥ x = (G g)! ^ a • b

def MatrixMvPolynomialCondition_5 : Prop := ∀ (g : ℕ) (σ μ ι : Type) [Fintype σ] [Fintype μ] [Fintype ι]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (b : μ → MvPolynomial σ ℤ), MatrixDerivationCondition g A → (∀ m, Bounded g (b m)) →
  (∃ x, A.map (mvPolynomialInProof_39 ℚ) *ᵥ x = mvPolynomialInProof_39 ℚ ∘ b) →
    ∃ (N : ℕ) (x : ι → MvPolynomial σ ℤ), 0 < N ∧ N ≤ G g ∧ (∀ i, Bounded (G g) (x i)) ∧ A *ᵥ x = N • b

def MvPolynomialCardCondition_17 : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ),
  card σ + card κ ≤ g → (∀ j, Bounded g (f j)) → (∀ x : σ → ℂ, ∃ j, aeval x (f j) ≠ 0) →
    (((G g)! : ℕ) : MvPolynomial σ ℤ) ∈ Ideal.span (Set.range f)

def CharZeroIsAlgClosedCondition_21 : Prop := ∀ (g : ℕ) (k σ κ : Type) [Field k] [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ k)
  (h F : MvPolynomial σ k), card σ + card κ ≤ g → (∀ j, (f j).totalDegree ≤ g) → h.totalDegree ≤ g →
  (∃ a, h ^ a * F ∈ Ideal.span (Set.range f)) → ∃ a ≤ F.totalDegree + G g, ∃ c : κ → MvPolynomial σ k,
    h ^ a * F = ∑ j, c j * f j ∧ ∀ j, (c j).totalDegree ≤ G g * (F.totalDegree + 1)

def MatrixMvPolynomialCondition_14 : Prop := ∀ (g : ℕ) (σ μ ι κ : Type) [Fintype σ] [Fintype μ] [Fintype ι] [Fintype κ]
  (A : Matrix μ ι (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ), MatrixDerivationCondition g A → card κ ≤ g → (∀ j, Bounded g (f j)) →
  ∃ (m : ℕ) (B : Matrix ι (Fin m) (MvPolynomial σ ℤ)), MatrixDerivationCondition (G g) B ∧
    (∀ i j, (A * B) i j ∈ Ideal.span (Set.range f)) ∧ ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) →
      ∀ x, (∀ i, (A.map (mvPolynomialInProof_39 Λ) *ᵥ x) i ∈ idealMvPolynomial_13 Λ f) → ∃ z, B.map (mvPolynomialInProof_39 Λ) *ᵥ z = x

def RegularImpl : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (h : MvPolynomial σ ℤ), card σ + card κ ≤ g → (∀ j, Bounded g (f j)) → Bounded g h →
  (∀ x, mvPolynomialInProof_39 ℚ h * x ∈ idealMvPolynomial_13 ℚ f → x ∈ idealMvPolynomial_13 ℚ f) →
    ∀ (Λ : Type) [CommRing Λ], IsUnit ((G g)! : Λ) → ∀ x, mvPolynomialInProof_39 Λ h * x ∈ idealMvPolynomial_13 Λ f → x ∈ idealMvPolynomial_13 Λ f

def MvPolynomialCardCondition_43 : Prop := ∀ (g : ℕ) (σ κ ν : Type) [Fintype σ] [Fintype κ] [Fintype ν]
  (f : κ → MvPolynomial σ ℚ) (h : ν → MvPolynomial σ ℚ) (n : ν → ℤ), card σ + card κ + card ν ≤ g →
  (∀ j, (f j).totalDegree ≤ g) → (∀ i, (h i).totalDegree ≤ g) →
  (∀ x, (∑ i, n i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)) → ∃ n' : ν → ℤ,
    (∀ i, (n' i).natAbs ≤ G g) ∧ ∀ x, (∑ i, n' i • h i) * x ∈ Ideal.span (Set.range f) → x ∈ Ideal.span (Set.range f)

def IdealSpanCondition_5 {σ : Type} [DecidableEq σ] (I : Ideal (MvPolynomial σ ℤ)) (T : Finset σ) (e : T → MvPolynomial σ ℤ)
    (h : MvPolynomial σ ℤ) (x : σ → ℂ) : Prop := (∀ i, e i ∈ I) ∧ (∀ F ∈ I, h * F ∈ Ideal.span (Set.range e)) ∧
  aeval x (h * (Matrix.of fun i j : T => pderiv (j : σ) (e i)).det) ≠ 0

def MatrixLinearIndependentCondition : Prop := ∀ (g : ℕ) (σ κ : Type) [Fintype σ] [DecidableEq σ] [Fintype κ] (f : κ → MvPolynomial σ ℤ)
  (T : Finset σ) (x : σ → ℂ), card σ + card κ ≤ g → (∀ j, Bounded g (f j)) → (∀ j, aeval x (f j) = 0) →
  (∃ e h, IdealSpanCondition_5 (Ideal.span (Set.range f)) T e h x) →
    ∃ (s : T → κ) (h : MvPolynomial σ ℤ), Bounded (G g) h ∧ IdealSpanCondition_5 (Ideal.span (Set.range f)) T (f ∘ s) h x

def CharZeroIntermediateFieldCondition_2 : Prop := ArithmeticCondition_372 G ∧ MatrixMvPolynomialCondition_31 G ∧ MatrixMvPolynomialCondition_5 G ∧ MvPolynomialCardCondition_17 G ∧ CharZeroIsAlgClosedCondition_21 G ∧ MatrixMvPolynomialCondition_14 G ∧
  RegularImpl G ∧ MvPolynomialCardCondition_43 G ∧ MatrixLinearIndependentCondition G

def LiftIsFieldCondition_3 : Prop := InfiniteMvPolynomialCondition_5 → MvPolynomialCoeffCondition_5 → MatrixMvPolynomialCondition_26 → ArithmeticCondition_537
def LiftIsFieldCondition_5 : Prop := ArithmeticCondition_537 → MatrixMvPolynomialCondition_18
def LiftIsFieldCondition_4 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → DegreeBoundCondition G'
def LiftIsFieldCondition_2 : Prop := MatrixMvPolynomialCondition_18 → ∀ G G', Lift G G' → DegreeBoundCondition G → MatrixMvPolynomialCondition_28 G' fun Λ _ => IsField Λ
def LiftIsFieldCondition_6 : Prop := ∀ G G', Lift G G' → MatrixMvPolynomialCondition_28 G (fun Λ _ => IsField Λ) → MatrixMvPolynomialCondition_31 G'
def LiftIsFieldCondition : Prop := ∀ G G', Lift G G' → MatrixMvPolynomialCondition_28 G (fun Λ _ => IsField Λ) → MatrixMvPolynomialCondition_31 G → ArithmeticCondition_372 G'
def LiftCondition_51 : Prop := MatrixMvPolynomialCondition_18 → ∀ G G', Lift G G' → DegreeBoundCondition G → MatrixMvPolynomialCondition_5 G'
def LiftRegularCondition_2 : Prop := ∀ G G', Lift G G' → MatrixMvPolynomialCondition_5 G → MvPolynomialCardCondition_17 G'
def ArithmeticCondition_56 : Prop := MatrixMvPolynomialCondition_18 → ∀ G G', Lift G G' → DegreeBoundCondition G → CharZeroIsAlgClosedCondition_21 G'
def LiftRegularCondition_3 : Prop := ∀ G G', Lift G G' → ArithmeticCondition_372 G → MatrixMvPolynomialCondition_14 G'
def LiftRegularCondition : Prop := ∀ G G', Lift G G' → MatrixMvPolynomialCondition_14 G → MatrixMvPolynomialCondition_5 G → RegularImpl G'
def LiftCondition_137 : Prop := MatrixMvPolynomialCondition_18 → ∀ G G', Lift G G' → DegreeBoundCondition G → MvPolynomialCardCondition_43 G'
def GermCondition : Prop := ∀ G G', Lift G G' → MatrixMvPolynomialCondition_14 G → MatrixLinearIndependentCondition G'

end Arithmetic.EffectiveAlgebra
