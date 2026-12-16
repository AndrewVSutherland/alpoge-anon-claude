module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open AbcStatement NumberField Height MvPolynomial Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix
open Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open Fintype (card)
variable (G : ℕ → ℕ)

def NumberFieldMinpolyCondition : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (k : ℕ),
  ht ((minpoly ℚ x).coeff k) ≤ finrank ℚ F * (ht x + 1)

def EtaleCoordinatesCharZeroCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (μ F : Type) [Fintype μ] [Field F] [CharZero F] (x : μ → F)
  (f : μ → MvPolynomial (X.ι ⊕ Unit) ℤ), X.CardNatAbsCondition g → (∀ l, Bounded g (f l)) →
  (∀ l, aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (f l) = 0 ∧
    aeval (Sum.elim (fun k => (X.z.val (X.w k) : F)) fun _ => x l) (pderiv (.inr ()) (f l)) ≠ 0) → card μ ≤ g →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra X.K K₁) (𝒯 : TowerConstantsImpl X.K K₁ X.s) (x' : μ → K₁)
      (z : PointImpl K₁ F), ArithmeticHeightTransferCondition X 𝒯 ∧ (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) ∧
      (∀ l, AlgOfSize (G g) (algebraMap X.K K₁ ∘ X.y) (x' l) ∧ z.val (x' l) = x l) ∧
      (∀ y ∈ X.z.A, algebraMap X.K K₁ y ∈ z.A ∧ z.val (algebraMap X.K K₁ y) = X.z.val y) ∧
      ∀ e ≥ g, Exceptional (G e) (X.z.val ∘ X.y) ∨ AlgOfSizeCondition e (algebraMap X.K K₁ ∘ X.y) z

def EtaleCoordinatesCharZeroCondition_2 : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstantsImpl X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.CardNatAbsCondition g → ArithmeticHeightTransferCondition X 𝒯 →
  gen x = ⊤ → n + card μ + card B ≤ g → (∀ l, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, matrixDet_2 aevalEqPolynomial (u β) ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (matrixDet_2 aevalEqPolynomial (u β)))) →
    ∃ (n' : ℕ) (B' : Type) (_ : Fintype B') (t : Fin n' → μ) (u' : B' → Fin n' → K₁)
      (A : B' → Matrix (Fin n') (Fin n') K₁), n' ≤ card μ ∧ LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) ∧
      (∀ β, (A β).det ≠ 0 ∧ ∀ k, u' β k ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (u' β k) ∧
        (∀ l, AlgOfSize (G g) (algebraMap X.K K₁ ∘ X.y) (A β l k)) ∧
        ∀ a, 𝒯.D a (u' β k) / u' β k = ∑ l, 𝒯.D a (ι (x (t l))) * A β l k) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K₁ F), AlgOfSizeCondition (G g) (algebraMap X.K K₁ ∘ X.y) z → ∀ a b,
        ∃ a' b', infinitePlaceMult (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
          infinitePlaceMult (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) a' b' +
            finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k)))))

def EtaleCoordinatesPrimesCondition : Prop := ∀ (X : EtaleCoordinates) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.DisjointSubgroupEquivCondition G g J →
  FormsNcardCondition g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin X.s) (Fin X.s) ℚ, e.det ≠ 0 ∧
    ExpPrimesCondition E (eNNRealLeMetric E + J / (g + 1)) (fun f : Φ => X.z.val f) fun (f : Φ) a => (e *ᵥ X.row X.D f) a

def NumberFieldMatrixCondition_33 : Prop := ∀ (n N : ℕ) (F B Φ : Type) [Field F] [NumberField F] [Fintype B] [Fintype Φ]
  (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ) (m : Φ → Fin n → ℚ)
  (E : Finset Nat.Primes) (Λ : ℝ), 0 < N → c ≠ 0 →
    (∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) → (∀ φ, f φ ≠ 0) →
    (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → ExpPrimesCondition E Λ f m →
    (∀ β k, InfinitePlaceFinitePlaceCondition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    ∀ a b, infinitePlaceMult j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ + G (n + N + card Φ))

def LamIdentityAbcStatementCondition : Prop := ∀ (X : EtaleCoordinates) (g : ℕ) (J : ℝ) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁]
  (𝒯 : TowerConstantsImpl X.K K₁ X.s) (K₀ μ : Type) [Field K₀] [CharZero K₀] [Fintype μ] (ι : K₀ →+* K₁) (x : μ → K₀) (n : ℕ)
  (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (B : Type) [Fintype B] (u : B → Fin n → K₀), X.DisjointSubgroupEquivCondition G g J →
  ArithmeticHeightTransferCondition X 𝒯 → (∀ a y, 𝒯.D a (algebraMap X.K K₁ y) = algebraMap X.K K₁ (X.D a y)) → gen x = ⊤ →
  n + card μ + card B ≤ g → (∀ l, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (x l))) →
  (∀ β i, AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (u β i))) →
  (∀ β, matrixDet_2 aevalEqPolynomial (u β) ≠ 0 ∧ AlgOfSize g (algebraMap X.K K₁ ∘ X.y) (ι (matrixDet_2 aevalEqPolynomial (u β)))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K₁ F), AlgOfSizeCondition (G g) (algebraMap X.K K₁ ∘ X.y) z →
    (∀ y ∈ X.z.A, z.val (algebraMap X.K K₁ y) = X.z.val y) → ∀ a b,
      infinitePlaceMult (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β)))) (fun β k => z.val (ι (u β k))) a b ≤
        Real.log |(discr F : ℝ)| + finrank ℚ F * (J / (g + 1))

def MvPolynomialCardCondition_24 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded g (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
    ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      TangentImpl ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          Real.log |(discr F : ℝ)| + G g

def PairCardCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), finrank ℚ F ≤ g → (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + Real.log |(discr F : ℝ)| + G g

def PairMvPolynomialCondition_4 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), ArithmeticEffectiveFormCondition P T → AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ y : Fin (P.M + 1) → F, Specialises P.x y →
      Exceptional (G g) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * (P.heightOneSpectrumValuation y + Real.log |(discr F : ℝ)| / finrank ℚ F) +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + G g

def DualConditionLiftCondition : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroPointCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  PolynomialCardCondition G → EtaleCoordinatesCharZeroCondition G'
def DualConditionLiftCondition_2 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → CharZeroCondition.NumberFieldAbsoluteValueCondition_2 → ∀ G G', Lift G G' →
  SizeCalculus.ModelCondition G → NumberFieldQuotOfSizeCondition G → SizedCharZeroCondition G → EtaleCoordinatesCharZeroCondition_2 G'
def LiftCondition_43 : Prop := EtaleCoordinatesValuationCondition → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → UltrafilterLogDerivatives.PlaceDeterminants.NumberFieldPlaceCondition → PlaceDeterminants.LogCardCondition_2 →
  ∀ G G₁ H G', LiftCondition_17 G G₁ H G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → (CharZeroCondition_6 G fun _ => True) → EtaleCoordinatesCardCondition G₁ H →
    EtaleCoordinatesPrimesCondition G'
def LiftCondition_116 : Prop := NumberFieldFinitePlaceCondition_4 → AbsoluteValueMatrixCondition_2 → ∀ G G', Lift G G' → NumberFieldMatrixCondition_33 G'
def AbcStatementTowerCondition : Prop := EtaleCoordinatesValuationCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → DerivationValuationCondition G → EtaleCoordinatesCharZeroCondition_2 G →
  EtaleCoordinatesCharZeroCondition_3 G → EtaleCoordinatesPrimesCondition G → NumberFieldMatrixCondition_33 G → LamIdentityAbcStatementCondition G'
def LiftCondition_66 : Prop := EtaleCoordinatesValuationCondition → EtaleCoordinatesCondition_7 → NumberFieldMinpolyCondition → ArithmeticRelativeFormCondition_2 → ∀ G G₁ H G', LiftCondition_17 G G₁ H G' →
  SizeCalculus.ModelCondition G → MvPolynomialCardCondition_9 G → EtaleCoordinatesCharZeroCondition G → LamIdentityAbcStatementCondition G → EtaleCoordinatesCardCondition G₁ H → MvPolynomialCardCondition_13 G'
def LiftCondition_115 : Prop := CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → MvPolynomialCardCondition_9 G → MvPolynomialCardCondition_13 G →
  MvPolynomialCardCondition_7 G' G'
def LiftCondition_105 : Prop := ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → MvPolynomialCardCondition_7 G G → MvPolynomialCardCondition_24 G'
def LiftDualConditionCondition_5 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_24 G → NumberFieldFinrankCondition_79 G' G'
def LiftDualConditionCondition_6 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamGenCondition_2 G → MvPolynomialCardCondition_7 G G →
  PairCardCondition_2 G'
def LiftDualConditionCondition_4 : Prop := PairForm.NumberFieldFinitePlaceCondition_3 → PairForm.PairNumberFieldCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G →
  FamGenCondition G → PairQuotOfSizeCondition G → PairCardCondition_2 G → PairMvPolynomialCondition_4 G'
def DualConditionCondition_5 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ∀ G, PairMvPolynomialCondition_4 G → PairMvPolynomialCondition G G

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
