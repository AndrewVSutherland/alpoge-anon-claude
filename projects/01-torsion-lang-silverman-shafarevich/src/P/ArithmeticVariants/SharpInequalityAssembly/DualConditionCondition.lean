module
public import P.ArithmeticVariants.UniformEffectiveAlgebra.ArithmeticCondition
public import P.ArithmeticVariants.SharpInequalityAssembly.TowerCondition
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.ArithmeticVariants.SharpInequalityAssembly.HeightTransfer

@[expose] public section

noncomputable section
namespace Arithmetic.V.GrowthSteps
open AbcStatement NumberField Height MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.V.PairForm
open Fintype (card)

def PairMvPolynomialCondition_8 (E : ℕ → ℕ) (q : ∀ P : Pair, (Fin P.n → Fin (P.M + 1)) → Prop) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (z : P.K), q P T → AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, z * f i = aeval P.x (p i)) → ∀ y : Fin (P.M + 1) → ℚ, Specialises P.x y →
      Exceptional (E g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) ≤ m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) * logHeight y + E g

def TowerAlgebraicIndependentCondition : Prop :=
  PairMvPolynomialCondition_8 (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) fun P T => AlgebraicIndependent ℚ (P.x ∘ T)

def MvPolynomialIsHomogeneousCondition_81 : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → Bounded g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
        Bounded (tower 3 (10 ^ 26 * (g + 1) ^ 30)) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ (tower 3 (10 ^ 26 * (g + 1) ^ 30) : ℕ)

variable (E : ℕ → ℕ)

def MvPolynomialCardCondition_61 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ) (u : κ → ℚ) (v' : σ → κ → ℚ),
      TangentImpl ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → κ) (b : FinitePlace ℚ → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def MvPolynomialIsHomogeneousCondition_25 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded g Φ → ∀ x : Option (Fin n) → ℚ, aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + E g

def QuotOfSizeCondition (e : ℕ) (P : Pair) {F : Type} [Field F] (z : PointImpl P.K F) : Prop :=
  ∀ f, QuotOfSize e P.x f → f ∈ z.A

variable (a : ℕ) (G : ℕ → ℕ)

def PairSpecialisesCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), P.M + 1 ≤ a → AlgebraicIndependentAlgOfSize g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
    ∃ z : PointImpl P.K F, QuotOfSizeCondition g P z ∧ ∀ b, P.x b ∈ z.A ∧ z.val (P.x b) = y b

def PairMvPolynomialCondition_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), AlgebraicIndependentAlgOfSize g P T →
  (∀ b, ∃ R : MvPolynomial (Option (Fin P.n)) ℤ, Bounded ((g + 1) ^ 2) R ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) R = 0 ∧
    aeval (fun o : Option (Fin P.n) => o.elim (P.x b) (P.x ∘ T)) (pderiv none R) ≠ 0) ∧
  (ArithmeticEffectiveFormCondition P T → (∀ u j, QuotOfSize g P.x u → QuotOfSize (G g) P.x (P.aevalEqPolynomial j u)) ∧
    ∀ u, (∀ i, QuotOfSize g P.x (u i)) → QuotOfSize (G g) P.x (P.matrixDet u))

def PairQuotOfSizeCondition_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : PairForm.UniformlyEncardCondition P m k f), f ≠ 0 → AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → DenBoundedDegreeCondition g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K), n ≤ g ^ 3 ∧ R ≤ 2 ^ G g ∧ (∀ i, QuotOfSize (G g) P.x (f i)) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDet (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), QuotOfSizeCondition (G g) P z →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringInProof_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        NumberFieldFinitePlaceValuationData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (AevalDegCondition P fun b => z.val (P.x b)) valuationSubringInProof_10 finitePlace_19

def PairCardCondition_3 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∀ z : PointImpl P.K ℚ, QuotOfSizeCondition (G g) P z →
    (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + E g

def MonotoneCondition_6 : Prop := ∀ E, MvPolynomialCardCondition_45 E → MvPolynomialCardCondition_61 fun g => E ((g + 1) ^ 3) + 1
def MonotoneMonotoneConditionCondition : Prop := ∀ E G, Monotone G → SystemLeadCondition_4 G → MvPolynomialCardCondition_61 E →
  MvPolynomialIsHomogeneousCondition_25 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def MonotoneConditionCondition_9 : Prop := PolynomialElimination.InfiniteMvPolynomialCondition → MvPolynomialCardCondition_20 fun g => 2 ^ (10 * (g + 2) ^ 3)
def MonotoneConditionCondition_14 : Prop := MonotoneConditionCondition → IntermediateFieldSubmoduleMatrixData SystemLeadCondition_4 → MonotoneCondition_6 → MonotoneMonotoneConditionCondition →
  (MvPolynomialCardCondition_20 fun g => 2 ^ (10 * (g + 2) ^ 3)) → TowerCondition_6 → MvPolynomialIsHomogeneousCondition_81
def ArithmeticCondition_160 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairMvPolynomialCondition_3 G → CharZeroMvPolynomialCondition_4 a G → PairSpecialisesCondition_2 a G'
def MonotoneConditionCondition_8 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairMvPolynomialCondition_3 G → PairQuotOfSizeCondition_3 G'
def MonotoneConditionTowerCondition : Prop := ∀ E a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairMvPolynomialCondition_3 G → MvPolynomialCardCondition_61 E →
  PairCardCondition_3 (fun g => E (2 * (g + 1) ^ 4)) G'
def MonotoneConditionTowerCondition_2 : Prop := MonotoneConditionCondition → NumberFieldFinitePlaceCondition_3 → PairNumberFieldCondition → IntermediateFieldSubmoduleMatrixData PairMvPolynomialCondition_3 → IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_10 →
  LangCondition_4 → ArithmeticCondition_160 → MonotoneConditionCondition_8 → MonotoneConditionTowerCondition → MonotoneCondition_6 → TowerCondition_6 →
  PairMvPolynomialCondition_8 (fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)) ArithmeticEffectiveFormCondition
def DualConditionCondition_13 : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ∀ E q, PairMvPolynomialCondition_8 E ArithmeticEffectiveFormCondition → PairMvPolynomialCondition_8 E q

end Arithmetic.V.GrowthSteps
