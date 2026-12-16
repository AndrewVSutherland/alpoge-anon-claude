import P.ArithmeticVariants.SharpInequalityAssembly.DualConditionCondition
import P.EffectiveVojtaInequality.FunctionFieldDerivations.VojtaBound
import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition
import P.ArithmeticVariants.ExplicitTowerBounds.TowerCondition2

noncomputable section
namespace Arithmetic.PointsImpl
open MvPolynomial NumberField Module Height Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds Arithmetic.AllDegreesForm
open Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht tower)
open Fintype (card)

variable (E : ℕ → ℕ)

def MvPolynomialCardCondition_8 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded (2 ^ 2 ^ g) (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      TangentImpl ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + finrank ℚ F * sizeMvPolynomial (E g) F

def MvPolynomialIsHomogeneousCondition_25 : Prop := ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n ≤ g → Φ.IsHomogeneous N →
  Bounded g Φ → ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 →
    aeval x (pderiv none Φ) ≠ 0 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded (E g) H ∧ aeval (x ∘ some) H = 0) ∨
      logHeight (fun i => aeval x (pderiv i Φ)) ≤ (n + 1 / 2) * logHeight x + finrank ℚ F * sizeMvPolynomial (E g) F

def AbcStatementPairCondition_3 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → card B ≤ g ^ 3 → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F),
    QuotOfSizeCondition (G g) P z → (Exceptional (E g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
      infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
        (1 / (g + 1) ^ 2 : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * sizeMvPolynomial (E g) F

def MonotoneCondition_5 : Prop := NumberFieldLogFinrankCondition → ∀ E, MvPolynomialCardCondition_4 E → MvPolynomialCardCondition_8 fun g => E ((g + 1) ^ 3) + 1
def MonotoneMonotoneConditionCondition : Prop := NumberFieldLogFinrankCondition → ∀ E G, Monotone G → SystemLeadCondition_4 G → MvPolynomialCardCondition_8 E →
  MvPolynomialIsHomogeneousCondition_25 fun g => E (4 * (g + 1) ^ 2) + G (g + 1) + 1
def MonotoneConditionExplicitCondition : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → IntermediateFieldSubmoduleMatrixData SystemLeadCondition_4 → MonotoneCondition_5 → MonotoneMonotoneConditionCondition →
  (MvPolynomialCardCondition_20 fun g => 2 ^ (10 * (g + 2) ^ 3)) → TowerCondition →
  ExplicitInequalitiesImpl.MvPolynomialIsHomogeneousCondition_11 fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)
def MonotoneConditionExplicitCondition_2 : Prop := ∀ E a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairMvPolynomialCondition_3 G → MvPolynomialCardCondition_8 E →
  AbcStatementPairCondition_3 (fun g => E (2 * (g + 1) ^ 4)) G'
def MonotoneConditionExplicitCondition_3 : Prop := NumberFieldLogFinrankCondition → MonotoneConditionCondition → PairForm.NumberFieldFinitePlaceCondition_3 → PairForm.PairNumberFieldCondition → IntermediateFieldSubmoduleMatrixData PairMvPolynomialCondition_3 →
  IntermediateFieldSubmoduleMatrixData MvPolynomialCardCondition_10 → LangCondition_4 → ArithmeticCondition_160 → MonotoneConditionCondition_8 → MonotoneConditionExplicitCondition_2 → MonotoneCondition_5 → TowerCondition →
  ExplicitInequalitiesImpl.PairMvPolynomialCondition_2 fun g => tower 3 (10 ^ 23 * (g + 1) ^ 60)
def TowerConditionTowerCondition_2 : Prop := NumberFieldLogFinrankCondition → MonotoneCondition_5 → TowerCondition → ExplicitInequalitiesImpl.NumberFieldExceptionalCondition fun g => tower 3 (10 ^ 26 * (g + 1) ^ 30)

end Arithmetic.PointsImpl
