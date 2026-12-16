import P.EffectiveVojtaInequality.VojtaBoundAssembly.CutOutInWeight
import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
import P.EffectiveVojtaInequality.VojtaBoundAssembly.ArithmeticAllDegreesFormCondition
import P.EffectiveVojtaInequality.FunctionFieldDerivations.EffectiveFormLiftCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open NumberField Height MvPolynomial Module Arithmetic.V
open AbcStatement (ht)
open Arithmetic.V.EffectiveForm (ValuationCondition jump Lift ClosedConditionDimCondition ChainLiftValidData Bounded Exceptional AlgOfSize QuotOfSize Specialises TangentImpl matrixDet_3
  AlgebraicIndependentAlgOfSize DenBoundedDegreeCondition MvPolynomialSmallAevalIsLeftData NumberFieldCardCondition_2 NumberFieldQuotOfSizeCondition MvPolynomialCardCondition_9)
open Arithmetic.V.EffectiveForm.Field (SizedImpl FormsNcardCondition)
open Arithmetic.V.EffectiveForm.HeightBounds (ArithmeticEffectiveFormCondition)
open Arithmetic.V.valuationInProof (System)
open Fintype (card)

variable (G : ℕ → ℕ)

def SizedCardCondition : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), SizedImpl g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, AlgOfSize g y (ξ β i)) → (∀ β, matrixDet_2 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → sizeMvPolynomial (G g₂) F ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ infinitePlaceMult (fun β => z.val (matrixDet_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          MvPolynomialAevalCondition_2 (G g₁) (r * J) fun i => z.val (X.T i)

def SizedCharZeroCondition_2 : Prop := ∀ (g : ℕ) (X : FieldCharZeroCharZeroContractionData) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), SizedImpl g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (aevalEqPolynomial : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, AlgOfSize g y (ι (u a i))) → (∀ a, matrixDet_2 aevalEqPolynomial (u a) ≠ 0 ∧ AlgOfSize g y (ι (matrixDet_2 aevalEqPolynomial (u a)))) →
    ∃ 𝒢 : Finset X.K, FormsNcardCondition (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g ≤ g' → 1 ≤ g' * r → ∀ (z : PointImpl X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        sizeMvPolynomial (G g') F ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          infinitePlaceMult (fun β => z.val (ι (matrixDet_2 aevalEqPolynomial (u β)))) (fun β i => z.val (ι (u β i))) a b →
          MvPolynomialAevalCondition_2 (G g) (r * J) fun i => z.val (X.T i)

def MvPolynomialCardCondition_22 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPolynomialSmallAevalIsLeftData σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.CardNatAbsCondition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), TangentImpl ρ x v → S.RelativeInequalityAt c (x ∘ .inl) → EffectiveForm.LogDiscrCondition g x v →
        sizeMvPolynomial (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ Exceptional (G g) (S.vEqAlgebraicIndependent c (x ∘ .inl)) ∨
          MvPolynomialAevalCondition_2 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def GenElimCondition : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPolynomialSmallAevalIsLeftData σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → S.CardNatAbsCondition g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), TangentImpl ρ x v → S.RelativeInequalityAt c (x ∘ .inl) → EffectiveForm.LogDiscrCondition g x v →
        sizeMvPolynomial (G g') F ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        Exceptional (G g) (x ∘ .inl) ∨ ∃ (S' : MvPolynomialSmallAevalIsLeftData σ) (c' : S'.γ → F), S'.CardNatAbsCondition (G g) ∧ S'.RelativeInequalityAt c' (x ∘ .inl) ∧
          (∀ j, ht (c' j) ≤ r * ∑ l, ht (x l)) ∧ S'.T.card < S.T.card

def MvPolynomialCardCondition_25 : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, Bounded g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), TangentImpl ρ x v → EffectiveForm.LogDiscrCondition g x v →
      sizeMvPolynomial (G g) F ≤ ∑ l, ht (x l) → Exceptional (G g) (x ∘ .inl)

def MvPolynomialCardCondition_26 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ), card (σ ⊕ ν) + card κ ≤ g →
    (∀ i, Bounded g (ρ i)) → (∀ k, Bounded g (p k) ∧ Bounded g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F) (v' : σ → κ → F),
      TangentImpl ρ x v → (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k = ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      Exceptional (G g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, matrixDet_3 u v' (a w) ≠ 0) → (∀ w, matrixDet_3 u v' (b w) ≠ 0) →
        infinitePlaceMult (matrixDet_3 u v') (fun I s => u (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
          finrank ℚ F * sizeMvPolynomial (G g) F

def PairCardCondition : Prop := ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + finrank ℚ F * sizeMvPolynomial (G g) F

def PairMvPolynomialCondition_2 : Prop :=
  ∀ (g : ℕ) (P : AbcStatement.Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), ArithmeticEffectiveFormCondition P T → AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + sizeMvPolynomial (G g) F

def SystemLeadCondition_5 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.InlLeadCondition_2 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition S.β n (S.ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v → S.InlLeadCondition lead x → S.ExceptionalImpl (G n) x ∨
      logHeight (S.inlInProof_3 v) ≤ S.rhs (1 / (n + 1)) 0 x + finrank ℚ F * sizeMvPolynomial (G n) F
end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl

namespace Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
open Arithmetic.V
open Arithmetic.V.EffectiveForm (ValuationCondition jump Lift ClosedConditionDimCondition NumberFieldCardCondition_2 NumberFieldQuotOfSizeCondition MvPolynomialCardCondition_9)

def baseBoundImpl (B : ℕ → ℕ) (k : ℕ) : ℕ := (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), B j
def vojtaBoundImpl (B : ℕ → ℕ) : ℕ → ℕ := jump^[7] (baseBoundImpl B)

def ValuationConditionBaseBoundCondition : Prop := NumberFieldLogCondition → ∀ B, HouseConditionCondition B → ValuationCondition (baseBoundImpl B) ∧ HouseConditionCondition (baseBoundImpl B)
def LiftEffectiveFormCondition : Prop := NumberFieldLogFinrankCondition → ∀ G G', Lift G G' → EffectiveForm.SizeCalculus.ModelCondition G → EffectiveForm.Field.SizedCardCondition_2 G →
  ModelIdealCondition_2 G → SizedCardCondition G'
def LiftEffectiveFormCondition_2 : Prop := NumberFieldLogCondition → CharZeroCondition.NumberFieldAbsoluteValueCondition_2 → ∀ G G', Lift G G' → EffectiveForm.SizeCalculus.ModelCondition G →
  EffectiveForm.Field.FamGenCondition_2 G → EffectiveForm.Field.SizedCharZeroCondition G → SizedCardCondition G → SizedCharZeroCondition_2 G'
def EffectiveFormLiftCondition_4 : Prop := NumberFieldLogCondition → EffectiveForm.Field.ArithmeticRelativeFormCondition_2 → ∀ G G', Lift G G' → EffectiveForm.SizeCalculus.ModelCondition G → MvPolynomialCardCondition_9 G →
  EffectiveForm.Field.CharZeroMvPolynomialCondition_17 G → EffectiveForm.Field.FamGenCondition G → SizedCharZeroCondition_2 G → MvPolynomialCardCondition_22 G'
def AbcStatementRelativeInequalityAt_2 : Prop := NumberFieldLogCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldCardCondition_2 G → MvPolynomialCardCondition_22 G → GenElimCondition G'
def LiftConditionLiftCondition : Prop := NumberFieldLogCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → GenElimCondition G → MvPolynomialCardCondition_25 G'
def LiftCondition_13 : Prop := NumberFieldLogCondition → CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → MvPolynomialCardCondition_9 G →
  MvPolynomialCardCondition_25 G → MvPolynomialCardCondition_4 G'
def LiftCondition_26 : Prop := NumberFieldLogCondition → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → MvPolynomialCardCondition_4 G → MvPolynomialCardCondition_26 G'
def LiftCondition_23 : Prop := NumberFieldLogCondition → valuationInProof.SystemOrderReductionHypotheses → ∀ G G', Lift G G' → MvPolynomialCardCondition_26 G →
  EffectiveForm.HeightBounds.SystemLeadCondition_4 G → EffectiveForm.HeightBounds.SystemLeadCondition G → SystemLeadCondition_5 G'
def LiftCondition_27 : Prop := NumberFieldLogCondition → ∀ G G', Lift G G' → SystemLeadCondition_5 G → MvPolynomialCardCondition_3 G'
def LiftCondition_22 : Prop := NumberFieldLogCondition → ∀ G G', Lift G G' → MvPolynomialCardCondition_26 G → NumberFieldExceptionalCondition G'
def LiftCondition_28 : Prop := NumberFieldLogCondition → ∀ G G', Lift G G' → EffectiveForm.HeightBounds.MvPolynomialCardCondition_20 G → MvPolynomialCardCondition_3 G →
  MvPolynomialIsHomogeneousCondition_11 G'
def LiftDualConditionCondition_2 : Prop := NumberFieldLogCondition → ∀ G G', Lift G G' → EffectiveForm.SizeCalculus.ModelCondition G → EffectiveForm.Field.FamGenCondition_2 G →
  MvPolynomialCardCondition_4 G → PairCardCondition G'
def LiftDualConditionCondition : Prop := NumberFieldLogCondition → PairForm.NumberFieldFinitePlaceCondition_3 → PairForm.PairNumberFieldCondition → ∀ G G', Lift G G' →
  EffectiveForm.SizeCalculus.ModelCondition G → EffectiveForm.Field.FamGenCondition G → EffectiveForm.HeightBounds.PairQuotOfSizeCondition G → PairCardCondition G → PairMvPolynomialCondition_2 G'
def DualConditionCondition : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ∀ G, PairMvPolynomialCondition_2 G → AbcStatementPairCondition G
def EffectiveFormComputableCondition : Prop := EffectiveForm.ComputableJumpCondition → ∀ B, Computable B → Computable (vojtaBoundImpl B)
def ArithmeticAllDegreesFormCondition_93 : Prop := ∀ G, AbcStatementPairCondition G → AbcStatementPairCondition_4

end Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl
