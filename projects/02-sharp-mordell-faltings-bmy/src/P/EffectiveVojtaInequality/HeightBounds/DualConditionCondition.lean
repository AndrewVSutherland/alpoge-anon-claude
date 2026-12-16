module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized
public import P.EffectiveVojtaInequality.HeightBounds.System

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.HeightBounds
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.EffectiveForm.Field Arithmetic.V.valuationInProof Arithmetic.V.PairForm
open Fintype (card)
variable (G : ℕ → ℕ)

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
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def SystemLeadCondition_4 : Prop := ∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead →
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderReductionHypotheses x v →
    S.InlLeadCondition lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead lead x v (a w) ≠ 0) ∧ (∀ w, S.matrixLead lead x v (b w) ≠ 0) ∧
      logHeight (S.inlInProof_3 v) ≤ infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b +
        ∑ s, IsWeightedHomogeneousLogHeightTheory.logHeightInProof S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def SystemLeadCondition : Prop := ∀ (S : System) (lead : S.B → S.σ) (g : ℕ), S.InlLeadCondition_2 lead → card S.σ ≤ g →
  ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.InlLeadCondition lead x →
    (Exceptional g fun t : S.LeadInlCarrier lead => x (.inl t)) → S.ExceptionalImpl (G g) x

def SystemLeadCondition_5 : Prop := ∀ (S : System) (lead : S.B → S.σ) (n : ℕ), S.InlLeadCondition_2 lead → card (S.σ ⊕ S.ν) ≤ n →
  (∀ i, IsWeightedHomogeneousLogHeightTheory.MatrixDerivationCondition S.β n (S.ρ i)) → S.NumberFieldOrderReductionCondition_2 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def SystemLeadCondition_6 : Prop := ∀ (S : System) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ), 0 < ε → 1 ≤ e → (∀ d, 0 ≤ C d) →
  (∀ lead, S.InlLeadCondition_2 lead → S.NumberFieldOrderReductionCondition_2 lead ε e C) → S.NumberFieldFinrankCondition_5 ε e C

def MvPolynomialCardCondition_12 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
      ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ Bounded (G g) (a i k)) ∧ ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def MvPolynomialCardCondition_20 : Prop := ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
  card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ Bounded g (f k)) →
  (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
      m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def ArithmeticEffectiveFormCondition (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop := ∀ i j, P.aevalEqPolynomial j (P.x (T i)) = if i = j then 1 else 0

def PairCardCondition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
  (u : B → Fin P.n → P.K), AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → card B ≤ g → (∀ β i, QuotOfSize g P.x (u β i)) →
  (∀ β, P.matrixDet (u β) ≠ 0) → ∃ 𝒢 : Finset P.K, FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      (Exceptional (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
        infinitePlaceMult (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i)) a b ≤
          (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def PairQuotOfSizeCondition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
  (𝒞 : PairForm.UniformlyEncardCondition P m k f), f ≠ 0 → AlgebraicIndependentAlgOfSize g P T → ArithmeticEffectiveFormCondition P T → DenBoundedDegreeCondition g 𝒞 →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDet (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringInProof_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        NumberFieldFinitePlaceValuationData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (AevalDegCondition P fun b => z.val (P.x b)) valuationSubringInProof_10 finitePlace_19

def PairMvPolynomialCondition_2 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : PairForm.UniformlyEncardCondition P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), ArithmeticEffectiveFormCondition P T → AlgebraicIndependentAlgOfSize g P T → DenBoundedDegreeCondition g 𝒞 →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y + (k + 1 / (g + 1) : ℝ) *
        (logHeight y / finrank ℚ F) + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def LiftCondition_13 : Prop := CharZeroCondition.NumberFieldInfinitePlaceCondition_2 → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → MvPolynomialCardCondition_9 G → MvPolynomialCardCondition_25 G →
  MvPolynomialCardCondition_4 G' (atSum G')
def LiftCondition_26 : Prop := ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → MvPolynomialCardCondition_4 G (atSum G) → MvPolynomialCardCondition_26 G'
def LiftCondition_34 : Prop := ∀ G G', Lift G G' → SystemLeadCondition_4 G'
def LiftCondition_46 : Prop := ∀ G G', Lift G G' → SystemLeadCondition G'
def LiftCondition_23 : Prop := SystemOrderReductionHypotheses → ∀ G G', Lift G G' → MvPolynomialCardCondition_26 G → SystemLeadCondition_4 G →
  SystemLeadCondition G → SystemLeadCondition_5 G'
def LiftCondition_27 : Prop := SystemLeadCondition_6 → ∀ G G', Lift G G' → SystemLeadCondition_5 G → IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 G' (atSum G')
def LiftCondition_22 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_26 G → NumberFieldExceptionalCondition G' (atSum G')
def LiftCondition_94 : Prop := ∀ G G', Lift G G' → NumberFieldExceptionalCondition G (atSum G) → UnivGcdCondition_2 G' G'
def LiftCondition_44 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → MvPolynomialCardCondition_12 G'
def LiftCondition_48 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_12 G → MvPolynomialCardCondition_20 G'
def LiftCondition_28 : Prop := ∀ G G', Lift G G' → MvPolynomialCardCondition_20 G → IsWeightedHomogeneousLogHeightTheory.MvPolynomialCardCondition_3 G (atSum G) →
  MvPolynomialIsHomogeneousCondition_11 G' (atSum G')
def LiftDualConditionCondition_2 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamGenCondition_2 G → MvPolynomialCardCondition_4 G (atSum G) →
  PairCardCondition G'
def LiftDualConditionCondition_3 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PairQuotOfSizeCondition G'
def LiftDualConditionCondition : Prop := NumberFieldFinitePlaceCondition_3 → PairNumberFieldCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → FamGenCondition G →
  PairQuotOfSizeCondition G → PairCardCondition G → PairMvPolynomialCondition_2 G'
def DualConditionCondition : Prop := DualCondition_2 → DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3 → ∀ G, PairMvPolynomialCondition_2 G → AbcStatementPairCondition G (atSum G)

end Arithmetic.V.EffectiveForm.HeightBounds
