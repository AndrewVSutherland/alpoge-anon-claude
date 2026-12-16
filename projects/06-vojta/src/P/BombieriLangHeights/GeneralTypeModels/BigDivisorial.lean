module
public import P.BombieriLangHeights.SearchProcedures.SearchProcedure
public import P.BombieriLangHeights.ExplicitHeights.ComputableCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting
def effectiveFormJump_9 (h : RangeFindCondition) : ℕ → ℕ :=
  EffectiveForm.jump fun g => ExplicitHeights.jumpVojtaConst g + rangeFind h g
end Arithmetic.V.SchemeSetting

noncomputable section
namespace Arithmetic.V.SchemeSetting
open NumberField Module MvPolynomial Arithmetic.V.EffectiveForm

structure EtaleChart {K : Type} [Field K] [CharZero K] {a : ℕ} (y : Fin a → K) (n : ℕ) where
  s : ℕ
  x : Fin n ⊕ Fin s → K
  ρ : Fin s → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  inv : MvPolynomial (Fin a ⊕ Fin n ⊕ Fin s) ℤ
  ne : ∀ i, x i ≠ 0
  root : ∀ i, aeval (Sum.elim y x) (ρ i) = 0
  unit : aeval (Sum.elim y x) (inv * (Matrix.of fun i j => pderiv (.inr (.inr j)) (ρ i)).det) = 1
  top : gen (Sum.elim y x) = ⊤

def ValuationSubringGenCondition {K : Type} [Field K] [CharZero K] {a n J : ℕ} {y : Fin a → K} (A : Fin J → EtaleChart y n) : Prop :=
  ∀ O : ValuationSubring K, (∀ c ∈ gen y, c ∈ O) → ∃ j, ∀ i, (A j).x i ∈ O

def NumberFieldEqnConditionCondition : Prop := ∀ (K : Type) [Field K] [CharZero K] (a n : ℕ) (Y : Fin a ⊕ Fin n → K) (ϑ : K),
  AlgebraicIndependent ℚ Y → IsAlgebraic (gen Y) ϑ → (gen fun o : Option _ => o.elim ϑ Y) = ⊤ →
    ∃ (J : ℕ) (A : Fin J → EtaleChart (Y ∘ .inl) n), ValuationSubringGenCondition A
def CharZeroCardCondition_3 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (K ι : Type) [Field K] [CharZero K] [Fintype ι] (a n : ℕ)
  (Y : Fin a ⊕ Fin n → K) (w : ι → K), a + n + Fintype.card ι ≤ g → AlgebraicIndependent ℚ Y →
    (∀ l, AlgOfSize g Y (w l)) → gen (Sum.elim Y w) = ⊤ → ∃ J ≤ G g, ∃ A : Fin J → EtaleChart (Y ∘ .inl) n,
      ValuationSubringGenCondition A ∧ ∀ j, (A j).s ≤ G g ∧ (∀ i, AlgOfSize (G g) Y ((A j).x i)) ∧ (∀ i, Bounded (G g) ((A j).ρ i)) ∧
        Bounded (G g) (A j).inv
def NumberFieldIsAdmissibleCondition_2 (G : ℕ → ℕ) : Prop := ∀ (a n : ℕ) (w : List SearchProcedure) (c : List SearchProcedureCarrier_2),
  searchProcedureFoldr (a, n, w) c = true → ∀ (K : Type) [Field K] [CharZero K] (x : ℕ → K),
    (AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) → (SearchProcedure.orderEqLeadingCoeff (a + n) w).val x = 0 →
    (gen fun i : Fin (a + n + 1) => x i) = ⊤ → let g := G (Encodable.encode c)
      ∃ J ≤ g, ∃ A : Fin J → EtaleChart (fun i : Fin a => x i) n, ValuationSubringGenCondition A ∧ ∀ j, (A j).s ≤ g ∧
        (∀ i, QuotOfSize g (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧ (∀ i, Bounded g ((A j).ρ i)) ∧
          Bounded g (A j).inv
def SearchProcedureEncodableCondition (G : ℕ → ℕ) : Prop := ∀ (g a n : ℕ) (w : List SearchProcedure), a + n + w.length ≤ g →
  (∀ p ∈ w, p.length ≤ 2 ^ g ∧ ∀ m ∈ p, m.2.length ≤ g ∧ ∀ i ∈ m.2, i ≤ g) → Encodable.encode (a, n, w) ≤ G g
def NumberFieldCharZeroCondition_8 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (y : Fin 0 → K) (A : EtaleChart y n), HasTrdeg k K n → PrimeSpectrumIsRegularLocalRing n (Algebra.adjoin k (Set.range A.x)) ∧
    ∀ q, ∀ z ∈ asIdealInProof (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ asIdealInProof (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K z = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i))

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)
def BombieriLangWith (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (V : ProjVariety k) (b : Fin (V.M + 1)) (hb : X b ∉ V.ideal)
    (n m : ℕ) (T : Fin n → Fin (V.M + 1)) (f : Fin (n + 1) → V.functionFieldInProof),
    let w := encodeBound V θ hb
    let t := fun l => w (some (T l))
    IntermediateField.adjoin ℚ {θ} = ⊤ → V.M + m ≤ g → AlgebraicIndependent ℚ t → (∀ o, AlgOfSize g t (w o)) →
      (∀ i, QuotOfSize g w (f i)) → BigDivisorial k m t f →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (V.M + 1) → F), V.IsPointInProof x → x b ≠ 0 →
        (Exceptional (G g) fun l => x (T l) / x b) ∨
          Height.logHeight x / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ArithmeticCondition_15 : Prop := CharZeroHasTrdegCondition_3 → NumberFieldEqnConditionCondition
def LiftDualConditionCondition_9 : Prop := SearchProcedureMvPolynomialCondition → NumberFieldEqnConditionCondition → RangeFindCondition
def LiftDualConditionCondition_10 : Prop := SearchProcedureMvPolynomialCondition → ∀ G G', Lift G G' → NumberFieldIsAdmissibleCondition_2 G'
def LiftDualConditionCondition_7 : Prop := ∀ G G', Lift G G' → SearchProcedureEncodableCondition G'
def DualConditionLiftCondition_6 : Prop := V.DualCondition_2 → SearchProcedureMvPolynomialCondition → ∀ h G G', Lift G G' → (∀ b, rangeFind h b ≤ G b) →
  SizeCalculus.ModelCondition G → Field.SizedPolynomialCondition G → SearchProcedureEncodableCondition G → NumberFieldIsAdmissibleCondition_2 G → CharZeroCardCondition_3 G'
def LiftCondition_141 : Prop := NumberFieldCharZeroCondition_4 → CharZeroHasTrdegCondition_2 → NumberFieldCharZeroCondition_2 → NumberFieldCharZeroCondition_8 →
  CharZeroSubalgebraCondition → SubalgebraPrimeSpectrumCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroCardCondition_3 G →
    ExplicitHeights.RegularCondition G → BombieriLangWith G'
def ArithmeticSchemeSettingCondition_25 : Prop := ∀ G, BombieriLangWith G → BombieriLang

def ComputableCondition_34 (h : RangeFindCondition) : Prop :=
  Computable (effectiveFormJump_9 h) ∧ CharZeroCardCondition_3 (effectiveFormJump_9 h) ∧ BombieriLangWith (effectiveFormJump_9 h)

end Arithmetic.V.SchemeSetting
