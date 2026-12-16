module
public import P.BombieriLangHeights.HeightTransferSites.ExplicitInequalities
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights Real

def AlgOfSizeValuationSubringCondition (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  AlgebraicIndependentAlgOfSize g P T ∧ HeightBounds.ArithmeticEffectiveFormCondition P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, AlgOfSize g (P.x ∘ T) (t j)) ∧
    AlgOfSize g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, IsDivisorial ℚ P.n O → ArithmeticCondition_2 O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.matrixDet u ^ e)

def OrthonormalCondition (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, AlgOfSize g (P.x ∘ T) (u l)) ∧ P.matrixDet u ≠ 0

open Classical in
def inrNormFinrank (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : Place F) : ℝ :=
  if ∃ v, w = .inr v ∧ PairForm.AevalDegCondition P y v then w.logNorm else 0

variable (G : ℕ → ℕ)

def PairValuationSubringCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), AlgOfSizeValuationSubringCondition g P T e t b → ArithmeticCondition_2 O t → OrthonormalCondition g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.matrixDet u ^ e) ∨ ∃ u', OrthonormalCondition (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.matrixDet u) < O.valuation (P.matrixDet u')

def ArithmeticSearchHeightsCondition : Prop := ∀ (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : PointImpl E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → AlgOfSizeCondition (G g) E.y z → Place.bound (.inr w) (factorial (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, AlgOfSize g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def EquivPermCondition_3 (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → AlgOfSizeValuationSubringCondition g P T e t b → OrthonormalCondition g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : FinitePlace F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
    Place.bound (.inr w) (factorial (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', OrthonormalCondition (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.matrixDet u')) ^ e ∨
          exp (L * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u)) ≤ w (z.val (P.matrixDet u')))

def PairNumberFieldCondition_5 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  AlgOfSizeValuationSubringCondition g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F),
    AlgOfSizeCondition (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, OrthonormalCondition (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u)) +
        log (w.bound (factorial (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def PairNumberFieldCondition_6 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  QuotOfSizeMatrixDetCondition g P T m k f → HeightBounds.ArithmeticEffectiveFormCondition P T → (∀ i, ValuationSubringIsDivisorial P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
    ∃ u, OrthonormalCondition (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + inrNormFinrank P (z.val ∘ P.x) w) +
        log (w.bound (factorial (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def PairSpecialisesCondition : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), AlgebraicIndependentAlgOfSize g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises P.x y → Exceptional (G g) (y ∘ T) ∨
    ∃ z : PointImpl P.K F, AlgOfSizeCondition g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def PairAlgOfSizeCondition_4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  QuotOfSizeMatrixDetCondition g P T m k f → HeightBounds.ArithmeticEffectiveFormCondition P T → (∀ i, AlgOfSize (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
      let c := fun w : Place F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def ErrPairCondition : Prop := ∀ e err, PairNumberFieldCondition_3 e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), QuotOfSizeMatrixDetCondition g P T m k f → HeightBounds.ArithmeticEffectiveFormCondition P T → (∀ i, ValuationSubringIsDivisorial P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), AlgOfSizeCondition (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    Exceptional (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.heightOneSpectrumValuation (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def LiftCondition_32 : Prop := EtaleCoordinatesAlgOfSizeCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → AppSubMatrixDistribSMulData G → DerivationIntermediateFieldCondition G → PairValuationSubringCondition_2 G'
def LiftCondition_108 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → NumberFieldGermCondition G → ArithmeticSearchHeightsCondition G'
def LiftLiftConditionCondition_2 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → ArithmeticSearchHeightsCondition G → PairValuationSubringCondition_2 G → EquivPermCondition_3 G' (· = 1)
def LiftCondition_47 : Prop := NumberFieldPlaceCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → EquivPermCondition_3 G (· = 1) → EquivPermCondition_3 G' fun _ => True
def LiftCondition_36 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → IdealSheafHeights.PairAlgOfSizeCondition_2 G →
  EquivPermCondition_3 G (fun _ => True) → PairNumberFieldCondition_5 G'
def LiftCondition_35 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PairAlgOfSizeCondition_4 G → IdealSheafHeights.PairAlgOfSizeCondition_2 G →
  PairNumberFieldCondition_5 G → PairNumberFieldCondition_6 G'
def LiftCondition_138 : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → CharZeroAlgebraicIndependent G → Field.FamGenCondition G →
  PairSpecialisesCondition G'
def LiftCondition_38 : Prop := NumberFieldPlaceCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldQuotOfSizeCondition G → PairAlgOfSizeCondition_4 G'
def LiftLangCondition_4 : Prop := NumberFieldPlaceCondition → PairForm.PairNumberFieldCondition → ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PairAlgOfSizeCondition_4 G →
  PairNumberFieldCondition_6 G → ErrPairCondition G'
def LiftLangCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → PairAlgOfSizeCondition_4 G → PairSpecialisesCondition G → ErrPairCondition G →
  (ArithmeticCondition_187 G → RegularConditionCondition G') ∧ (ArithmeticCondition_139 G → PairMvPolynomialCondition G')
def LiftLangCondition_2 : Prop := ∀ G G', Lift G G' → LangImpl.PairAlgebraicIndependentCondition_2 G →
  (RegularConditionCondition G → LangVojtaWith G') ∧ (PairMvPolynomialCondition G → RegularPairCondition G')
def LiftSchemeSettingCondition : Prop := NumberFieldCharZeroCondition_4 → CharZeroHasTrdegCondition_2 → NumberFieldCharZeroCondition_2 → IdealSheafHeights.NumberFieldCharZeroCondition_5 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → LangVojtaWith G → SchemeSetting.BombieriLangWith G'

end Arithmetic.DivisorialModels
