module
public import P.BombieriLangHeights.ExplicitTowerBounds.TowerCondition
public import P.BombieriLangHeights.ExplicitTowerBounds.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties
open Arithmetic.ExplicitHeights Arithmetic.DivisorialModels Real

structure IsSmoothIsSaturatedCondition (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : PointImpl P.K F) : Prop where
  specIdentity : AlgOfSizeCondition s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, AlgOfSize s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, ArithmeticCondition_2 O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : Place F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : Place F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, OrthonormalCondition s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def EquivPermCondition_3 : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), IsTranscendenceBasisCondition a P T → AlgOfSizeValuationSubringCondition g P T e t b → OrthonormalCondition g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : FinitePlace F), IsSmoothIsSaturatedCondition s N E P T z →
    Place.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', OrthonormalCondition s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.matrixDet u')) ^ e ∨
        exp (L * Place.logNorm (.inr w)) * w (z.val (P.matrixDet u)) ≤ w (z.val (P.matrixDet u')))

def PairNumberFieldCondition_7 : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), IsTranscendenceBasisCondition a P T → AlgOfSizeValuationSubringCondition_2 g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F), IsSmoothIsSaturatedCondition s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, OrthonormalCondition s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.matrixDet u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.matrixDet u)) ^ e)

def PairNumberFieldCondition_5 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), IsTranscendenceBasisCondition a P T → AlgOfSizeValuationSubringCondition g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F), IsSmoothIsSaturatedCondition s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, OrthonormalCondition s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def PairNumberFieldCondition_6 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), IsTranscendenceBasisCondition a P T → QuotOfSizeMatrixDetCondition g P T m k f → HeightBounds.ArithmeticEffectiveFormCondition P T →
  (∀ i, ValuationSubringIsDivisorial P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F) (w : Place F), IsSmoothIsSaturatedCondition s N E P T z →
    ∃ u, OrthonormalCondition s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.matrixDet u))) - normNormFinrank w (z.val ∘ u) + inrNormFinrank P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def PairAlgOfSizeCondition_4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  IsTranscendenceBasisCondition a P T → QuotOfSizeMatrixDetCondition g P T m k f → HeightBounds.ArithmeticEffectiveFormCondition P T → (∀ i, AlgOfSize (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
      let c := fun w : Place F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def PairNumberFieldCondition_9 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), IsTranscendenceBasisCondition a P T → QuotOfSizeMatrixDetCondition g P T m k f → HeightBounds.ArithmeticEffectiveFormCondition P T →
  (∀ i, ValuationSubringIsDivisorial P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), IsSmoothIsSaturatedCondition s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.heightOneSpectrumValuation (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def SubgroupEquivBoxPminData : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), IsTranscendenceBasisCondition a P T →
  AlgebraicIndependentAlgOfSize g P T → (∀ i, AlgOfSize g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), AlgOfSizeCondition (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, lamInProof (g + 1) G ∧ PairAlgOfSizeCondition_4 (g + 1) G ∧ PairNumberFieldCondition_9 (g + 1) G ∧ SubgroupEquivBoxPminData (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def SpaceBallCondition (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), IsTranscendenceBasisCondition (g + 1) P T → AlgebraicIndependentAlgOfSize g P T → HeightBounds.ArithmeticEffectiveFormCondition P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : PointImpl P.K F, z.val ∘ P.x = y ∧
        IsSmoothIsSaturatedCondition (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def LiftCondition_47 : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairValuationSubringCondition_2 a G → EquivPermCondition_3 a G'
def LiftConditionCondition_9 : Prop := NumberFieldPlaceCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairValuationSubringCondition a G → PairNumberFieldCondition_7 a G'
def LiftCondition_36 : Prop := NumberFieldPlaceCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairNumberFieldCondition_7 a G → EquivPermCondition_3 a G → PairNumberFieldCondition_5 a G'
def LiftCondition_35 : Prop := NumberFieldPlaceCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairAlgOfSizeCondition_4 a G → PairNumberFieldCondition_7 a G → PairNumberFieldCondition_5 a G →
  PairNumberFieldCondition_6 a G'
def LiftCondition_38 : Prop := NumberFieldPlaceCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairAlgOfSizeCondition_4 a G'
def ErrCoreCondition : Prop := NumberFieldPlaceCondition → PairForm.PairNumberFieldCondition → ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → PairAlgOfSizeCondition_4 a G →
  PairNumberFieldCondition_6 a G → PairNumberFieldCondition_9 a G'
def CardCarrierCondition : Prop := ∀ a G G', MatrixTranslateIsSymmPhaseCases a G G' → SubgroupEquivBoxPminData a G'
def LiftLangCondition : Prop := PairFilterLogUpdateCommData → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  SpaceBallCondition s N e err → IsCMConditionIsAlgebraicCondition e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def LiftLangCondition_2 : Prop := PairFilterLogUpdateCommData → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  SpaceBallCondition s N e err → PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def ErrCondition_3 : Prop := NumberFieldCharZeroCondition_4 → CharZeroHasTrdegCondition_2 → NumberFieldCharZeroCondition_2 → IdealSheafHeights.NumberFieldCharZeroCondition_5 →
  ∀ A e err, PairAlgebraicIndependentCondition (fun _ P m f => ∀ i, ValuationSubringIsDivisorial P m 0 (f i)) A e err →
    NumberFieldIdealCondition_6 (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end Arithmetic.TowerFactorials
