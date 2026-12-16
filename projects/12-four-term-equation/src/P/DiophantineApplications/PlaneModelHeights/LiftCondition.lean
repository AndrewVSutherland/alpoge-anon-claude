module
public import P.DiophantineApplications.PowerSeriesAtPoints.Sized
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.VojtaBound

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData

def DerivationValuationCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K],
  (∀ O : pointsImpl F K, ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = valueImpl O f) ∧ (∀ c : F, valueImpl O (algebraMap F K c) = c) ∧
    ∀ f, valueImpl O f ≠ 0 → f⁻¹ ∈ O.1) ∧
  ∀ t : K, Transcendental F t → FiniteDimensional F⟮t⟯ K → ∀ c : F,
    {O : pointsImpl F K | valueImpl O t = c}.encard ≤ (2 * finrank F⟮t⟯ K : ℕ)

def NumberFieldDegreeLeCondition_3 (G : ℕ → ℕ) : Prop := ∀ (F₀ F K : Type) [Field F₀] [NumberField F₀] [Field F] [NumberField F]
  [Algebra F₀ F] [Field K] [Algebra F K] (P : F₀[X][X]) (t y : K) (g : ℕ), IsCurveFunctionField F K → DegreeLe P g →
    IsModel (P.map (mapRingHom (algebraMap F₀ F))) t y →
      ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra F₀ K₀) (t₀ y₀ : K₀) (B : Set (pointsImpl F K)), IsCurveFunctionField F₀ K₀ ∧
        IsModel P t₀ y₀ ∧ functionFieldGenus F₀ K₀ = functionFieldGenus F K ∧ B.encard ≤ G g ∧
        (∀ (P' : F₀[X][X]) (t' y' : K₀), IsModel P' t' y' →
          ∃ t'' y'' : K, IsModel (P'.map (mapRingHom (algebraMap F₀ F))) t'' y'') ∧
        ∀ O ∉ B, ∀ a b : F₀, algebraMap F₀ F a = valueImpl O t → algebraMap F₀ F b = valueImpl O y →
          ∃ valuationSubringRatFunc_4 : pointsImpl F₀ K₀, valueImpl valuationSubringRatFunc_4 t₀ = a ∧ valueImpl valuationSubringRatFunc_4 y₀ = b

def CharZeroDegreeLeCondition_3 (G : ℕ → ℕ) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (P : k[X][X])
  (t y : K) (n : ℕ), IsCurveFunctionField k K → IsModel P t y → DegreeLe P n →
    (P.IsPrimitive → {p : k × k | P.evalEval p.1 p.2 = 0}.encard ≤ (pointsImpl k K).encard + G n) ∧ functionFieldGenus k K ≤ G n

def CharZeroPowerSeriesCondition (G : ℕ → ℕ) : Prop := ∀ (L : Type) [Field L] [CharZero L] (g : ℕ),
  let A : ℕ → PowerSeries L → Prop := fun n f => ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe W n ∧
    W.eval₂ (Polynomial.coeToPowerSeries.ringHom) f = 0
  (∀ f, A g f → PowerSeries.X ^ (g + 1) ∣ f → f = 0) ∧ (∀ f, A g f → A (G g) (PowerSeries.derivativeFun f)) ∧
    ∀ (n : ℕ) (a : Fin n → PowerSeries L) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L), n ≤ g →
      (∀ i, A g (a i)) → W.natDegree ≤ g → (∀ j, (W.coeff j).totalDegree ≤ g) →
      W.map (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom ≠ 0 →
      W.eval₂ (MvPolynomial.aeval a : MvPolynomial (Fin n) L →ₐ[L] PowerSeries L).toRingHom f = 0 → A (G g) f

def CharZeroCardCarrierCondition_15 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι : Type)
  [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (e : ℕ), ∃ Φ : Curves.ModelValuationSubringFieldAdjoinData Y e, ∀ p a b,
    Φ.matrixInProof_169 (Y.kernel p) a b =
      (∑ l, P.x p (𝓑.dual l) * algebraMap k P.L ((𝓑.table l b a).eval (e : k))) / ((e : P.L) - P.x p 𝓑.t)

def LiftLiftConditionCondition_3 : Prop := CharZeroTranscendentalCondition_2 → CharZeroLinearIndependentCondition → EtaleCoordinatesFrameCurParData hspanFinrank
def LiftLiftConditionCondition_4 : Prop := DerivationValuationCondition → MvPolynomialBoundedDegreeCondition → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → SubmonoidConditionRepCondition G'
def LiftConditionLiftCondition_2 : Prop := ValuationConditionJumpCondition → CharZeroTranscendentalCondition → NumberFieldIsIntegralCondition → CharZeroLinearIndependentCondition → MvPolynomialBoundedDegreeCondition → ∀ G G', ClosedConditionDimCondition 1 G G' →
  NumberFieldQuotOfSizeCondition G → SubmonoidConditionRepCondition G → NumberFieldDegreeLeCondition G'
def LiftCondition_8 : Prop := DerivationValuationCondition → CharZeroLinearIndependentCondition → MvPolynomialBoundedDegreeCondition → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G → SubmonoidConditionRepCondition G →
  NumberFieldSizedCondition G'
def LiftCondition_91 : Prop := DerivationValuationCondition → NumberFieldDerivationCondition
def LiftMatrixCondition_2 : Prop := ∀ G G', Lift G G' → CharZeroPowerSeriesCondition G'
def LiftMatrixCondition : Prop := PowerSeriesMatrixCondition → SpaceAnalyticAtCondition.CharZeroIsAlgClosedCondition_13 → CharZeroLinearIndependentCondition → CardCarrierPowerSeriesCondition → DerivationValuationCondition →
  ∀ G G', Lift G G' → SubmonoidConditionRepCondition G → CharZeroPowerSeriesCondition G → NumberFieldCardCarrierCondition_2 G'
def LiftMatrixCondition_3 : Prop := ValuationConditionJumpCondition → DerivationValuationCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → NumberFieldQuotOfSizeCondition G → SubmonoidConditionRepCondition G → NumberFieldCardCarrierCondition G'
def MatrixLiftCondition_5 : Prop := CharZeroDerivationCondition_4 → DerivationRangeCondition → NumberFieldDerivationCondition → CharZeroAdjoinCondition → CharZeroCardCarrierCondition_4 → CharZeroCardCarrierCondition_15 →
  CharZeroCardCarrierCondition_3 → CharZeroCardCarrierCondition_2 → CardCarrierPowerSeriesCondition → CardNatAbsCondition_2 → MvPolynomialCoeffCondition_2 → PowerSeriesConstantCoeffCondition →
    ∀ G G', Lift G G' → SubmonoidConditionRepCondition G → PowerSeriesCardCondition G → NumberFieldCardCarrierCondition_3 G'
def LiftCondition_85 : Prop := ValuationConditionJumpCondition → DerivationValuationCondition → NumberFieldDerivationCondition → MvPolynomialBoundedDegreeCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → SubmonoidConditionRepCondition G →
  ErrNumberFieldCondition_4 G'
def LiftCondition_40 : Prop := ValuationConditionJumpCondition → DerivationValuationCondition → CharZeroDerivationCondition_4 → NumberFieldDerivationCondition → CardCarrierPowerSeriesCondition → CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition →
  CharZeroCardCarrierCondition → CardNatAbsCondition_2 → MvPolynomialCoeffCondition_2 → MvPolynomialBoundedDegreeCondition → ∀ G G', ClosedConditionDimCondition 1 G G' → SubmonoidConditionRepCondition G → NumberFieldSizedCondition G →
    NumberFieldCardCarrierCondition_2 G → NumberFieldCardCarrierCondition G → NumberFieldCardCarrierCondition_3 G → CharZeroMvPolynomialCondition_11 G → NumberFieldCardCarrierCondition_5 G'
def LiftCondition_73 : Prop := DerivationValuationCondition → CharZeroLinearIndependentCondition → EtaleCoordinatesFrameCurParData hspanFinrank → ∀ G G', Lift G G' → NumberFieldQuotOfSizeCondition G →
  NumberFieldCardCarrierCondition_4 G'
def LiftCondition_41 : Prop := DerivationValuationCondition → CharZeroLinearIndependentCondition → CharZeroDerivationCondition_4 → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G → NumberFieldDegreeLeCondition G →
  NumberFieldSizedCondition G → ErrNumberFieldCondition_4 G → ErrNumberFieldCondition_2 G'
def LiftCondition_86 : Prop := DerivationValuationCondition → CharZeroLinearIndependentCondition → CharZeroDerivationCondition_4 → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G → NumberFieldDegreeLeCondition G →
  ErrNumberFieldCondition_4 G → NumberFieldCardCarrierCondition_5 G → NumberFieldCardCarrierCondition_4 G → ErrNumberFieldCondition G'
def LiftCondition_87 : Prop := DerivationValuationCondition → CharZeroPointCondition_4 → CharZeroPointCondition_3 → CharZeroBirationalCondition → ∀ G G', Lift G G' → NumberFieldDegreeLeCondition_3 G'
def LiftCondition_62 : Prop := NumberFieldIsIntegralCondition → ∀ G G', Lift G G' → CharZeroDegreeLeCondition_3 G'
def LiftCondition_97 : Prop := NormedAddCommGroupInnerProduct_3 hspanFinrank → ∀ G G', Lift G G' → ErrNumberFieldCondition_2 G → ErrNumberFieldCondition G →
  CorollariesCondition_4 G → NumberFieldGenusCondition_4 G'
def LiftCondition_69 : Prop := DerivationValuationCondition → NormedAddCommGroupInnerProduct_3 hspanFinrank → NumberFieldFinrankCondition_20 → ∀ G G', Lift G G' →
  NumberFieldIntermediateField G → NumberFieldDegreeLeCondition_3 G → ErrNumberFieldCondition_2 G → ErrNumberFieldCondition G → CorollariesCondition_5 G → NumberFieldGenusCondition_2 G'
def LiftCondition_79 : Prop := ∀ G G', Lift G G' → CharZeroDegreeLeCondition_3 G → NumberFieldGenusCondition_2 G → NumberFieldGenusCondition G'

end Corollaries.Curves
