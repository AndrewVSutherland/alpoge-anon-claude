module
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition
public import P.BombieriLangHeights.ExplicitHeights.PairAlgebraicIndependentCondition

@[expose] public section

namespace Arithmetic.ExplicitHeights
def jumpVojtaConst : ℕ → ℕ := V.EffectiveForm.jump V.EffectiveLogDerivatives.ackInProof
def effectiveFormJump_3 : ℕ → ℕ := V.EffectiveForm.jump V.EffectiveLogDerivatives.jumpAck
end Arithmetic.ExplicitHeights

noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

def EqnCondition_2 (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.matrixDet (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.matrixDet (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def QuotOfSizeMatrixDetCondition (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  AlgebraicIndependentAlgOfSize g P T ∧ m + k + N ≤ g ∧ ∀ i, QuotOfSize g P.x (f i / P.matrixDet (P.x ∘ T) ^ m)

def TagMatrixIccData (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, QuotOfSize g P.x (u l)) ∧ EqnCondition_2 P m k u f

def PairMvPolynomialCondition_9 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), QuotOfSizeMatrixDetCondition g P T m k f → TagMatrixIccData g P m k f →
    (∀ i, Bounded g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.heightOneSpectrumValuation y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def PairAlgebraicIndependentCondition (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), QuotOfSizeMatrixDetCondition g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises P.x y →
      Exceptional (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.heightOneSpectrumValuation y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def RegularImpl (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.AevalConditionMatrixDetCondition m k (f i)

variable (G : ℕ → ℕ)

def RegularConditionCondition : Prop := PairMvPolynomialCondition_9 (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def PairMvPolynomialCondition : Prop := PairMvPolynomialCondition_9 (atSum G) fun g m d L => m * (L / d) + G (g + d)
def RegularCondition : Prop :=
  PairAlgebraicIndependentCondition (fun g P m f => TagMatrixIccData g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def RegularPairCondition : Prop :=
  PairAlgebraicIndependentCondition (fun g P m f => TagMatrixIccData g P m 0 f) G (atSum G) fun g d L => G g * (L / d) + G (g + d)
def NumberFieldIdealCondition_3 : Prop :=
  PairAlgebraicIndependentCondition (fun _ P m f => RegularImpl P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def PairAlgebraicIndependentCondition_8 : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), QuotOfSizeMatrixDetCondition g P T m 0 f →
    TagMatrixIccData g P m 0 f ∨ RegularImpl P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | Specialises P.x y ∧ ¬ Exceptional (G g) (y ∘ T) ∧ P.heightOneSpectrumValuation y ≤ b}.encard ≤ G (g + b)

def PairQuotOfSizeCondition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → HeightBounds.ArithmeticEffectiveFormCondition P T → QuotOfSizeMatrixDetCondition g P T m k f → TagMatrixIccData g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.FormsNcardCondition (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, QuotOfSize g P.x (u a i)) ∧ (∀ a, P.matrixDet (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PointImpl P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.matrixDet (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (valuationSubringInProof_10 : Fin m → InfinitePlace F → Fin n) (finitePlace_19 : Fin m → FinitePlace F → Fin n),
        PairForm.NumberFieldFinitePlaceValuationData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.matrixDet (u a)))
          (fun a i => z.val (u a i)) (PairForm.AevalDegCondition P fun b => z.val (P.x b)) valuationSubringInProof_10 finitePlace_19

def TopologicalSpaceDimCondition : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def PairRegularCondition : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), RegularImpl P m k f →
  TagMatrixIccData (2 * (P.M + 1) ^ 2) P m k f
def PairLiftCondition : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.AevalConditionMatrixDetCondition m k (f i)) →
  ∃ g T, QuotOfSizeMatrixDetCondition g P T m k f ∧ TagMatrixIccData g P m k f
def LiftHeightTransferCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → HeightTransferImpl.CharZeroAlgebraicIndependent G → HeightTransferImpl.FamValuationSubringCondition G →
  PairQuotOfSizeCondition_2 G'
def LiftLangCondition : Prop := ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → Field.FamGenCondition G → PairQuotOfSizeCondition_2 G →
  (HeightBounds.PairCardCondition G → RegularConditionCondition G') ∧ (mvPolynomialMatrix.PairCardCondition_2 G → PairMvPolynomialCondition G')
def LiftLangCondition_2 : Prop := ∀ G G', Lift G G' → LangImpl.PairAlgebraicIndependentCondition_2 G →
  (RegularConditionCondition G → RegularCondition G') ∧ (PairMvPolynomialCondition G → RegularPairCondition G')
def LiftSchemeSettingCondition : Prop := PairRegularCondition → ∀ G G', Lift G G' → RegularCondition G → NumberFieldIdealCondition_3 G'
def ModelConditionCondition_2 : Prop := ∀ G G', Lift G G' → TopologicalSpaceDimCondition G'
def LiftRegularConditionCondition : Prop := ∀ G G', Lift G G' → TopologicalSpaceDimCondition G → RegularCondition G → NumberFieldIdealCondition_3 G → PairAlgebraicIndependentCondition_8 G'
def PairConditionValuationCondition : Prop := PairLiftCondition → ∀ G, (RegularConditionCondition G → PairCondition_4) ∧ (ValuationCondition G → PairMvPolynomialCondition G → PairCondition_3) ∧
  (RegularCondition G → PairAlgebraicIndependentCondition_3)

def ArithmeticCondition_14 : Prop := Computable jumpVojtaConst ∧ RegularConditionCondition jumpVojtaConst ∧ RegularCondition jumpVojtaConst ∧
  NumberFieldIdealCondition_3 jumpVojtaConst ∧ PairAlgebraicIndependentCondition_8 jumpVojtaConst
def CosSinDistCondition : Prop := Computable effectiveFormJump_3 ∧ PairMvPolynomialCondition effectiveFormJump_3 ∧ RegularPairCondition effectiveFormJump_3
def MaxCandidateOrderCondition : Prop := HeightTransferImpl.LiftCondition_25 → HeightTransferImpl.LiftCondition_30 → LangImpl.LangCondition_6 → ComputableJumpCondition →
  PairRegularCondition → LiftHeightTransferCondition → LiftLangCondition → LiftLangCondition_2 → LiftSchemeSettingCondition → ModelConditionCondition_2 → LiftRegularConditionCondition →
    (ValuationConditionAckCondition → ArithmeticCondition_14) ∧ (ValuationConditionJumpAckCondition → CosSinDistCondition)

end Arithmetic.ExplicitHeights
