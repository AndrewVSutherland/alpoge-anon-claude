module
public import P.DiophantineApplications.PlaneModelHeights.LiftCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

def corollariesCurves_2 (g : ℕ) : ℕ := (4 * (g + 1)) ^ 4

def NumberFieldInlConditionCondition : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K)
  (g : ℕ) (H : ℝ) (a b : K), InlCondition F t y g H a → InlCondition F t y g H b →
    InlCondition F t y (corollariesCurves_2 g) (corollariesCurves_2 g * (1 + H)) (a + b) ∧
      InlCondition F t y (corollariesCurves_2 g) (corollariesCurves_2 g * (1 + H)) (a * b)

def NumberFieldDegreeLeCondition_2 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (g : ℕ) (H : ℝ) (a : K), IsModel P t y → DegreeLe P g → height P ≤ H →
    InlCondition F t y g H a → InlCondition F t y (corollariesCurves_2 g) (corollariesCurves_2 g * (1 + H)) a⁻¹

def NumberFieldDerivationCondition_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a : K), IsModel P t y → D t = 1 →
    DegreeLe P g → height P ≤ H → InlCondition F t y g H a →
      InlCondition F t y (corollariesCurves_2^[3] (g + 1)) (corollariesCurves_2^[3] (g + 1) * (1 + H)) (D a)

def NumberFieldDegreeLeCondition_5 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IsModel P t y → DegreeLe P g → InlCondition F t y g H a →
    Transcendental F a → FiniteDimensional F⟮a⟯ K ∧ finrank F⟮a⟯ K ≤ 2 * (g + 1) ^ 3

def NumberFieldDegreeLeCondition_4 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IsModel P t y → DegreeLe P g → InlCondition F t y g H a →
    {O : pointsImpl F K | ¬ (a ∈ O.1 ∧ ht (valueImpl O a) ≤
      corollariesCurves_2 g * (1 + H + ht (valueImpl O t) + ht (valueImpl O y)))}.encard ≤ corollariesCurves_2 g

def NumberFieldDegreeLeCondition_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y a : K) (g : ℕ) (H : ℝ), IsModel P t y → DegreeLe P g → InlCondition F t y g H a →
    a ≠ 0 → {O : pointsImpl F K | valueImpl O a = 0}.encard ≤ 4 * (g + 1) ^ 3

def NumberFieldDerivationCondition_6 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ) (H : ℝ) (a b : K), IsModel P t y →
    D t = 1 → DegreeLe P g → height P ≤ H → InlCondition F t y g H a → InlCondition F t y g H b → D a ≠ 0 →
      {O : pointsImpl F K | (corollariesCurves_2^[2] g : ℝ) * (1 + H + ht (valueImpl O a)) <
        ht (valueImpl O b)}.encard ≤ corollariesCurves_2^[2] g

def NumberFieldDerivationCondition_5 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (P : F[X][X]) (t y : K) (D : Derivation F K K) (g : ℕ), IsModel P t y → D t = 1 → DegreeLe P g →
    {O : pointsImpl F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ corollariesCurves_2 g

def CorollariesCurvesCondition_34 : Prop := NumberFieldInlConditionCondition → NumberFieldDegreeLeCondition_2 → NumberFieldDerivationCondition_4
def CorollariesCurvesCondition_23 : Prop := DerivationValuationCondition → NumberFieldDegreeLeCondition_4
def CorollariesCurvesCondition_26 : Prop := DerivationValuationCondition → NumberFieldDegreeLeCondition_5 → NumberFieldDegreeLeCondition_6
def CorollariesCurvesCondition_24 : Prop := DerivationValuationCondition → NumberFieldDegreeLeCondition_5 → NumberFieldDerivationCondition_6
def CorollariesCurvesCondition_29 : Prop := DerivationValuationCondition → NumberFieldDegreeLeCondition_6 → NumberFieldDerivationCondition_5

def LiftCondition_244 : Prop := NumberFieldInlConditionCondition → NumberFieldDegreeLeCondition_2 → NumberFieldDerivationCondition_4 → NumberFieldDegreeLeCondition_4 →
  NumberFieldDegreeLeCondition_6 → NumberFieldDerivationCondition_6 → NumberFieldDerivationCondition_5 → ∀ G G', Lift G G' → SubmonoidConditionRepCondition G'

end Corollaries.Curves
