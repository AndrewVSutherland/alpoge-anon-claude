module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ComputableCondition2
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities

@[expose] public section

namespace Arithmetic.V.SchemeSetting
def effectiveFormJump_8 : ℕ → ℕ := EffectiveForm.jump CharZeroIntermediateFieldCondition_4.effectiveFormJump_5
def effectiveFormJump_7 : ℕ → ℕ := EffectiveForm.jump CharZeroIntermediateFieldCondition_4.effectiveFormJump_4
end Arithmetic.V.SchemeSetting

noncomputable section
namespace Arithmetic.V.SchemeSetting
open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic.V.EffectiveForm SchemeToBaseSpecToBaseData

def QuotOfSizeExteriorPowerCondition {k : Type} [Field k] [NumberField k] {V : SchemeToBaseSpecToBaseData k} {D : V.X.IdealSheafData} (g : ℕ)
    (d : V.ModelMvPolynomialDualIsHomogeneous D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ} (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  AlgebraicIndependentAlgOfSize g d.abcStatementPair (fun l => arithmeticSchemeSetting_2 (T l)) ∧ N ≤ g ∧
    ∀ i, ∃ f : V.K, QuotOfSize g (V.isHomogeneousEqEval_2 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)

def NumberFieldIdealSheafDataCondition_15 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (D : V.X.IdealSheafData)
    (d : V.ModelMvPolynomialDualIsHomogeneous D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    IsStrictNormalCrossingsDivisor D → (∀ i, V.ChartAffineOpensCondition D a (ω i)) → a ≤ g → QuotOfSizeExteriorPowerCondition g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PointImpl F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), PresheafStalkCondition P V.coord y → PresheafStalkCondition P ω z → y 0 ≠ 0 →
        (Exceptional (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.heightOneSpectrumLog D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def ArithmeticSchemeSettingCondition_3 : Prop := NumberFieldIdealSheafDataCondition_15 (atSum G) fun g r L L₀ => L / r - L₀ + G (g + r)
def ArithmeticSchemeSettingCondition_19 : Prop := NumberFieldIdealSheafDataCondition_15 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def LiftProConditionCondition : Prop := NumberFieldCharZeroCondition → NumberFieldIdealSheafDataCondition_4 → NumberFieldIdealSheafDataCondition_7 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldIntermediateField_3 G → NumberFieldIdealSheafDataCondition_6 G →
    (CharZeroIntermediateFieldCondition_4.ProCondition_3 G → ArithmeticSchemeSettingCondition_3 G') ∧ (CharZeroIntermediateFieldCondition_4.ProConditionPairConditionCondition G → ArithmeticSchemeSettingCondition_19 G')
def ArithmeticSchemeSettingCondition_23 : Prop := NumberFieldIdealSheafDataCondition_13 → ∀ G, ArithmeticSchemeSettingCondition_3 G → NumberFieldIdealSheafDataCondition_2

def ComputableCondition_79 : Prop := (Computable effectiveFormJump_8 ∧ ArithmeticSchemeSettingCondition_3 effectiveFormJump_8) ∧
  Computable effectiveFormJump_7 ∧ ArithmeticSchemeSettingCondition_19 effectiveFormJump_7

end Arithmetic.V.SchemeSetting
