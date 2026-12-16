module
public import P.VarietiesOverNumberFields.RegularFunctions.AbcStatementPairConditionCondition
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

namespace Arithmetic.V.SchemeSetting
def effectiveFormJump_11 : ℕ → ℕ := EffectiveForm.jump ExplicitHeights.effectiveFormJump_3
def effectiveFormJump_10 : ℕ → ℕ := EffectiveForm.jump ExplicitHeights.jumpVojtaConst
end Arithmetic.V.SchemeSetting

noncomputable section
namespace Arithmetic.V.SchemeSetting
open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic.V.EffectiveForm SchemeToBaseSpecToBaseData

section Defs
variable {k : Type} [Field k] [NumberField k] {V : SchemeToBaseSpecToBaseData k} {D : V.X.IdealSheafData}

def DimPresheafCondition (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def arithmeticSchemeSetting_2 {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def QuotOfSizeExteriorPowerCondition_2 (g : ℕ) (d : V.ModelMvPolynomialDualIsHomogeneous D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  AlgebraicIndependentAlgOfSize g d.abcStatementPair (fun l => arithmeticSchemeSetting_2 (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, QuotOfSize g (V.isHomogeneousEqEval_2 d.θ) (u l)) ∧ DimPresheafCondition D u) ∧
    ∀ i, ∃ f : V.K, QuotOfSize g (V.isHomogeneousEqEval_2 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def NumberFieldIdealSheafDataCondition_23 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k) (D : V.X.IdealSheafData)
    (d : V.ModelMvPolynomialDualIsHomogeneous D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.ChartAffineOpensCondition D a (ω i)) → a ≤ g → QuotOfSizeExteriorPowerCondition_2 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.PointImpl F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), PresheafStalkCondition P V.coord y → PresheafStalkCondition P ω z → y 0 ≠ 0 →
        (Exceptional (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.heightOneSpectrumLog D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def ArithmeticSchemeSettingCondition_33 : Prop := NumberFieldIdealSheafDataCondition_23 (atSum G) fun g r L L₀ => L / r - L₀ + G (g + r)
def ArithmeticSchemeSettingCondition_32 : Prop := NumberFieldIdealSheafDataCondition_23 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def NumberFieldIntermediateField_3 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (Exceptional g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def NumberFieldIdealSheafDataCondition_6 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
  (D : V.X.IdealSheafData) (d : V.ModelMvPolynomialDualIsHomogeneous D), (Exceptional g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.AevalIdentityMatrixDependent D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.abcStatementPair.heightOneSpectrumValuation (isLtAlgebraMap V.M d.θ y) ≤ V.heightOneSpectrumLog D y + G g ∧
        Height.logHeight (isLtAlgebraMap V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def NumberFieldIdealSheafDataCondition_21 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
  (D : V.X.IdealSheafData) (d : V.ModelMvPolynomialDualIsHomogeneous D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), ExteriorPowerMultiCondition d.aevalEqPolynomial E →
    (∀ i, V.ChartAffineOpensCondition D a (ω i)) → QuotOfSizeExteriorPowerCondition_2 g d T ω →
      ExplicitHeights.TagMatrixIccData (g + 2 * (g + 1) ^ 2) d.abcStatementPair 1 a fun i => E (ω i)
def NumberFieldIdealSheafDataCondition_13 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
  (D : V.X.IdealSheafData), IsStrictNormalCrossingsDivisor D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.ModelMvPolynomialDualIsHomogeneous D) (T : Fin V.dim → Fin (V.M + 1)), QuotOfSizeExteriorPowerCondition_2 g d T ω

def LiftCondition_164 : Prop := ∀ G G', Lift G G' → NumberFieldIntermediateField_3 G'
def LiftCondition_161 : Prop := ∀ G G', Lift G G' → NumberFieldIntermediateField_3 G → NumberFieldIdealSheafDataCondition_6 G'
def LiftCondition_213 : Prop := NumberFieldIdealSheafDataCondition_16 → KaehlerDifferentialAlgebraMap → NumberFieldIdealSheafDataCondition_21
def LiftCondition_211 : Prop := NumberFieldCharZeroCondition → NumberFieldSubalgebraCondition_14 → NumberFieldIdealSheafDataCondition_4 → NumberFieldIdealSheafDataCondition_21 →
  ∀ G G', Lift G G' → SizeCalculus.ModelCondition G → NumberFieldIntermediateField_3 G → NumberFieldIdealSheafDataCondition_6 G →
    (ExplicitHeights.PairMvPolynomialCondition G → ArithmeticSchemeSettingCondition_33 G') ∧ (ExplicitHeights.RegularConditionCondition G → ArithmeticSchemeSettingCondition_32 G')
def ArithmeticSchemeSettingCondition_7 : Prop := NumberFieldIdealSheafDataCondition_12 → RankDimCondition_2 → PrimeSpectrumAdjoinCondition → OpensIsClosedCondition →
  NumberFieldIsClosedCondition_2 → NumberFieldIdealSheafDataCondition_13
def ArithmeticSchemeSettingCondition_22 : Prop := NumberFieldIdealSheafDataCondition_13 → ∀ G, ArithmeticSchemeSettingCondition_33 G → NumberFieldIdealSheafDataCondition_2

def ComputableCondition_95 : Prop := (Computable effectiveFormJump_11 ∧ ArithmeticSchemeSettingCondition_33 effectiveFormJump_11) ∧
  Computable effectiveFormJump_10 ∧ ArithmeticSchemeSettingCondition_32 effectiveFormJump_10

end Arithmetic.V.SchemeSetting
