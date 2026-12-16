module
public import P.DiophantineApplications.AbcStatementSettings.Pair

@[expose] public section

noncomputable section
namespace Arithmetic.NumberFieldProjectivizationCondition
open NumberField Height IsDedekindDomain Real Module MvPolynomial
variable {F : Type} [Field F]

def mLeLog (x y : Fin 2 → F) : F := x 0 * y 1 - x 1 * y 0
def formInProof_3 (a b c u : Fin 2 → F) : F := mLeLog a u * mLeLog b c / (mLeLog a b * mLeLog u c)
def FormCondition {k : ℕ} (x : Fin k → Fin 2 → F) : Prop := ∀ i j, i ≠ j → mLeLog (x i) (x j) ≠ 0
def formInProof_7 {k : ℕ} (x : Fin k → Fin 2 → F) (q : Fin 4 ↪ Fin k) : F := formInProof_3 (x (q 0)) (x (q 1)) (x (q 2)) (x (q 3))
def finRotateInProof {k : ℕ} (x : Fin k → Fin 2 → F) (σ : Equiv.Perm (Fin k)) : F :=
  (∏ i, mLeLog (x (σ i)) (x (σ (finRotate k i))))⁻¹

structure MvPolynomialIsHomogeneousAlgebraic_2 (F : Type) [Field F] (δ : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous δ
  coprime : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0
namespace MvPolynomialIsHomogeneousAlgebraic_2
variable {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)
def lift (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)
def LiftCondition_2 (x : Fin 2 → F) : Prop := x ≠ 0 ∧ ∃ i j : ℕ, i < j ∧ mLeLog (f.lift^[i] x) (f.lift^[j] x) = 0
def ProjectivizationLiftCondition (B : ℕ) : Prop := {P : Projectivization F (Fin 2 → F) | f.LiftCondition_2 P.rep}.encard ≤ B
variable [NumberField F]
def size : ℝ := logHeight (fun p : Fin 2 × Fin (δ + 1) =>
  (f.form p.1).coeff (Finsupp.single (0 : Fin 2) (p.2 : ℕ) + Finsupp.single (1 : Fin 2) (δ - (p.2 : ℕ)))) + finrank ℚ F
def ClosedConditionDimCondition_2 (g : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (M : GL (Fin 2) F) : Prop := ∀ x, g.lift (M.val.mulVec x) = M.val.mulVec (f.lift x)
def TagMatrixIccData : Prop := f.LiftCondition_2 ![0, 1] ∧ f.LiftCondition_2 ![1, 1] ∧ f.LiftCondition_2 ![1, 0]
def SizeIntermediateFieldCondition : Prop := f.TagMatrixIccData ∧ ∀ g M, f.ClosedConditionDimCondition_2 g M → g.TagMatrixIccData → f.size ≤ g.size
def SubMatrixLowRelEqCases : Prop := f.SizeIntermediateFieldCondition ∧ IntermediateField.adjoin ℚ {t : F | f.LiftCondition_2 ![t, 1]} = ⊤
end MvPolynomialIsHomogeneousAlgebraic_2

def NumberFieldFinrankCondition_3 : Prop := ∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition B
def NumberFieldWeierstrassCurveCondition_5 : Prop := ∀ δ, 2 ≤ δ → ∀ (F : Type) [Field F] [NumberField F], ∃ B, ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition B
def NumberFieldWeierstrassCurveCondition_129 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], ∃ B : ℕ,
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B
def NumberFieldFinrankCondition_222 : Prop := ∀ d, ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F], finrank ℚ F = d →
  ∀ (E : WeierstrassCurve F) [E.IsElliptic], {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ B

variable [NumberField F] {k : ℕ}
def heightOneSpectrumValuation_5 (x : Fin k → Fin 2 → F) : ℝ := ∑ᶠ (v : HeightOneSpectrum (𝓞 F))
  (_ : ∃ q, v.valuation F (formInProof_7 x q) ≠ 1), log (Ideal.absNorm v.asIdeal)
def logHeightInProof_3 (x : Fin k → Fin 2 → F) : ℝ := ∑ q, logHeight₁ (formInProof_7 x q)
def IsWeightedHomogeneousCondition (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) : Prop :=
  G ≠ 0 ∧ ∀ i, G.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) e

def MvPolynomialNumberFieldCondition_2 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogeneousCondition G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCondition x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + ε * logHeightInProof_3 x + log |(discr F : ℝ)| + C
def MvPolynomialNumberFieldCondition_5 : Prop := ∀ k, 4 ≤ k → ∀ d, ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin k × Fin 2) ℤ) (e : ℕ) (C : ℝ), IsWeightedHomogeneousCondition G e ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : Fin k → Fin 2 → F, FormCondition x →
    aeval (fun p => x p.1 p.2) G ≠ 0 →
    logHeight (finRotateInProof x) ≤ heightOneSpectrumValuation_5 x + ε * logHeightInProof_3 x + C * (1 + log |(discr F : ℝ)|)
def NumberFieldLogHeightCondition_12 : Prop := ∀ k, 13 ≤ k → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (x : Fin k → Fin 2 → F),
  FormCondition x → logHeightInProof_3 x ≤ 3 * k * (k - 1) ^ 2 * (logHeight (finRotateInProof x) - heightOneSpectrumValuation_5 x) +
    10 * k ^ 2 * heightOneSpectrumValuation_5 x + C * finrank ℚ F
def NumberFieldFinrankCondition : Prop := (∀ δ, 2 ≤ δ → ∀ d, ∃ B, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.SubMatrixLowRelEqCases → f.ProjectivizationLiftCondition B) → NumberFieldFinrankCondition_3
def NumberFieldLiftConditionCondition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ B : ℕ), 2 ≤ B →
  (∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.SizeIntermediateFieldCondition → f.ProjectivizationLiftCondition B) → ∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F δ, f.ProjectivizationLiftCondition B
def NumberFieldLogHeightCondition_15 : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) x,
  f.LiftCondition_2 x → logHeight x ≤ C * f.size
def NumberFieldFinrankCondition_15 : Prop := ∀ d, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (S : Set F) (J : ℝ), 1 ≤ J → (∀ t ∈ S, logHeight₁ t ≤ J) → IntermediateField.adjoin ℚ S = ⊤ → log |(discr F : ℝ)| ≤ C * J
def NumberFieldLiftConditionCondition : Prop := ∀ δ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ)
  (x : Fin (δ ^ j) → Fin 2 → F), FormCondition x → (∀ i, f.LiftCondition_2 (x i)) → heightOneSpectrumValuation_5 x ≤ C * δ ^ j * j * f.size
def choice {δ : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ) (u : Fin k → Fin 2 → F) (s : Fin k → Bool) : Fin k → Fin 2 → F :=
  fun i => if s i then f.lift (u i) else u i
def UnivFilterCondition : Prop := ∀ δ, 2 ≤ δ → ∃ c > (0 : ℝ), ∀ k, 8 * δ ≤ k → ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ),
  f.SizeIntermediateFieldCondition → (finrank ℚ F : ℝ) ≤ c * f.size → ∀ u : Fin k → Fin 2 → F, (∀ i, f.LiftCondition_2 (u i)) →
    (∀ s, FormCondition (choice f u s)) → ∃ s, c * k ^ 4 * f.size ≤ logHeightInProof_3 (choice f u s)
def FilterCondition : Prop := ∀ δ, 1 ≤ δ → ∀ k e, ∃ B, ∀ G : MvPolynomial (Fin k × Fin 2) ℤ, IsWeightedHomogeneousCondition G e →
  ∀ (F : Type) [Field F] [NumberField F] (f : MvPolynomialIsHomogeneousAlgebraic_2 F δ), ¬ f.ProjectivizationLiftCondition B → ∃ u : Fin k → Fin 2 → F,
    (∀ i, f.LiftCondition_2 (u i)) ∧ ∀ s, FormCondition (choice f u s) ∧ aeval (fun p => choice f u s p.1 p.2) G ≠ 0
def NumberFieldFinrankCondition_21 : Prop := ∀ (d : ℕ) (J : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  {t : F | logHeight₁ t ≤ J}.encard ≤ B
def MaxCandidateOrderCondition : Prop := MvPolynomialNumberFieldCondition_2 → NumberFieldLogHeightCondition_12 → NumberFieldFinrankCondition → NumberFieldLogHeightCondition_15 → NumberFieldFinrankCondition_15 → NumberFieldLiftConditionCondition → UnivFilterCondition → FilterCondition →
  NumberFieldFinrankCondition_21 → NumberFieldFinrankCondition_3
def FilterConditionAbcStatementCondition : Prop := MvPolynomialNumberFieldCondition_5 → NumberFieldLogHeightCondition_12 → NumberFieldLiftConditionCondition_2 → NumberFieldLogHeightCondition_15 → NumberFieldLiftConditionCondition → UnivFilterCondition → FilterCondition →
  NumberFieldFinrankCondition_21 → NumberFieldWeierstrassCurveCondition_5
def AbcStatementNumberFieldCondition : Prop := (AbcStatement.PairCondition_3 → MvPolynomialNumberFieldCondition_2) ∧ (AbcStatement.PairCondition_2 → MvPolynomialNumberFieldCondition_5)
def NumberFieldWeierstrassCurveCondition_134 : Prop := ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (B : ℕ),
  (∀ f : MvPolynomialIsHomogeneousAlgebraic_2 F 4, f.ProjectivizationLiftCondition B) → ∀ (E : WeierstrassCurve F) [E.IsElliptic],
    {P : E.toAffine.Point | IsOfFinAddOrder P}.encard ≤ (2 * B : ℕ)
end Arithmetic.NumberFieldProjectivizationCondition
