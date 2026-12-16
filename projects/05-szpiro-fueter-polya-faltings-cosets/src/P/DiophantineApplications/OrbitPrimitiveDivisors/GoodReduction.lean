module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.CastRingHomSeparableCondition

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module MvPolynomial AbcStatement

def formInProof_5 {K : Type} [Field K] (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

structure FormMvPolynomialHomogeneousFormData (F : Type) [Field F] (d : ℕ) where
  form : Fin 2 → MvPolynomial (Fin 2) F
  homogeneous : ∀ e, (form e).IsHomogeneous d
  hXEqZero : ∀ x : Fin 2 → AlgebraicClosure F, (∀ e, aeval x (form e) = 0) → x = 0

namespace FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

def apply (x : Fin 2 → F) : Fin 2 → F := fun e => eval x (f.form e)

def algebraicClosureInProof_5 (x : Fin 2 → AlgebraicClosure F) : Fin 2 → AlgebraicClosure F :=
  fun e => aeval x (f.form e)

def existsSubmoduleAnalyticAt (α : Fin 2 → F) (n : ℕ) : Fin 2 → F := f.apply^[n] α

def FormCondition_3 (α : Fin 2 → F) : Prop :=
  ∃ i j : ℕ, i < j ∧ formInProof_5 (f.existsSubmoduleAnalyticAt α i) (f.existsSubmoduleAnalyticAt α j) = 0

def AlgebraicClosureAlgebraicClosure (β : F) : Prop :=
  ∃ γ : Fin 2 → AlgebraicClosure F, γ ≠ 0 ∧
    (f.algebraicClosureInProof_5^[2] γ) 0 = algebraMap F _ β * (f.algebraicClosureInProof_5^[2] γ) 1 ∧ γ 0 ≠ algebraMap F _ β * γ 1

def mvPolynomialInProof_90 (φ : FormMvPolynomialHomogeneousFormData F d) : ℕ → Fin 2 → MvPolynomial (Fin 2) F
  | 0 => X
  | i + 1 => fun e => bind₁ (mvPolynomialInProof_90 φ i) (φ.form e)

def mvPolynomialInProof_110 (β : F) (i : ℕ) : MvPolynomial (Fin 2) F :=
  f.mvPolynomialInProof_90 i 0 - MvPolynomial.C β * f.mvPolynomialInProof_90 i 1

def AevalMvPolynomialCondition_2 (β : F) (i : ℕ) (γ : Fin 2 → AlgebraicClosure F) : Prop :=
  aeval γ (f.mvPolynomialInProof_110 β i) = 0 ∧ ∃ k, aeval γ (pderiv k (f.mvPolynomialInProof_110 β i)) ≠ 0

def ProjectivizationAlgebraicClosure (β : F) : Prop :=
  {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
    ∃ i, f.AevalMvPolynomialCondition_2 β i P.rep}.Infinite

variable [NumberField F]

def SupportedCondition (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  v.valuation F (x 0 - β * x 1) < v.valuation F (x 1)

def SupportedConditionValuationCondition (v : HeightOneSpectrum (𝓞 F)) (β : F) (x : Fin 2 → F) : Prop :=
  SupportedCondition v β x ∧ ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (x 0 / x 1 - β)

def SupportedConditionCondition (α : Fin 2 → F) (β : F) (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  SupportedCondition v β (f.existsSubmoduleAnalyticAt α n) ∧
    ∀ m < n, (f.existsSubmoduleAnalyticAt α m) 0 ≠ β * (f.existsSubmoduleAnalyticAt α m) 1 → ¬ SupportedCondition v β (f.existsSubmoduleAnalyticAt α m)

end FormMvPolynomialHomogeneousFormData

def FormConditionCondition_3 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.FormCondition_3 α →
    f.AlgebraicClosureAlgebraicClosure β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v, f.SupportedConditionCondition α β n v

def FormConditionCondition_4 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F) (β : F), 2 ≤ d → α ≠ 0 → ¬ f.FormCondition_3 α →
    f.ProjectivizationAlgebraicClosure β → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ v,
      f.SupportedConditionCondition α β n v ∧ FormMvPolynomialHomogeneousFormData.SupportedConditionValuationCondition v β (f.existsSubmoduleAnalyticAt α n)

def PolynomialNatDegreeCondition_21 : Prop :=
  ∀ (f : Polynomial ℤ) (α : ℤ), 2 ≤ f.natDegree →
    (∀ c : ℤ, f ≠ Polynomial.C c * Polynomial.X ^ f.natDegree) →
    (Set.range fun n : ℕ => (fun t => f.eval t)^[n] α).Infinite →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ (fun t => f.eval t)^[n] α ∧
      ∀ m < n, (fun t => f.eval t)^[m] α ≠ 0 → ¬ (p : ℤ) ∣ (fun t => f.eval t)^[m] α

def NumberFieldSeparableCondition_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], SeparableCondition_3 F → FormConditionCondition_3 F

def NumberFieldSeparableCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], SeparableCondition_3 F → FormConditionCondition_4 F

def SeparableConditionCondition_10 : Prop := SeparableCondition_3 ℚ → PolynomialNatDegreeCondition_21

namespace FormMvPolynomialHomogeneousFormData

variable {F : Type} [Field F] {d : ℕ} (f : FormMvPolynomialHomogeneousFormData F d)

def pNeTotalDegree (G : MvPolynomial (Fin 2) F) : Polynomial F := aeval ![Polynomial.X, 1] G

def natDegreeLtDerivative (x : Fin 2 → F) : F := x 0 / x 1

def MonicSeparableCondition (β : F) (i : ℕ) (g : Polynomial F) : Prop :=
  g.Monic ∧ g.Separable ∧ g ∣ pNeTotalDegree (f.mvPolynomialInProof_110 β i) ∧
    (∀ s < i, IsCoprime g (pNeTotalDegree (f.mvPolynomialInProof_110 β s))) ∧
    ∀ k : ℕ, (f.apply^[k] ![β, 1]) 1 ≠ 0 → g.eval (natDegreeLtDerivative (f.apply^[k] ![β, 1])) ≠ 0

variable [NumberField F]

def heightLogHeight_5 (x : Fin 2 → F) : ℝ := Height.logHeight x / finrank ℚ F

def ValuationMaxCondition_2 (v : HeightOneSpectrum (𝓞 F)) (x y : Fin 2 → F) : Prop :=
  v.valuation F (formInProof_5 x y) <
    max (v.valuation F (x 0)) (v.valuation F (x 1)) *
      max (v.valuation F (y 0)) (v.valuation F (y 1))

def corollariesInProof_5 (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightOneSpectrumValuation_14 (g : Polynomial F) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≤ 1 ∧ v.valuation F (g.eval x) < 1 ∧
      ∀ y : F, v.valuation F y < 1 → v.valuation F y ≤ v.valuation F (g.eval x)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def heightOneSpectrumValuation_25 (α : Fin 2 → F) (β : F) (i : ℕ) (g : Polynomial F) (n : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (natDegreeLtDerivative (f.existsSubmoduleAnalyticAt α (n - i))) ≤ 1 ∧
      v.valuation F (g.eval (natDegreeLtDerivative (f.existsSubmoduleAnalyticAt α (n - i)))) < 1 ∧
      ∃ m < n, (f.existsSubmoduleAnalyticAt α m) 0 ≠ β * (f.existsSubmoduleAnalyticAt α m) 1 ∧ SupportedCondition v β (f.existsSubmoduleAnalyticAt α m)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end FormMvPolynomialHomogeneousFormData

open FormMvPolynomialHomogeneousFormData

def EvalMvPolynomialCondition_3 : Prop :=
  ∀ (F : Type) [Field F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (i : ℕ) (x : Fin 2 → F),
    f.apply^[i] x = fun e => eval x (f.mvPolynomialInProof_90 i e)

def NumberFieldCondition_44 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : Fin 2 → F), x 1 ≠ 0 → ht (natDegreeLtDerivative x) = heightLogHeight_5 x

def NumberFieldCondition_59 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d), ∃ C : ℝ,
    ∀ x : Fin 2 → F, x ≠ 0 → |heightLogHeight_5 (f.apply x) - d * heightLogHeight_5 x| ≤ C

def NumberFieldProjectivizationCondition_9 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ),
    {P : Projectivization F (Fin 2 → F) | heightLogHeight_5 P.rep ≤ B}.Finite

def NumberFieldCondition_47 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d), 2 ≤ d → ∃ C : ℝ,
    ∀ y : Fin 2 → F, y ≠ 0 → ∀ n : ℕ, heightLogHeight_5 (f.apply^[n] y) ≤ (d : ℝ) ^ n * (heightLogHeight_5 y + C)

def NumberFieldCondition_50 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F),
    2 ≤ d → α ≠ 0 → ¬ f.FormCondition_3 α → ∃ c C : ℝ, 0 < c ∧ ∃ n₁ : ℕ, ∀ n ≥ n₁,
      c * (d : ℝ) ^ n ≤ heightLogHeight_5 (f.existsSubmoduleAnalyticAt α n) ∧ heightLogHeight_5 (f.existsSubmoduleAnalyticAt α n) ≤ C * (d : ℝ) ^ n

def FormCondition_6 : Prop := NumberFieldCondition_59 → NumberFieldCondition_47

def FormCondition_5 : Prop := NumberFieldCondition_59 → NumberFieldProjectivizationCondition_9 → NumberFieldCondition_50

def GoodReductionImpl : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F),
    ∃ S : Finset (HeightOneSpectrum (𝓞 F)), ∀ v ∉ S, ∀ x y : Fin 2 → F, x ≠ 0 → y ≠ 0 →
      (ValuationMaxCondition_2 v x y → ValuationMaxCondition_2 v (f.apply x) (f.apply y)) ∧ (SupportedCondition v β x ↔ ValuationMaxCondition_2 v x ![β, 1])

def RootParFinrankBoundJacData : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F), 2 ≤ d →
    f.AlgebraicClosureAlgebraicClosure β → ∀ D : ℕ, ∃ (i : ℕ) (g : Polynomial F),
      D ≤ g.natDegree ∧ f.MonicSeparableCondition β i g

def NumberFieldPolynomialCondition_32 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (β : F), 2 ≤ d →
    f.ProjectivizationAlgebraicClosure β → ∀ D : ℕ, ∃ (i : ℕ) (g h : Polynomial F),
      D ≤ g.natDegree ∧ f.MonicSeparableCondition β i g ∧ pNeTotalDegree (f.mvPolynomialInProof_110 β i) = g * h ∧ IsCoprime g h

def PolynomialSeparableCondition_2 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 3) * ht x ≤ corollariesInProof_5 g x + C

def PolynomialSeparableCondition_3 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ g : Polynomial F, g.Separable → ∃ C : ℝ, ∀ x : F, g.eval x ≠ 0 →
    ((g.natDegree : ℝ) - 6) * ht x ≤ heightOneSpectrumValuation_14 g x + C

def NumberFieldSeparableCondition_6 : Prop := ∀ (F : Type) [Field F] [NumberField F], SeparableCondition_3 F → PolynomialSeparableCondition_2 F

def NumberFieldCondition_63 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], PolynomialSeparableCondition_2 F → PolynomialSeparableCondition_3 F

def NumberFieldPolynomialCondition_31 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (f : FormMvPolynomialHomogeneousFormData F d) (α : Fin 2 → F) (β : F)
    (i : ℕ) (g : Polynomial F), 2 ≤ d → α ≠ 0 → ¬ f.FormCondition_3 α → f.MonicSeparableCondition β i g →
    ∃ C : ℝ, ∀ n ≥ i, f.heightOneSpectrumValuation_25 α β i g n ≤ C * (n + 1) * (d : ℝ) ^ ((n : ℝ) / 2)

def GoodReductionCondition : Prop :=
  EvalMvPolynomialCondition_3 → NumberFieldCondition_44 → NumberFieldCondition_50 → GoodReductionImpl → RootParFinrankBoundJacData → NumberFieldPolynomialCondition_31 → NumberFieldSeparableCondition_6 →
    NumberFieldSeparableCondition_2

def FormCondition_7 : Prop :=
  EvalMvPolynomialCondition_3 → NumberFieldCondition_44 → NumberFieldCondition_50 → NumberFieldPolynomialCondition_32 → NumberFieldPolynomialCondition_31 → NumberFieldSeparableCondition_6 →
    NumberFieldCondition_63 → NumberFieldSeparableCondition_4

def FormCondition_4 : Prop := FormConditionCondition_3 ℚ → PolynomialNatDegreeCondition_21

end Corollaries
