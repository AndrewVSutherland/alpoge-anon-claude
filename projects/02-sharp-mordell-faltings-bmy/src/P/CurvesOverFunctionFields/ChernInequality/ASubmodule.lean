import P.CurvesOverFunctionFields.ChernInequality.ModelConditionCondition

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

def ForAllDataInProof (p : ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N],
    NumberFieldLogHeightCondition K W N → Prop) : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N]
  [Module ℚ N] (Z : NumberFieldLogHeightCondition K W N), Z.ModelCondition → p K W N Z

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] (Z : NumberFieldLogHeightCondition K W N)

def ringHomEqSupport (s : ℝ) (A A' : Submodule K W) : ℝ := Z.B Z.H (Z.c A' - Z.c A) + s * Z.B Z.f (Z.c A' - Z.c A)

noncomputable def metricStrictBound (A A' : Submodule K W) : ℝ :=
  finrankLeMinpoly A A' * (Z.ch A' - Z.ch A) - Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)

def q (D : N) : ℝ := Z.B Z.H D ^ 2 - Z.B Z.H Z.H * Z.B D D

def CardCarrier : Prop := ForAllDataInProof fun _ _ N _ _ _ _ _ Z => 0 < Z.B Z.f Z.H ∧
  (∀ s : ℝ, 0 ≤ s → ∀ D, (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2) ∧
  (∀ P D, 0 < Z.B P P → 0 < Z.B Z.f P → 0 < Z.B D D → 0 ≤ Z.B P D → 0 < Z.B Z.f D) ∧
  ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ), (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2

def FilterSubmoduleCondition : Prop := ForAllDataInProof fun _ _ _ _ _ _ _ _ Z => ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ s δ : ℝ, 0 ≤ s → 0 ≤ δ → ∀ A A', A ≤ A' →
  finrankLeMinpoly A A' ≤ r → (∀ A'', A ≤ A'' → A'' ≤ A' → finrankLeMinpoly A A' * ringHomEqSupport Z s A A'' ≤ finrankLeMinpoly A A'' * ringHomEqSupport Z s A A' + δ) →
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * metricStrictBound Z A A' ≤ C * δ ^ 2

def ForAllDataSubmoduleCondition : Prop := ForAllDataInProof fun _ _ _ _ _ _ _ _ Z => ∀ A, A ≠ ⊤ → ∀ η : ℝ, 0 < η → ∃ (A₁ : Submodule _ _) (μ : ℝ), A < A₁ ∧
  ringHomEqSupport Z 0 A A₁ = μ * finrankLeMinpoly A A₁ ∧ -η ≤ μ ∧ (∀ A'', A ≤ A'' → ringHomEqSupport Z 0 A A'' ≤ (μ + η) * finrankLeMinpoly A A'') ∧
  (∀ A'', A₁ ≤ A'' → ringHomEqSupport Z 0 A₁ A'' ≤ (μ + η) * finrankLeMinpoly A₁ A'') ∧ Z.B Z.H Z.H * metricStrictBound Z A A₁ ≤ η

def SubgroupEquivBoxPminData : Prop := ForAllDataInProof fun _ _ _ _ _ _ _ _ Z => ∀ (A : Submodule _ _) (a : ℝ),
  (∀ A'', A ≤ A'' → ringHomEqSupport Z 0 A A'' ≤ a * finrankLeMinpoly A A'') → Z.B Z.H Z.H * (Z.ch ⊤ - Z.ch A) ≤ a * ringHomEqSupport Z 0 A ⊤

def UnivFilterCondition : Prop := ForAllDataInProof fun K W _ _ _ _ _ _ Z => ∀ (Q : Submodule K W) (a : ℝ), finrank K Q = 2 → ∃ C : ℝ, 0 < C ∧
  ∀ X, 0 ≤ Z.B X X → |Z.B Z.H X| ≤ a → ∀ m : ℕ, 0 < m → ∀ l : Fin m → Submodule K W,
    (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) → ∀ E, E = (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q + X → Z.EffectiveFormImpl E →
      -C ≤ Z.B E E ∧ Z.B Z.H E ≤ C

def ComputableIrreducibleCondition : Prop := ForAllDataInProof fun K W _ _ _ _ _ _ Z => ∀ Q : Submodule K W, finrank K Q = 2 → 0 < Z.B (Z.c Q) (Z.c Q) →
  0 ≤ Z.B Z.H (Z.c Q) → 3 * Z.ch Q ≤ Z.B (Z.c Q) (Z.c Q)

def CardCarrierCondition_2 : Prop := CardCarrier
def CardCarrierCondition_4 : Prop := CardCarrier → FilterSubmoduleCondition
def AppendCondition : Prop := FilterSubmoduleCondition → ForAllDataSubmoduleCondition
def CardCarrierCondition : Prop := CardCarrier → ForAllDataSubmoduleCondition → SubgroupEquivBoxPminData
def CardConditionDistConditionCondition : Prop := CardCarrier → UnivFilterCondition
def CardCarrierCondition_3 : Prop := CardCarrier → UnivFilterCondition → ComputableIrreducibleCondition
def ArithmeticAllDegreesFormCondition_14 : Prop := CardCarrier → ForAllDataSubmoduleCondition → SubgroupEquivBoxPminData → ComputableIrreducibleCondition → ModelConditionCondition_5

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
