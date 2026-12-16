import P.CurvesOverFunctionFields.ChernInequality.CutOutInWeight

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def ProjectiveVarietiesCondition_2 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (S : Finset Y),
  SubmoduleSpanCondition_2 (fun b : FieldPointAbsoluteValueStrictData L t => expLen b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
  ∀ (b : FieldPointAbsoluteValueStrictData L t), ∀ φ ∈ Submodule.span Ω (S : Set Y), ∀ r, expLen b.1 (S : Set Y) φ ≤ r ↔
    ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ r) ∧ φ = ∑ s ∈ S, c s • s

def SubTranscendentalCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (f : Y →ₗ[Ω] Y) (S : Finset Y), SubmoduleSpanCondition_2 ν U → ∃ (ν' : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U' : Submodule Ω Y),
    SubmoduleSpanCondition_2 ν' U' ∧ (∀ φ ∈ U, f φ ∈ U' ∧ ∀ b, ν' b (f φ) ≤ ν b φ) ∧ ValuationConditionConjCondition ν' U' (S : Set Y) ∧
    ∀ b, ∀ ψ ∈ U', ν' b ψ ≤ 1 → ∃ φ ∈ U, ν b φ ≤ 1 ∧ ∃ c : Y → Ω, (∀ s ∈ S, b.1 (c s) ≤ 1) ∧ ψ = f φ + ∑ s ∈ S, c s • s

def NumberFieldFinitePlaceSetupData : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (J : Type) [Fintype J] (l : J → FieldPointAbsoluteValueStrictData L t → ℝ≥0), (∀ j, CardNatAbsCondition (l j)) →
  SubmoduleSpanCondition_2 (wittVector_3 l) (⊤ : Submodule Ω (J → Ω)) ∧ integralIdentity_2 (wittVector_3 l) (⊤ : Submodule Ω (J → Ω)) = -∑ j, eNNRealLeBall fun b => logLeNatAbs (l j b)

def SubmoduleFinrankCondition_7 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0)
  (U : Submodule Ω Y) (u : Y →ₗ[Ω] Y), SubmoduleSpanCondition_2 ν U → ∃ (measureInProof_22 ν₂ : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U₀ U₂ : Submodule Ω Y),
    SubmoduleSpanCondition_2 measureInProof_22 U₀ ∧ SubmoduleSpanCondition_2 ν₂ U₂ ∧ finrank Ω U₀ + finrank Ω U₂ = 2 * finrank Ω U ∧
    integralIdentity_2 measureInProof_22 U₀ + integralIdentity_2 ν₂ U₂ = 2 * integralIdentity_2 ν U ∧
    (∀ b, ∀ φ ∈ U₀, measureInProof_22 b φ ≤ 1 → φ ∈ U ∧ ν b φ ≤ 1 ∧ u φ ∈ U ∧ ν b (u φ) ≤ 1) ∧
    ∀ b, ∀ φ ∈ U₂, ν₂ b φ ≤ 1 → ∃ ψ ∈ U, ∃ χ ∈ U, ν b ψ ≤ 1 ∧ ν b χ ≤ 1 ∧ φ = ψ + u χ

def LinearOrderSubmoduleCondition : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (Y Y' ι : Type) [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] [Fintype ι] [LinearOrder ι] (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U : Submodule Ω Y) (p : ι → Y →ₗ[Ω] Y'),
  SubmoduleSpanCondition_2 ν U → (∀ φ ∈ U, (∀ i, p i φ = 0) → φ = 0) → ∃ (ν' : ι → FieldPointAbsoluteValueStrictData L t → Y' → ℝ≥0) (U' : ι → Submodule Ω Y'),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ integralIdentity_2 ν U = ∑ i, integralIdentity_2 (ν' i) (U' i) ∧ ∀ i, SubmoduleSpanCondition_2 (ν' i) (U' i) ∧
    (∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ∀ b, ∀ a ∈ U' i, ∃ φ ∈ U, (∀ j, i < j → p j φ = 0) ∧ p i φ = a ∧ ν b φ = ν' i b a

def ArithmeticConditionCondition_66 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ φ : FieldPointAbsoluteValueStrictData L t → ℝ, SubmoduleColIdentityCondition φ → 0 < eNNRealLeBall φ →
  ∃ a : Ω, a ≠ 0 ∧ ∀ b, 0 ≤ logLeNatAbs (b.1 a) + φ b

def ValuationSubringAlgebraMapCondition_14 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ V : ValuationSubring Ω, (∀ c : L, algebraMap L Ω c ∈ V) →
  ∃ b : FieldPointAbsoluteValueStrictData L t, ∀ a, b.1 a ≤ 1 → a ∈ V

def MvPolynomialTotalDegreeCondition_8 : Prop := ArithmeticCondition_49 fun L Ω _ _ _ t => ∀ (ι : Type) [Fintype ι],
  (∀ Q : Finset (ι → L), 0 ∉ Q → ∃ l : ι → L, ∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
  (∀ (Y : Type) [AddCommGroup Y] [Module Ω Y] (a : ι → Y), a ≠ 0 → ∃ z : ι → L, z ≠ 0 ∧ ∀ l : ι → L, l ⬝ᵥ z ≠ 0 →
    ∑ i, algebraMap L Ω (l i) • a i ≠ 0) ∧ ∀ (a : ι → Ω) (l₀ : ι → L), ∑ i, algebraMap L Ω (l₀ i) * a i ≠ 0 →
    CharZeroIsHomogeneousCondition (fun b : FieldPointAbsoluteValueStrictData L t => b.1 (∑ i, algebraMap L Ω (l₀ i) * a i) = Finset.univ.sup fun i => b.1 (a i)) ∧
    ∃ Q : Finset (ι → L), 0 ∉ Q ∧ ∀ l₁ : ι → L, (∀ z ∈ Q, l₁ ⬝ᵥ z ≠ 0) → ∀ p : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p →
      {c : L | ∃ b, ¬p b ∧
        b.1 (∑ i, algebraMap L Ω (l₀ i + c * l₁ i) * a i) ≠ Finset.univ.sup fun i => b.1 (a i)}.Finite

def ValuationSubringSubmoduleCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ t _ => ∀ (Y : Type) [AddCommGroup Y] [Module Ω Y]
  (Λ : ValuationSubring K → Set Y) (ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0) (U : Submodule Ω Y), ValuationBoundUltrafilterCarrier Λ ν U → 0 < integralIdentity_2 ν U →
    ∃ φ : Y, φ ≠ 0 ∧ ∀ V, Over L Ω V → φ ∈ Λ V

def AddSubmonoidEvalCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ x => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K]
  [IsScalarTower Ω F K] (y : F), algebraMap F K y = x → ∀ T : Finset F, rootsInProof T → ∃ (l : List F) (R : Finset F),
    AlgebraMapCondition_6 Ω l ∧ rootsInProof R ∧ ReadCondition L Ω (sumInProof_7 K l) (isAlgClosedIsLocalRing K T + isAlgClosedIsLocalRing K R)

def ArithmeticCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ D : IsPrimeTrdegCondition K, submoduleInProof_43 L Ω K D

def Sub : Prop := ArithmeticCondition_27 fun _ _ K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W), ∃ (G' : Finset W) (S : Finset K), rootsInProof S ∧ ∀ V γ w,
    w ∈ zModIff V γ (G' : Set W) ↔ w ∈ A ∧ w ∈ zModIff V (γ * logHeightLeFinrank_2 (isAlgClosedIsLocalRing K S) V) (G : Set W)

def SubmoduleSpanCondition_35 : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W) (A : Submodule K W) (w : W),
  (Submodule.span K (G : Set W) = ⊤ → w ∉ A → ∃ M, MatrixTranslateIsSymmPhaseCases L Ω G A w M) ∧ 
    ∀ M w' M', MatrixTranslateIsSymmPhaseCases L Ω G A w M → MatrixTranslateIsSymmPhaseCases L Ω G A w' M' → A ⊔ K ∙ w = A ⊔ K ∙ w' → ProjectiveVarietiesCondition_3 L Ω M M'

def MonomialOrderBasisCondition_2 (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (p : ∀ (W σ : Type)
    [AddCommGroup W] [Module K W] [Fintype σ], monomialOrder σ → Finset W → Basis σ K W → (σ → IsPrimeTrdegCondition K) → Prop) : Prop :=
  ∀ (W σ : Type) [AddCommGroup W] [Module K W] [Fintype σ] (o : monomialOrder σ) (G : Finset W) (e : Basis σ K W)
    (M : σ → IsPrimeTrdegCondition K), MvPolynomialReflMoveIntegerCases L Ω o G e M → p W σ o G e M

def FramesImpl : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => MonomialOrderBasisCondition_2 L Ω K fun W σ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∃ w : σ → W, (∀ i, w i ∈ zModIff V 1 (G : Set W) ∧ (∀ j, FinsuppSingleCondition o i j → e.repr (w i) j = 0) ∧
    V.valuation (e.repr (w i) i) = logHeightLeFinrank_2 (M i) V) ∧ ∀ g ∈ zModIff V 1 (G : Set W), ∃ c : σ → K, (∀ i, c i ∈ V) ∧
      g = ∑ i, c i • w i

def BelowFinsuppCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => MonomialOrderBasisCondition_2 L Ω K fun _ _ _ _ _ o G e M => ∀ V,
  Over L Ω V → ∀ m D φ, SubmoduleFinrankBoundCondition_2 G e m D V φ → ∀ α, (∀ β, α ≺[o] β → φ.coeff β = 0) →
    V.valuation (φ.coeff α) ≤ logHeightLeFinrank_2 (mono M α + D) V

def ImpCongrRightData : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => MonomialOrderBasisCondition_2 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  MvPolynomialReflMoveIntegerCases L Ω o' G e M' → ReadCondition L Ω (∑ i, M i) (∑ i, M' i)

def CardCondition_30 : Prop := ∀ (σ : Type) [Fintype σ] (m : ℕ) (I : Finset (σ →₀ ℕ)), (∀ α, α ∈ I ↔ ∑ i, α i = m) →
  ∀ (b : σ → σ → ℝ) (ρ : ℝ), ρ = Fintype.card σ → ρ * (ρ + 1) * ∑ α ∈ I, ∑ i, ∑ j, α i * α j * b i j =
    I.card * (m * (m + ρ) * ∑ i, b i i + m * (m - 1) * ∑ i, ∑ j, b i j)

def BasisOverCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  [Module.Finite K W] (G : Finset W), ∃ R : IsPrimeTrdegCondition K, ∀ (σ : Type) [Fintype σ] (e : Basis σ K W) m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → SubmoduleFinrankBoundCondition_2 G e m D V φ) → EffectiveFormImpl L Ω (D + (m : ℚ) • R)

def MonomialOrderBasisCondition : Prop := ArithmeticCondition_27 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W]
  (o : monomialOrder (Fin 2)) (G : Finset W) (e : Basis (Fin 2) K W) M, MvPolynomialReflMoveIntegerCases L Ω o G e M → ∀ m D φ, φ ≠ 0 →
    (∀ V, Over L Ω V → SubmoduleFinrankBoundCondition_2 G e m D V φ) → ∃ (w : Fin m → W) (N : Fin m → IsPrimeTrdegCondition K),
      (∀ i, MatrixTranslateIsSymmPhaseCases L Ω G ⊥ (w i) (N i)) ∧ EffectiveFormImpl L Ω (∑ i, N i + D)

def FiniteDimensionalSubalgebraCondition : Prop := ∀ ρ : ℕ, (∃ o : monomialOrder (Fin ρ), ∀ i j, FinsuppSingleCondition o i j ↔ i < j) ∧
  ∃ o : monomialOrder (Fin ρ), ∀ i j, FinsuppSingleCondition o i j ↔ j < i

def UniformlyEncardCondition : Prop := ArithmeticCondition_27 fun _ Ω K _ _ _ _ _ _ x => ∀ S : Finset K, ∃ F : IntermediateField Ω K,
  IrreducibleSubmoduleCondition Ω F ∧ x ∈ F ∧ ∀ s ∈ S, s ∈ F

def FinrankConditionCutOutInWeight : Prop := Base → NumberFieldFinitePlaceSetupData → ProjectiveVarietiesCondition_2
def FamIndepCondition_2 : Prop := Base → ProjectiveVarietiesCondition_2 → SubTranscendentalCondition
def ArithmeticValuationCondition_2 : Prop := Base → NumberFieldFinitePlaceSetupData
def BaseSubCondition_2 : Prop := Base → SubmoduleFinrankCondition_7
def BaseSubCondition_3 : Prop := Base → LinearOrderSubmoduleCondition
def BaseSubCondition : Prop := Base → ArithmeticConditionCondition_66
def BaseSubCondition_5 : Prop := Base → ValuationSubringAlgebraMapCondition_14
def ValuationConditionCondition_2 : Prop := Base → MvPolynomialTotalDegreeCondition_8
def BaseSubCondition_4 : Prop := Base → ArithmeticConditionCondition_66 → ValuationSubringAlgebraMapCondition_14 → ValuationSubringSubmoduleCondition
def SubFramesCondition : Prop := AddSubmonoidEvalCondition
def ArithmeticConditionCondition_4 : Prop := ArithmeticCondition
def ArithmeticAllDegreesFormCondition_2 : Prop := Sub
def SubFramesCondition_2 : Prop := Sub → SubmoduleSpanCondition_35
def TowerConditionTowerCondition : Prop := FramesImpl
def ArithmeticCondition_124 : Prop := FramesImpl → BelowFinsuppCondition
def MatrixFderivPositivityCondition : Prop := FramesImpl → ImpCongrRightData
def CardConditionFramesCondition : Prop := CardCondition_30
def FramesBaseCondition : Prop := BasisOverCondition
def GroundAvoidsCentersCondition_3 : Prop := SubmoduleSpanCondition_35 → FramesImpl → MonomialOrderBasisCondition
def CardConditionSchemeSettingCondition : Prop := FiniteDimensionalSubalgebraCondition
def ArithmeticAbelianHeightsCondition_5 : Prop := Base → UniformlyEncardCondition

end Arithmetic.Parshin.LatticeChernInequality
