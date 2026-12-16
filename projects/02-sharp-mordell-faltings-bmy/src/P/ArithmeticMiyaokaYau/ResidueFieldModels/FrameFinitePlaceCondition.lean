import P.ArithmeticMiyaokaYau.ResidueFieldModels.NG
import P.ArithmeticMiyaokaYau.NodalCharts.NumberFieldSmoothCurveCondition3
import P.ArithmeticMiyaokaYau.SlopeInequalities.DimNonunits
import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.Scheme

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

set_option linter.unusedVariables false

section

variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (d : Derivation F K K) {n : ℕ}
  (B : Fin n → Subalgebra O K) (θ : Fin n → K) (ch : ValuationSubring K → Fin n)

def arithmeticEqMvPolynomial : Ideal (∀ i, B i) := Ideal.pi fun i => Ideal.span {c : B i | ∃ b ∈ B i, (c : K) = d b / θ i}

def AlgebraicClosureResidueField [IsDiscreteValuationRing O] (s : ℝ) : Prop := (∀ i, IsHomogeneousPtsSubringGenData O d (B i) (θ i)) ∧
  (∀ W, HermiteCondition O W → (B (ch W) : Set K) ⊆ W) ∧ ∃ (P : Type) (_ : Finite P)
    (ev : P → (∀ i, B i) →+* AlgebraicClosure (ResidueField O)) (m : P → ℕ), IsGaloisResidueFieldConstNData O (arithmeticEqMvPolynomial O d B θ) ev m s ∧
      ∀ h : ∀ i, B i, (∀ p, ev p h = 0) → AevalNormCondition O d B θ ch fun i => h i

end

def NumberFieldSmoothCurveCondition_24 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F)
  (𝒳 : Scheme.{0}) [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] (i : C.X ⟶ 𝒳), O ≠ ⊤ → GeometricallyReduced t →
  CategoryTheory.IsPullback i C.hom t (spec O.subtype) → ∃ e : 𝒳.functionField ≃+* C.field,
    (∀ a : O, e (constants t a) = algebraMap F C.field a) ∧ ∀ d : Derivation F C.field C.field, d ≠ 0 →
      ∀ U θ, IsNodalChart t U θ → ∃ B θ', IsHomogeneousPtsSubringGenData O d B θ' ∧ (B : Set C.field) = e '' specialisesLeLogHeight U ∧
        (∀ y ∈ U, (t.stalkMap y).hom.FormallySmooth → ∃ b ∈ specialisesLeLogHeight U, IsUnitAt y (e.symm (d (e b) / θ'))) ∧
        ∀ b ∈ specialisesLeLogHeight U, D (Base t) _ b = e.symm (d (e b) / θ') • θ

def NumberFieldSmoothCurveCondition_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F) (O : ValuationSubring F)
  [IsDiscreteValuationRing O] (s : ℝ) (d : Derivation F C.field C.field), O ≠ ⊤ → d ≠ 0 → SchemeIsIntegralCondition C O s →
    ∃ (n : ℕ) (B : Fin n → _) (θ : _) (ch : _), AlgebraicClosureResidueField O d B θ ch s

def IsDiscreteValuationRingLinear : Prop := PerfectFieldOrderCondition fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch
  (s : ℝ) (N : ℕ → ℕ), AlgebraicClosureResidueField O d B θ ch s → (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧
    ∀ φ, CoeffEvalCondition d w φ ↔ φ ∈ Submodule.span F (.range e)) → ∃ (ν : ℕ) (m : ℕ → ℕ) (G : ∀ w, Fin (N w) → K), ν ≤ N 2 ∧
    (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ (∀ w ≥ 2, BijectiveOfRealCondition O d B θ w (G w)) ∧
    (∀ j : Fin (N 2), ν ≤ j → AevalNormCondition O d B θ ch fun i => G 2 j / θ i ^ 2) ∧ ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ →
      (∀ i i' l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, (G n₀ i * d (G n₀ i') - G n₀ i' * d (G n₀ i)) * G n₁ l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, j.1 < ν → y j ∈ maximalIdeal O ^ m j.1) ∧
      ∀ (i : Fin (N 2)) l, ∃ y : Fin (N (2 * n₀ + n₁ + 1)) → O, G 2 i * G (2 * n₀ + n₁ - 1) l =
        ∑ j, (y j : F) • G _ j ∧ ∀ j : Fin _, ν ≤ i.1 → j.1 < ν → y j ∈ maximalIdeal O

def FinitePlaceValuationSubringCondition_2 : Prop := FrameDerivationCondition_4 fun {F K₀ K} _ _ _ _ _ _ _ _ X d => ∀ (n' : ℕ) (C : ComputableIrreducibleCondition F K n') (l : FinitePlace F)
  (O : ValuationSubring F) [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ ch (s : ℝ), O ≠ ⊤ → d ≠ 0 →
  2 ≤ genusImpl AlgebraicClosureCarrier K → (∀ a, a ∈ O ↔ l a ≤ 1) → (∀ y, C.RationalPointInProof F y ↔ y ∈ Set.range (algebraMap K₀ K)) →
  AlgebraicClosureResidueField O d B θ ch s → ∃ (ν : ℕ) (m : ℕ → ℕ), ν ≤ dim (genusImpl AlgebraicClosureCarrier K) 2 ∧ (∀ i, 0 < m i) ∧
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧ OddAbsoluteValueCondition C X (genusImpl AlgebraicClosureCarrier K) l ν m

def FrameFinitePlaceCondition : Prop := ConeFintypeDecEqLabelData.NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genusImpl AlgebraicClosureCarrier K → (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → P.RationalPointInProof F X.x →
    SchemeIsIntegralCondition C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genusImpl AlgebraicClosureCarrier K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        OddAbsoluteValueCondition P X (genusImpl AlgebraicClosureCarrier K) l ν m

end Arithmetic.Parshin.Scheme
