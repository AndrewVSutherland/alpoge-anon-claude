import P.SerreUniformityBounds.TorsionPointValuations.CorollariesCondition
import P.FaltingsHeightBounds.GaussValuationExtensions.IntermediateFieldAlgebraicClosure
import P.FaltingsHeightBounds.SemiabelianReduction.GroupScheme

noncomputable section
namespace Arithmetic.AbelianHeights.Semiabelian
open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory NumberField IsDedekindDomain MeasureTheory Module
open WeierstrassCurve KaehlerDifferential
open scoped ENNReal NNReal

def NumberFieldMvPolynomialCondition_9 {F : Type} [CommRing F] (t : ℕ) (x y : F) : Prop := y ^ 2 + x * y = x ^ 3 + 4 * t * x ^ 2 + t * x

def OpensFunctionFieldCondition (K : Type) {F : Type} [Field K] [Field F] [Algebra K F] {g : ℕ} (t : ℕ) (x y : Fin g → F) : Prop :=
  (∀ i, NumberFieldMvPolynomialCondition_9 t (x i) (y i)) ∧ IntermediateField.adjoin K (Set.range x ∪ Set.range y) = ⊤

def pairwiseEqInjOn (t : ℕ) : ℝ≥0∞ := ∫⁻ z : ℂ, (‖z * (4 * z + 1) * (z + 4 * t)‖₊ : ℝ≥0∞)⁻¹

def ENNRealOfRealCondition_4 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → pairwiseEqInjOn t ≤ ENNReal.ofReal (C * t ^ (ε - 1))

def CharZeroAlgebraicIndependent_14 : Prop := ∀ (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] (g t : ℕ) (x y b : Fin g → F),
  OpensFunctionFieldCondition K t x y → AlgebraicIndependent K b → ∃ m : TopFormModel K F g, (∀ i, (m.coord i : F) = x i) ∧
    (m.coeff : F) = ∏ i, (2 * y i + x i)⁻¹ ∧ ∀ s, 0 < m.eNNReal s ∧ m.eNNReal s ≤ (2 * pairwiseEqInjOn t) ^ g

def ValuationSubringCondition_19 : Prop := ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (O : ValuationSubring F) (t : ℕ)
  (x y : F), NumberFieldMvPolynomialCondition_9 t x y → ∃ a ∈ O, ∃ u : Fˣ, (2 * y + x)⁻¹ • D K F x = a • (u : F)⁻¹ • D K F u

def NumberFieldTopFormModelCondition_22 : Prop := ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (g : ℕ)
  (m : TopFormModel K F g) (V : ℝ), 0 < V → (∀ s, m.eNNReal s ≤ ENNReal.ofReal V) →
    (∀ O : ValuationSubring F, InLogLattice O 1 (m.algebraMapCoeff K F)) →
      ((finrank ℚ K * (-Real.log V / 2) : ℝ) : EReal) ≤ m.eReal

def NumberFieldHeightOneSpectrum_95 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
  ∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, (n : 𝓞 K) ∉ w.asIdeal) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def ValuationWeierstrassCurveCondition_2 : Prop := ∀ (F : Type) [Field F] [DecidableEq F] (v : Valuation F ℝ≥0) (W : WeierstrassCurve ℤ)
  (n : ℕ) (x y x' y' : F) (h : (W.baseChange F).toAffine.Nonsingular x y)
  (h' : (W.baseChange F).toAffine.Nonsingular x' y'), v (W.Δ : ℤ) = 1 → v n = 1 → n • Affine.Point.some x y h = 0 →
    (v x ≤ 1 ∧ v y ≤ 1) ∧ (n • Affine.Point.some x' y' h' = 0 → v (x' - x) < 1 → v (y' - y) < 1 → x' = x ∧ y' = y)

def SchemeIsIntegralCondition_7 : Prop := ∀ (X : Scheme.{0}) [IsIntegral X] (E : Type) [Field E] (i : E →+* X.functionField)
  (P : Spec (.of E) ⟶ X), Spec.map (CommRingCat.ofHom i) ≫ P = X.fromSpecStalk (genericPoint X) → Function.Surjective i

def AddSubgroupIntermediateField : Prop := ∀ (K : Type) [Field K] (A B C : AbelianVariety K) (p : C.toOver ⟶ A.toOver)
  (q : C.toOver ⟶ B.toOver), IsIso (lift p q) → ∃ (i : A.functionField →ₐ[K] C.functionField)
    (j : B.functionField →ₐ[K] C.functionField), IntermediateField.adjoin K (Set.range i ∪ Set.range j) = ⊤

def IntermediateFieldAlgebraicClosure_32 : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (t g : ℕ), 0 < t →
  ∃ (A : AbelianVariety K) (x y : Fin A.dim → A.functionField), A.dim = g ∧ OpensFunctionFieldCondition K t x y ∧
    ∀ w : HeightOneSpectrum (𝓞 K), ((t * (16 * t - 1) : ℕ) : 𝓞 K) ∉ w.asIdeal → A.AlgebraicClosureIsInertiaAtCondition w

def CorollariesDualCondition : Prop := Corollaries.WeierstrassCurveToAffineCondition_2 → ValuationWeierstrassCurveCondition_2
def FilterConditionCondition_6 : Prop := SchemeIsIntegralCondition_7 → AddSubgroupIntermediateField
def DualCondition_6 : Prop := ∀ C, Dual.EventuallyFunctionFieldCondition_2 C → Dual.AllVarietiesOccurInFamilies → Dual.IntermediateFieldAlgebraicClosure_14 →
  ENNRealOfRealCondition_4 → CharZeroAlgebraicIndependent_14 → ValuationSubringCondition_19 → NumberFieldTopFormModelCondition_22 → NumberFieldHeightOneSpectrum_95 → IntermediateFieldAlgebraicClosure_32 → SlopeSharp

end Arithmetic.AbelianHeights.Semiabelian
