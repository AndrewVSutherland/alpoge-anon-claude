import P.PointedCurveHeights.CurvesDiscsAndForms.DivisorReduction
import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
open CoversAndRothBounds
open GenusImpl.NormalForms (TopIntSmulSubData)

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : Subalgebra F F⸨X⸩}

def AlgebraMapSubmoduleCondition {A' : Subalgebra L L⸨X⸩} (j : A →+* A') : Prop :=
  (∀ f, (j f).1 = f.1.map (algebraMap F L)) ∧ Submodule.span L (Set.range j) = ⊤

def CoeffSubmoduleCondition_4 (g : ℕ) (w : AbsoluteValue F ℝ) (ι : A →ₐ[F] F⸨X⸩) (μ : F) {O : Subring F} (B : Subalgebra O A) : Prop :=
  IsDisc g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧ (∀ f, f ∈ B ↔ ∀ m, w ((ι f).coeff m) ≤ 1) ∧
    Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def ArithmeticGeneratorsCondition_5 {R : Type} [CommRing R] [Algebra F R] {n : ℕ} (χ : Fin n → R →ₐ[F] L) (B : Set R) (v : L → ℝ) : Prop :=
  ∀ i, (∀ f ∈ B, v (χ i f) ≤ 1) ∧ ∀ j ≠ i, ∃ f ∈ B, v (χ i f - χ j f) = 1
end

def EtaleCoordinatesCoordConstPrimesData : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (A : Subalgebra F F⸨X⸩),
  (∃ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), AlgebraMapSubmoduleCondition j) ∧ ∀ (A' : Subalgebra L L⸨X⸩) (j : A →+* A'),
    AlgebraMapSubmoduleCondition j → (∀ (ι : Type) (b : ι → A), LinearIndependent F b → LinearIndependent L (j ∘ b)) ∧
      ∀ (T : Type) [CommRing T] [Algebra L T] (φ : A →+* T),
        (∀ c, φ (algebraMap F A c) = algebraMap L T (algebraMap F L c)) → ∃ φ' : A' →ₐ[L] T, ∀ f, φ' (j f) = φ f

def SubalgebraCondition_19 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (A' : Subalgebra L L⸨X⸩) (j : A →+* A'), AlgebraMapSubmoduleCondition j → IsPointedCurve g A → IsPointedCurve g A'

def NumberFieldSubalgebraCondition_28 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (g : ℕ)
  (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A') (w : FinitePlace F) (v : FinitePlace L) ι μ
  (O : Subring F) (B : Subalgebra O A), 0 < g → AlgebraMapSubmoduleCondition j → IsPointedCurve g A → v ∈ aevalEqZero_3 L {w} →
  CoeffSubmoduleCondition_4 g w.1 ι μ B → ∃ (ι' : A' →ₐ[L] L⸨X⸩) (O' : Subring L) (B' : Subalgebra O' A'),
    CoeffSubmoduleCondition_4 g v.1 ι' (algebraMap F L μ) B' ∧ (B' : Set A') = Submodule.span O' (j '' B)

def SubalgebraIsIntegrallyClosed_3 : Prop := ∀ (F : Type) [Field F] (g : ℕ) (A : Subalgebra F F⸨X⸩) (I : Ideal A), IsPointedCurve g A →
  I ≠ ⊥ → Module.Finite F (A ⧸ I)

def NumberFieldSquarefreeCondition : Prop := ∀ (F R : Type) [Field F] [NumberField F] [CommRing R] [Algebra F R] (I : Ideal R),
  I.IsRadical → Module.Finite F (R ⧸ I) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
    (χ : Fin (finrank F (R ⧸ I)) → R →ₐ[F] L), IsGalois F L ∧ finrank F L ≤ (finrank F (R ⧸ I)).factorial ∧
      Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧ ∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧
        ((∀ i f, σ (χ i f) = χ i f) → σ = 1)

def NumberFieldIdealCondition_22 : Prop := ∀ (F L R : Type) [Field F] [Field L] [NumberField L] [Algebra F L] [CommRing R]
  [Algebra F R] (n : ℕ) (I : Ideal R) (χ : Fin n → R →ₐ[F] L) (v : FinitePlace L) (O : Subring F) (B : Subalgebra O R),
  (∀ a ∈ O, v (algebraMap F L a) ≤ 1) → Submodule.span F (B : Set R) = ⊤ → Module.Finite O (B ⧸ I.comap B.val) →
  Algebra.FormallyUnramified O (B ⧸ I.comap B.val) → Function.Injective χ → (∀ i, ∀ f ∈ I, χ i f = 0) →
    ArithmeticGeneratorsCondition_5 χ B v

def NumberFieldIsGaloisCondition_50 : Prop := ∀ (F L R : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] [CommRing R] [Algebra F R] (n : ℕ) (χ : Fin n → R →ₐ[F] L) (B : Set R) (w : FinitePlace F),
  (∀ σ : L ≃ₐ[F] L, (∀ i, ∃ i', ∀ f, σ (χ i f) = χ i' f) ∧ ((∀ i f, σ (χ i f) = χ i f) → σ = 1)) →
  (∀ v ∈ aevalEqZero_3 L {w}, ArithmeticGeneratorsCondition_5 χ B v) → Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def SubalgebraAbsoluteValueCondition_2 : Prop := ∀ (F L E : Type) [Field F] [Field L] [Field E] [Algebra F L] [Algebra L E] [Algebra F E]
  [IsScalarTower F L E] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (A' : Subalgebra L L⸨X⸩) (j : A →+* A')
  (χ : Fin n → A →ₐ[F] E) (χ' : Fin n → A' →ₐ[L] L) (v : AbsoluteValue E ℝ) ι' μ, AlgebraMapSubmoduleCondition j →
  (∀ i f, χ i f = algebraMap L E (χ' i (j f))) → IsMarkedDisc g χ' v ι' μ → ∃ ι, IsDivisorDisc g χ v ι μ

def SubmoduleSystemBasisSubmoduleRetData : Prop := ∀ (g n r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → 0 ≤ B →
  MarkedHeightAt g n (r * n.factorial) ε B → DivisorHeightAt g n r ε (B + 2 * r * n.factorial)

def SubalgebraConditionCondition_4 : Prop := TopIntSmulSubData → EtaleCoordinatesCoordConstPrimesData → SubalgebraCondition_19
def SubalgebraConditionCondition_14 : Prop := TopIntSmulSubData → NumberFieldFinitePlaceCondition → EtaleCoordinatesCoordConstPrimesData → NumberFieldSubalgebraCondition_28
def SubalgebraConditionCondition_19 : Prop := TopIntSmulSubData → SubalgebraIsIntegrallyClosed_3
def SubalgebraConditionCondition_6 : Prop := NumberFieldFinitePlaceCondition → NumberFieldIsGaloisCondition_22 → EtaleCoordinatesCoordConstPrimesData → SubalgebraCondition_19 → NumberFieldSubalgebraCondition_28 → SubalgebraIsIntegrallyClosed_3 →
  NumberFieldSquarefreeCondition → NumberFieldIdealCondition_22 → NumberFieldIsGaloisCondition_50 → SubalgebraAbsoluteValueCondition_2 → SubmoduleSystemBasisSubmoduleRetData

theorem lastSums (ext : EtaleCoordinatesCoordConstPrimesData) (aevalEqAlgebraMap : SubalgebraConditionCondition_4) (model : SubalgebraConditionCondition_14) (finrankEqA : SubalgebraConditionCondition_19)
    (split : NumberFieldSquarefreeCondition) (matrixInProof_15 : NumberFieldIdealCondition_22) (formallyUnramifiedLocalization : NumberFieldIsGaloisCondition_50) (metricStrictBound : SubalgebraAbsoluteValueCondition_2)
    (last : SubalgebraConditionCondition_6) (c : TopIntSmulSubData) (sumsImpl : NumberFieldFinitePlaceCondition) (mvPolynomialNorm : NumberFieldIsGaloisCondition_22) : SubmoduleSystemBasisSubmoduleRetData :=
  last sumsImpl mvPolynomialNorm ext (aevalEqAlgebraMap c ext) (model c sumsImpl ext) (finrankEqA c) split matrixInProof_15 formallyUnramifiedLocalization metricStrictBound

end Arithmetic.MilnorWood.MarkedCurves.EqnLocallyOpensToBaseData
