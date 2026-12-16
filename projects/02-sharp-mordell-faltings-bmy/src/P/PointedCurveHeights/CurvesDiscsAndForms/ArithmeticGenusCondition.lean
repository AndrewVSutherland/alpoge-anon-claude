import P.PointedCurveHeights.CurvesDiscsAndForms.CellConditionSystemCondition

noncomputable section

open scoped LaurentSeries
open IsLocalRing NumberField

namespace Arithmetic.MilnorWood.GenusImpl
open Cone

def ValuationSubringPolynomialCondition_3 : Prop := ∀ (K₁ K : Type) [Field K₁] [Field K] [Algebra K₁ K] (V : ValuationSubring K) (y : K)
  (F : Polynomial K₁), IntermediateField.adjoin K₁ {y} = ⊤ → F.Monic → (∀ i, algebraMap K₁ K (F.coeff i) ∈ V) →
  Polynomial.aeval y F = 0 → V.valuation (Polynomial.aeval y F.derivative) = 1 → V.valuation (y - 1) < 1 →
    ∀ h ∈ V, ∃ a : K₁, V.valuation (h - algebraMap K₁ K a) < 1

def valuationInProof : Prop := ∀ (L K : Type) [Field L] [Field K] (O : ValuationSubring L) (g : ℕ) (D : MvPolynomialPolynomialConstBallData O g)
  [Algebra (D.map O.subtype).ring K] [IsFractionRing (D.map O.subtype).ring K], D.IsAdmissibleImpl →
  ∃ (V : ValuationSubring K) (red : V →+* (ResidueField O)⸨X⸩), (∀ h, red h = 0 ↔ V.valuation (h : K) < 1) ∧
    ∀ y : (D.map O.subtype).ring, (algebraMap _ K y ∈ V ↔ LowStepFtopData O y.1) ∧
      (∀ y₀ ∈ D.ring, y₀.map O.subtype = y.1 → ∃ h : V, (h : K) = algebraMap _ K y ∧ red h = y₀.map (residue O)) ∧
      (y ≠ 0 → ∃ (a : L) (y₀ : O⸨X⸩), y₀ ∈ D.ring ∧ y₀.map (residue O) ≠ 0 ∧ y.1 = a • y₀.map O.subtype)

def AlgHomFilterCondition : Prop := ∀ (L : Type) [Field L] (O : ValuationSubring L) (g : ℕ) (D : MvPolynomialPolynomialConstBallData O g) (D' : MvPolynomialPolynomialConstBallData L g)
  (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩), 0 < g → IsUnit (small g : O) → D.IsAdmissibleImpl → D'.IsAdmissibleImpl → D'.SubMatrixLowRelEqCases → (D.map O.subtype).subsemiringDep D' 1 Φ →
    (∀ p ∈ icc_3 g, O.valuation (D'.c p.1 p.2) < 1) → (D.map (residue O)).notInPrime

def DepCardCondition : Prop := ∀ g S₀ Q co cell, 0 < g → DenMinpolyCondition g S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ C : MvPolynomialPolynomialConstBallData L g, C.IsFormImpl S₀ → (Q.IsPointInProof (C.imLmEqReLm co) ↔ C.IsAlgClosedCondition fun _ : Unit => 1) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, C.imLmEqReLm co p ∈ S) → ∃ C₀ : MvPolynomialPolynomialConstBallData S g, C₀.IsFormImpl S₀ ∧ C₀.map S.subtype = C) ∧
    (Q.LowOrbitRangeActionData (C.imLmEqReLm co) → ∃ (r : ℕ) (C' : Fin r → MvPolynomialPolynomialConstBallData L g), C.CellDataCondition C')) ∧
  (∀ C C' : MvPolynomialPolynomialConstBallData L g, C.IsAdmissibleImpl → C'.IsAdmissibleImpl → C.SubMatrixLowRelEqCases → C'.SubMatrixLowRelEqCases → C.cardLeDistBound = C'.cardLeDistBound → C.imLmEqReLm co = C'.imLmEqReLm co → C = C') ∧
  ∀ (O : ValuationSubring L) (D : MvPolynomialPolynomialConstBallData L g) S, IsUnit (small g : O) → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases → D.cardLeDistBound = cell S →
    (∀ p, D.imLmEqReLm co p ∈ O) → ∃ D₀ : MvPolynomialPolynomialConstBallData O g, D₀.IsAdmissibleImpl ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (MvPolynomial.aeval (D.imLmEqReLm co) (Q.δ S l)) = 1) ↔ D₀.IsAlgClosedCondition fun _ : Unit => 1)

def ScaleAlgebraMapCondition : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C D : MvPolynomialPolynomialConstBallData R g), 0 < g → C.IsAdmissibleImpl →
  (∀ (μ : Rˣ) C' D' S b, C.OrderTacticData μ C' → D.OrderTacticData μ D' → C.SmoothMatrixMembershipCondition S b D → ∃ b', C'.SmoothMatrixMembershipCondition S b' D') ∧
  (∀ μ Φ, D.IsAdmissibleImpl → C.subsemiringDep D μ Φ → (C.IsAlgClosedCondition fun _ : Unit => 1) → D.IsAlgClosedCondition fun _ : Unit => 1) ∧
  ((C.IsAlgClosedCondition fun _ : Unit => 1) → ∀ (L : Type) [Field L] (ρ : R →+* L), ¬ (C.map ρ).notInPrime)

def CellConditionSystemCondition_4 : Prop := CellCondition System.ModelCondition

def RingAutAlgebraicNumbersCondition : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
  (w : FinitePlace F) (O : Subring F), (∀ a, a ∈ O ↔ w a ≤ 1) → ∀ v ∈ CoversAndRothBounds.aevalEqZero_3 E {w},
  ∃ (O' K' L : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (_ : Field K') (_ : Algebra O' K') (_ : IsFractionRing O' K') (_ : Field L)
    (ρ : O →+* O') (ρ' : F →+* K') (τ : K' →+* L) (ι : E →+* L), (algebraMap O' K').comp ρ = ρ'.comp O.subtype ∧
      τ.comp ρ' = ι.comp (algebraMap F E) ∧ ∀ (a : E) (b : K'), ι a = τ b →
        (v a ≤ 1 ↔ b ∈ (algebraMap O' K').range) ∧ ∃ c : F, v a = v (algebraMap F E c)

def CellNumberFieldCondition : Prop := ∀ g S₀ Q co cell, 0 < g → DenMinpolyCondition g S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (C : MvPolynomialPolynomialConstBallData F g) (S : Set (FinitePlace F)), C.IsFormImpl S₀ → (∀ w ∉ S, ∃ (O : Subring F) (D : MvPolynomialPolynomialConstBallData O g) (μ : Fˣ)
    (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.IsAdmissibleImpl ∧ D.IsAlgClosedCondition (fun _ : Unit => 1) ∧ C.subsemiringDep (D.map O.subtype) μ Ψ) →
    Q.AlgebraicNumbersFixedClassesPadic (C.imLmEqReLm co) S

def TopologicalSpaceTowerConstants_8 : Prop := ∀ (n : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (U : SpaceMvPolynomialIsCoveringMapOnData X n)
  (V : SpaceMvPolynomialIsCoveringMapOnData Y 1) (ι : Y → X) (A : TowerConstantsImpl X) (ψ θ : X → ℝ), U.MvPolynomialEvalCondition → V.MvPolynomialEvalCondition → ContinuousOn ι V.Ω →
  Set.MapsTo ι V.Ω U.Ω → (∀ i, V.MvPolynomialEvalCondition_3 fun y => U.p (ι y) i) → U.ContinuousOnClosedBallCondition ψ → U.ContinuousOnClosedBallCondition θ → U.Le 0 θ → A.PlaceIsOfFinOrderCondition U ψ →
  A.LogConditionCondition_2 U θ → V.Le (θ ∘ ι) 0 → V.Le (ψ ∘ ι) 0 ∧ V.Le 0 (ψ ∘ ι)

def ArithmeticGenusCondition : Prop := CellConditionSystemCondition_4 ∧ CellSmallCondition ∧ CellConditionSystemCondition ∧ CellConditionSystemCondition_2

end Arithmetic.MilnorWood.GenusImpl
