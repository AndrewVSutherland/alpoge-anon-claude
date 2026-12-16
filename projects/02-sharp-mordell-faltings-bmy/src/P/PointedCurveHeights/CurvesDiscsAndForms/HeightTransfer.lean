import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm2
import P.PointedCurveHeights.CurvesDiscsAndForms.RingSeminormSmall
import P.PointedCurveHeights.CurvesDiscsAndForms.ArithmeticGenusCondition

noncomputable section

open MvPolynomial NumberField IsLocalRing Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves
open Cone GenusImpl

abbrev CellData.IsSmoothIsSaturatedCondition {R : Type} [CommRing R] {g n : ℕ} (M : CellData R g n) : Prop := M.IsAlgClosedCondition fun _ : Unit => 1

def NumberFieldDenMvPolynomialCofData : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g a : ℕ) (D : MvPolynomialPolynomialConstBallData O g) (p : ℕ → K) (y : O⸨X⸩), D.IsAdmissibleImpl → IsPointInProof (D.map (algebraMap O K)) p →
  0 < a → y ∈ D.ring → CoeffCondition_2 a y → valueImpl p (y.map (algebraMap O K)) ∈ (algebraMap O K).range →
    ∃ p₀, IsPointInProof D p₀ ∧ algebraMap O K ∘ p₀ = p

def CharZeroIntermediateFieldCondition_2 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : MvPolynomialPolynomialConstBallData R g) (p : ℕ → R), 0 < g → C.IsAdmissibleImpl →
  (IsPointInProof C p ↔ p 0 = 1 ∧ (∀ j ∈ C.cardLeDistBound, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = valueImpl p (C.f a * C.f b)) ∧
  ∀ (C₀ : MvPolynomialPolynomialConstBallData R g) μ Φ p', C₀.IsAdmissibleImpl → C₀.subsemiringDep C μ Φ → (∀ j ∈ C.cardLeDistBound, p j = 0 ∧ p' j = 0) →
    (∀ l ≤ 4 * g + 1, valueImpl p (Φ (C₀.f l)) = valueImpl p' (Φ (C₀.f l))) → ∀ j ≤ 4 * g + 1, p j = p' j

def IsAdmissibleSubsemiringDepCondition : Prop := ∀ (R : Type) [CommRing R] (g n : ℕ) (M : CellData R g n), 0 < g → M.IsAdmissibleImpl → M.subsemiringDep M 1 AlgEquiv.refl ∧
  (∀ μ : Rˣ, ∃ M' Φ, M'.IsAdmissibleImpl ∧ M.OrderTacticData μ M' ∧ M.subsemiringDep M' μ Φ ∧ ∀ S, M.IsFormImpl S → M'.IsFormImpl S) ∧
  (∀ μ M' M'', M.OrderTacticData μ M' → M.OrderTacticData μ M'' → M' = M'') ∧
  (∀ D μ Φ, D.IsAdmissibleImpl → M.subsemiringDep D μ Φ → D.subsemiringDep M μ⁻¹ Φ.symm ∧ (M.IsSmoothIsSaturatedCondition → D.IsSmoothIsSaturatedCondition) ∧ (M.notInPrime → D.notInPrime) ∧
    ∀ D' ν Ψ, D'.IsAdmissibleImpl → D.subsemiringDep D' ν Ψ → M.subsemiringDep D' (μ * ν) (Φ.trans Ψ)) ∧
  (∀ μ M' D D' S b, M.OrderTacticData μ M' → D.OrderTacticData μ D' → M.SmoothMatrixMembershipCondition S b D → ∃ b', M'.SmoothMatrixMembershipCondition S b' D') ∧
  (IsUnit (small g : R) → ∀ S b C', M.toMvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition S b C' → ∃! p, M.SmoothMatrixMembershipCondition S b ⟨C', p⟩) ∧
  ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (M.map ρ).IsAdmissibleImpl ∧ (∀ S b D, M.SmoothMatrixMembershipCondition S b D → (M.map ρ).SmoothMatrixMembershipCondition S (ρ ∘ b) (D.map ρ)) ∧
    ∀ D μ Φ, D.IsAdmissibleImpl → M.subsemiringDep D μ Φ → ∃ Φ', (M.map ρ).subsemiringDep (D.map ρ) (Units.map (ρ : R →* R') μ) Φ'

def IsDomainIsDiscreteValuationRing_6 : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] (g n : ℕ) (M : CellData K g n) (M' : ι → CellData K g n) (D : CellData O g n) (μ : Kˣ)
  (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g → IsUnit (small g : O) → M.IsAdmissibleImpl → M.CellDataCondition M' → D.IsAdmissibleImpl →
  M.subsemiringDep (D.map (algebraMap O K)) μ Φ → ∃ (a : ι) (D' : CellData O g n) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.IsAdmissibleImpl ∧
    (M' a).OrderTacticData μ (D'.map (algebraMap O K)) ∧ D.subsemiringDep D' 1 Ψ

def MvPolynomialBoundedDegreeCondition_25 : Prop := InjectiveRangeCondition_7 fun g {N} S co => ∃ E : Fin (powLeAck_2 g) → MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ,
  (∀ i, Bounded (powLeAck_2 g) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (C : MvPolynomialPolynomialConstBallData L g) (v : Fin (4 * g + 2) → L),
    C.IsFormImpl S → ((∀ i, aeval (Sum.elim (C.imLmEqReLm co) v) (E i) = 0) ↔ ∃ p, IsPointInProof C p ∧ ∀ j, p j.1 = v j)

def HeightTransferImpl : Prop := InjectiveRangeCondition_7 fun g {N} S co => ∃ (e : ℕ) (T : ℕ → ℕ → MvPolynomial (Fin N ⊕ Fin (2 * g)) ℤ),
  small g ^ e ≤ 2 ^ powLeAck_2 g ∧ (∀ l j, Bounded (powLeAck_2 g) (T l j)) ∧ ∀ (L R : Type) [Field L] [CharZero L] [CommRing R]
    (ρ : L →+* R) (C : MvPolynomialPolynomialConstBallData L g) (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), C.IsFormImpl S → CoeffCondition_4 1 Φ →
    Φ ((C.map ρ).instMulIdentityCard b) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∀ l ≤ 4 * g + 1, ∀ j,
      aeval (Sum.elim (ρ ∘ C.imLmEqReLm co) b) (T l j) = small g ^ e * (Φ ((C.map ρ).f l)).coeff (-(j : ℤ))

def arithmeticGeneratorsCondition (g n : ℕ) : ℕ := ex^[3] (powLeAck_2 (g + n))

def CardCarrierCardConditionCondition (P : ∀ (g n : ℕ) {N : ℕ}, Finset ℕ → (Fin N → CardCarrier n) → Prop) : Prop :=
  ∀ (g n N : ℕ) (S : Finset ℕ) (co : Fin N → CardCarrier n), 0 < g → CardCondition_8 g S → Function.Injective co →
    Set.range co = rangeIccInProof g n → P g n S co

def MvPolynomialBoundedDegreeCondition_24 : Prop := CardCarrierCardConditionCondition fun g n {N} S co => ∃ E : Fin (arithmeticGeneratorsCondition g n) → MvPolynomial (Fin N) ℤ,
  (∀ i, Bounded (arithmeticGeneratorsCondition g n) (E i)) ∧ ∀ (L : Type) [Field L] [CharZero L] (x : Fin N → L),
    (∀ i, aeval x (E i) = 0) ↔ ∃ M : CellData L g n, M.IsFormImpl S ∧ M.evalIdentity_2 ∘ co = x

def MvPolynomialBoundedDegreeCondition_23 : Prop := CardCarrierCardConditionCondition fun g n {N} S co => ∃ δ : Fin (arithmeticGeneratorsCondition g n) → MvPolynomial (Fin N) ℤ,
  (∀ l, Bounded (arithmeticGeneratorsCondition g n) (δ l)) ∧ ∀ (R : Type) [CommRing R] (D : CellData R g n), IsUnit (small g : R) → D.IsAdmissibleImpl →
    D.SubMatrixLowRelEqCases → D.cardLeDistBound = S → D.IsAlgClosedCondition fun l => aeval (D.evalIdentity_2 ∘ co) (δ l)

def CardConditionMvPolynomialCondition : Prop := CardCarrierCardConditionCondition fun g n {N} S₀ co => ∀ S, CardCondition_8 g S →
  ∃ P : Fin (arithmeticGeneratorsCondition g n) → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ, (∀ i, Bounded (arithmeticGeneratorsCondition g n) (P i)) ∧
    ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (M : CellData L g n), M.IsFormImpl S₀ →
      ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
        ((∃ D, (M.map ρ).SmoothMatrixMembershipCondition S b D ∧ D.evalIdentity_2 ∘ co = z) ↔
          ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
        {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ M.evalIdentity_2 ∘ co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

def MatrixAddRightEmbeddingData : Prop := ∀ g n S₀ Q co cell, 0 < g → DenMinpolyCondition g n S₀ Q co cell → ∀ (L : Type) [Field L] [CharZero L],
  (∀ M : CellData L g n, M.IsFormImpl S₀ → (Q.IsPointInProof (M.evalIdentity_2 ∘ co) ↔ M.IsSmoothIsSaturatedCondition) ∧
    (∀ S : Subring L, IsUnit (small g : S) → (∀ p, M.evalIdentity_2 (co p) ∈ S) →
      ∃ M₀ : CellData S g n, M₀.IsFormImpl S₀ ∧ M₀.map S.subtype = M) ∧
    (Q.LowOrbitRangeActionData (M.evalIdentity_2 ∘ co) → ∃ (r : ℕ) (M' : Fin r → CellData L g n), M.CellDataCondition M')) ∧
  (∀ M M' : CellData L g n, M.IsAdmissibleImpl → M'.IsAdmissibleImpl → M.SubMatrixLowRelEqCases → M'.SubMatrixLowRelEqCases → M.cardLeDistBound = M'.cardLeDistBound →
    M.evalIdentity_2 ∘ co = M'.evalIdentity_2 ∘ co → M = M') ∧
  ∀ (O : ValuationSubring L) (D : CellData L g n) S, IsUnit (small g : O) → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases → D.cardLeDistBound = cell S →
    (∀ p, D.evalIdentity_2 (co p) ∈ O) → ∃ D₀ : CellData O g n, D₀.IsAdmissibleImpl ∧ D₀.map O.subtype = D ∧
      ((∃ l, O.valuation (aeval (D.evalIdentity_2 ∘ co) (Q.δ S l)) = 1) ↔ D₀.IsSmoothIsSaturatedCondition)

def CellConditionSystemCondition_5 : Prop := CellCondition System.ModelCondition

def GrpOverCondition_2 {F : Type} [Field F] [NumberField F] {g n : ℕ} (M : CellData F g n) (w : FinitePlace F) : Prop :=
  ∃ (O : Subring F) (D : CellData O g n) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.IsAdmissibleImpl ∧ D.IsSmoothIsSaturatedCondition ∧
    M.subsemiringDep (D.map O.subtype) μ Ψ

def CellNumberFieldCondition_2 : Prop := ∀ g n S₀ Q co cell, 0 < g → DenMinpolyCondition g n S₀ Q co cell → ∀ (F : Type) [Field F] [NumberField F]
  (M : CellData F g n) (S : Set (FinitePlace F)), M.IsFormImpl S₀ → (∀ w ∉ S, GrpOverCondition_2 M w) → Q.AlgebraicNumbersFixedClassesPadic (M.evalIdentity_2 ∘ co) S

def NumberFieldSubalgebraCondition_19 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F),
  0 < g → IsPointedCurve g A → Function.Injective χ → ∃ M : CellData F g n, M.IsFormImpl M.cardLeDistBound ∧ M.IsSmoothIsSaturatedCondition ∧
    (∀ w : FinitePlace F, MarkedReduction g χ w.1 → GrpOverCondition_2 M w) ∧
    ∀ (E : Type) [Field E] [Algebra F E] (D : CellData E g n) Ψ (μ : E) (v : AbsoluteValue E ℝ), D.IsAdmissibleImpl →
      (M.map (algebraMap F E)).subsemiringDep D 1 Ψ → μ ≠ 0 → (∀ j ∈ Set.Icc (2 * g) (4 * g),
        (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsMarkedDisc g χ v ι μ

structure DegreeMvPolynomialCondition : Prop where
  bGt : ModelCondition
  iooNeHasDerivAt : TopologicalSpaceMeromorphicAt
  sumsImpl : CoversAndRothBounds.NumberFieldFinitePlaceCondition
  cells : NormalForms.TopIntSmulSubData
  differentiableOnIdentity_2 : IsCompactIndLinearIndependentYData
  norm : SurjectiveAevalCondition
  valuationLePow : SmoothHypersurfacesEffectiveForm
  aevalEqAlgebraMap : RangeRangeIccCondition
  root : RingSeminormCoeffConditionCondition
  point : MvPolynomialBoundedDegreeCondition_18
  discr : MvPolynomialBoundedDegreeCondition_19
  form : MvPolynomialBoundedDegreeCondition_21
  maximal : AlgHomFilterCondition
  scale : GenusImpl.ScaleAlgebraMapCondition
  formallyUnramifiedLocalization : RingAutAlgebraicNumbersCondition
  bounded : TopologicalSpaceTowerConstants_8

def ArithmeticGenusCondition : Prop := MetricDistPData ∧ IsAdmissibleSubsemiringDepCondition ∧ IsUnitSmallCondition_2 ∧ MatrixAddRightEmbeddingData ∧ PrimeCharPCondition_20 ∧ CellConditionSystemCondition_5 ∧ CellSmallCondition ∧
  CellConditionSystemCondition ∧ CellConditionSystemCondition_3 ∧ CellDataCondition_2

end Arithmetic.MilnorWood.MarkedCurves
