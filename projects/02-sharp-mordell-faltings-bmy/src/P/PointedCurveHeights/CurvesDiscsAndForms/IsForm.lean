import P.PointedCurveHeights.CurvesDiscsAndForms.Smooth
import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm
import P.MilnorWoodMethod.NormalCrossingCharts.SystemCondition

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl
open Cone

variable {g : ℕ}

def MvPolynomialPolynomialConstBallData.imLmEqReLm {R : Type} [CommRing R] {N : ℕ} (C : MvPolynomialPolynomialConstBallData R g) (co : Fin N → ℕ × ℤ) (p : Fin N) : R :=
  C.c (co p).1 (co p).2

def MvPolynomialPolynomialConstBallData.IsFormImpl {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) (S : Finset ℕ) : Prop :=
  C.IsAdmissibleImpl ∧ C.ValuationSubringMvPolynomial ∧ C.SubMatrixLowRelEqCases ∧ C.cardLeDistBound = S

structure DenMinpolyCondition (g : ℕ) (S₀ : Finset ℕ) (Q : System) (co : Fin Q.N → ℕ × ℤ) (cell : Fin Q.r → Finset ℕ) : Prop where
  box : Set.range co = rangeIccInProof g ∧ (∀ p, Q.wt p = (co p).2) ∧ ∀ p, p ∈ Q.metricStrictBound ↔ co p ∈ icc_3 g
  addLtCard : Q.W = small g ∧ Q.E = small g * (1 + ∑ i ∈ S₀, i)
  cells : cell Q.base = S₀ ∧ Function.Injective cell ∧ Set.range cell = {S | CardCondition_8 g S}
  point : ∀ (L : Type) [Field L] [CharZero L] (x : Fin Q.N → L),
    (∀ i, aeval x (Q.eqn i) = 0) ↔ ∃ C : MvPolynomialPolynomialConstBallData L g, C.IsFormImpl S₀ ∧ C.imLmEqReLm co = x
  formsImpl : ∀ (L : Type) [Field L] [CharZero L] (C : MvPolynomialPolynomialConstBallData L g), C.IsFormImpl S₀ → ∀ z,
    z ∈ Q.formsImpl (C.imLmEqReLm co) ↔ ∃ b D, C.SmoothMatrixMembershipCondition (cell z.1) b D ∧ D.imLmEqReLm co = z.2
  normLePadicAlgCl : ∀ (L : Type) [Field L] [CharZero L] (C : MvPolynomialPolynomialConstBallData L g) S b, C.IsFormImpl S₀ → Q.SmoothMatrixMembershipCondition (C.imLmEqReLm co) S b →
    ∀ v : Fin Q.N ⊕ Fin Q.A → L,
      (∀ i, ∑ l, v l * aeval (Sum.elim (C.imLmEqReLm co) b) (pderiv (Sum.inr l) (Q.bindEqAdd S i)) = 0) → v = 0
  discr : ∀ (R : Type) [CommRing R] (D : MvPolynomialPolynomialConstBallData R g) S, IsUnit (small g : R) → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases → D.cardLeDistBound = cell S →
    D.IsAlgClosedCondition fun l => aeval (D.imLmEqReLm co) (Q.δ S l)

def PrimeCharPCondition_20 : Prop := ∀ G G', ClosedConditionDimCondition 1 G G' → ∀ (g : ℕ) (S₀ : Finset ℕ), 0 < g → CardCondition_8 g S₀ →
  ∃ Q co cell, DenMinpolyCondition g S₀ Q co cell ∧ Q.CardNatAbsCondition (G' g)

def CellCondition (P : System → Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → DenMinpolyCondition g S₀ Q co cell → P Q

def ProdCoeSortCondition_2 (Q : System) {R : Type} [CommRing R] (x : Fin Q.N → R) {len : ℕ} (w : Fin 5 → Fin len → R) (m : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (ρ : R →+* L), Q.IsPointInProof (ρ ∘ x) ∧ (∀ i, ∃ l, ρ (w i l) ≠ 0) ∧
    ∀ O : ValuationSubring L, (∀ l, ∃ l', O.valuation (ρ (w 3 l)) ≤ O.valuation (ρ (w 2 l'))) ∧ (Q.LowOrbitRangeActionData (ρ ∘ x) →
      (∀ a, Q.BelowInProof (ρ ∘ x) O a ↔ ∀ l', ∃ l, O.valuation (a ^ m * ρ (w 1 l')) ≤ O.valuation (ρ (w 0 l))) ∧
      (Q.ValuationCondition (ρ ∘ x) O ↔ ∃ l', ∀ l, O.valuation (ρ (w 2 l)) ≤ O.valuation (ρ (w 3 l'))))

def SystemCharZeroCondition_2 : Prop := ∀ (Q : System) (K L : Type) [Field K] [CharZero K] [Field L] [Algebra K L] (c : ℕ)
  (x : Fin Q.N → K), Q.ModelCondition → Q.IsPointInProof x → Q.LowOrbitRangeActionData (algebraMap K L ∘ x) → (Q.formsImpl (algebraMap K L ∘ x)).encard ≤ c →
    ∃ (R : Subalgebra ℚ K) (x' : Fin Q.N → R) (len : ℕ) (w : Fin 5 → Fin len → R), R.FG ∧ (∀ p, (x' p : K) = x p) ∧
      ProdCoeSortCondition_2 Q x' w (Q.existsLogCard c) ∧ insert 0 (Set.range fun l => (w 4 l : K)) = insert 0 (Set.range (Q.pow x))

def expBound {R X : Type} [CommRing R] {len : ℕ} (ρ : X → R →+* ℂ) (w : Fin len → R) (x : X) : ℝ :=
  Real.log (Hyperbolic.detIdentity fun l => ρ x (w l))

def CellFiniteTypeCondition : Prop := ∀ g S₀ Q co cell, 0 < g → DenMinpolyCondition g S₀ Q co cell → ∀ (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (C : MvPolynomialPolynomialConstBallData R g) (len m n : ℕ) (w : Fin 5 → Fin len → R) (X : Type) [TopologicalSpace X]
  (U : SpaceMvPolynomialIsCoveringMapOnData X n) (ρ : X → R →+* ℂ), C.IsFormImpl S₀ → 0 < m → ProdCoeSortCondition_2 Q (C.imLmEqReLm co) w m → U.MvPolynomialEvalCondition →
  (∀ a, U.MvPolynomialEvalCondition_3 fun x => ρ x a) → NotInPrimeIsIntegrallyClosed U (fun x => C.map (ρ x))
    ((m : ℝ)⁻¹ • (expBound ρ (w 0) - expBound ρ (w 1))) (expBound ρ (w 2) - expBound ρ (w 3))

def MvPolynomialPolynomialConstBallData.eNNRealLeMetric (C : MvPolynomialPolynomialConstBallData ℂ g) : ℝ := ∑ p ∈ rangeIccInProof g with 0 < p.2, ‖C.c p.1 p.2‖ ^ (2 * (small g / p.2.toNat))

def TopologicalSpaceEvalIdentity : Prop := ∀ (g n : ℕ) (S₀ : Finset ℕ) (X : Type) [TopologicalSpace X] (U : SpaceMvPolynomialIsCoveringMapOnData X n) (C : X → MvPolynomialPolynomialConstBallData ℂ g)
  (ψ : X → ℝ), 0 < g → U.IsConnectedCondition → U.ContinuousOnClosedBallCondition ψ → (∀ j w, U.MvPolynomialEvalCondition_3 fun x => (C x).c j w) →
  (∀ x ∈ U.Ω, (C x).IsFormImpl S₀ ∧ IsIntegrallyClosed (C x).ring) →
  (∀ σ, U.PowerSeriesCoeffCondition σ → ∃ N e C', IdealMvPolynomialCutMoveData (C ∘ σ) N e C' ∧ LogCondition_2 σ ψ (-e / N)) →
    (∀ ε > (0 : ℝ), U.EffectiveFormImpl ((small g * (1 + ∑ i ∈ S₀, i) : ℕ) • ψ - (fun x => Real.log (C x).eNNRealLeMetric) + ε • U.α)) ∧
    (n = 1 → U.Le ψ 0 → U.Le 0 ψ → ∃ D, ∀ x ∈ U.Ω, C x = D)

def CellSmallCondition : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g →
  (∀ S₀, CardCondition_8 g S₀ → ∃ Q co cell, DenMinpolyCondition g S₀ Q co cell ∧ Q.SpecIsPullbackCondition r ε B) →
    PointHeightAt g r ε (B + r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g))

def AckCondition_4 : Prop := ∀ s g : ℕ, 0 < g → g ≤ s → PointHeightAt g s (1 / (s + 1)) (ack 19 (s + 5))

end Arithmetic.MilnorWood.GenusImpl
