import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm
import P.PointedCurveHeights.CurvesDiscsAndForms.Frame

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
open Cone

structure FieldCharCharZeroMeromorphicAtData : Type 1 where
  K : Type
  [field : Field K]
  [char : CharZero K]
  ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ
  range : ∀ f : ℂ → ℂ, (∃ a, ι a = f) ↔ MeromorphicAt f 0
  O : ValuationSubring K
  mem : ∀ a, a ∈ O ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ι a = f
  s : Kˣ
  coord : ι s = (id : ℂ → ℂ)
  ev : O →+* ℂ
  value : ∀ (a : O) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ι a = f → ev a = f 0

attribute [instance] FieldCharCharZeroMeromorphicAtData.field FieldCharCharZeroMeromorphicAtData.char

def FieldCharCharZeroMeromorphicAtData.StepSubmoduleSystemCondition (G : FieldCharCharZeroMeromorphicAtData) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def FieldCharCharZeroMeromorphicAtData.ClosedSubMatrixActData (G : FieldCharCharZeroMeromorphicAtData) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def ValuationCondition_26 {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def ArithmeticCondition_4 {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def ModelValuationSubringCondition_2 : Prop := Nonempty FieldCharCharZeroMeromorphicAtData

def ForAllDataCondition : Prop := ∀ G : FieldCharCharZeroMeromorphicAtData, ArithmeticCondition_4 G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.ClosedSubMatrixActData N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.StepSubmoduleSystemCondition ρ 1 ρ'

def LenValuationConditionCondition : Prop := ∀ (G : FieldCharCharZeroMeromorphicAtData) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.StepSubmoduleSystemCondition (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, ValuationCondition_26 G.O G.s (ρ' ∘ w) n ∧ LogCondition_2 σ (expBound ρ w) (n / N)

def FiniteDimensionalAlgebraMapCondition_2 : Prop := ∀ (G : FieldCharCharZeroMeromorphicAtData) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.ClosedSubMatrixActData N (τ ∘ algebraMap G.K L)

def SubalgebraDifferentiableOnCondition : Prop := ∀ (G : FieldCharCharZeroMeromorphicAtData) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def SubsemiringDepHahnSeriesCondition : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : MvPolynomialPolynomialConstBallData K g) (μ : Kˣ) Φ, 0 < g → C.subsemiringDep D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : MvPolynomialPolynomialConstBallData S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.IsAdmissibleImpl → D₀.IsAdmissibleImpl →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.subsemiringDep D₀ μ₀ Φ₀

def FiniteTypeIsAdmissibleCondition : Prop := ∀ (G : FieldCharCharZeroMeromorphicAtData) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : MvPolynomialPolynomialConstBallData R g) (ρ : ℂ → R →+* ℂ) ρ' (D : MvPolynomialPolynomialConstBallData G.O g) Φ, 0 < g → 0 < N → C.IsAdmissibleImpl → G.StepSubmoduleSystemCondition ρ N ρ' → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases →
  (C.map ρ').subsemiringDep (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', IdealMvPolynomialCutMoveData (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def IsUnitSmallCondition_5 : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g)
    (C' : ι → MvPolynomialPolynomialConstBallData R g), IsUnit (small g : R) → C.IsAdmissibleImpl → C.CellDataCondition C' → (C.map ρ).CellDataCondition fun a => (C' a).map ρ) ∧
  ∀ (G : FieldCharCharZeroMeromorphicAtData) (C : MvPolynomialPolynomialConstBallData G.K g), C.IsAdmissibleImpl → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → MvPolynomialPolynomialConstBallData G.K g),
    G.ClosedSubMatrixActData N τ ∧ (C.map τ).CellDataCondition C'

def CellCharZeroCondition (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → MvPolynomialPolynomialConstBallData K g → (Fin r → MvPolynomialPolynomialConstBallData K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → DenMinpolyCondition g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : MvPolynomialPolynomialConstBallData K g) (C' : Fin r → MvPolynomialPolynomialConstBallData K g), C.IsFormImpl S₀ → Q.IsPointInProof (C.imLmEqReLm co) → C.CellDataCondition C' → P Q co C C'

def SubgroupCoreConditionCondition : Prop := CellCharZeroCondition fun {g r _} _ Q co C C' => Q.LowOrbitRangeActionData (C.imLmEqReLm co) ∧ 0 < r ∧
  Prod.snd '' Q.formsImpl (C.imLmEqReLm co) = range (fun a => (C' a).imLmEqReLm co) ∧ ∀ a, ∃ p ∈ icc_3 g, (C' a).c p.1 p.2 ≠ 0

def CardNatAbsCondition : Prop := CellCharZeroCondition fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.BelowInProof (C.imLmEqReLm co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ icc_3 g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ icc_3 g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def ValuationSubringIccCondition_2 : Prop := CellCharZeroCondition fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  ArithmeticCondition_4 O ev → (∃ a, ∀ p ∈ icc_3 g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ icc_3 g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : MvPolynomialPolynomialConstBallData O g) (Φ : _), D.IsAdmissibleImpl ∧
    D.SubMatrixLowRelEqCases ∧ C.subsemiringDep (D.map O.subtype) μ Φ ∧ ¬(D.map ev).notInPrime ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.ValuationCondition (C.imLmEqReLm co) O)

def ValuationSubringValuationCondition_15 : Prop := CellCharZeroCondition fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), ArithmeticCondition_4 O ev →
  Q.ValuationCondition (C.imLmEqReLm co) O → ∃ (D : MvPolynomialPolynomialConstBallData O g) (Φ : _), D.IsAdmissibleImpl ∧ D.SubMatrixLowRelEqCases ∧ C.subsemiringDep (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
