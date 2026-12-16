import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm2
import P.PointedCurveHeights.CurvesDiscsAndForms.ValuationSubringValuationCondition

noncomputable section

open Set
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves
open Cone GenusImpl GenusImpl.MetricBallCondition

def FiniteTypeIsAdmissibleCondition_2 : Prop := ∀ (G : FieldCharCharZeroMeromorphicAtData) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : CellData R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : CellData G.O g n) Φ, 0 < g → 0 < N → M.IsAdmissibleImpl →
  G.StepSubmoduleSystemCondition ρ N ρ' → D.IsAdmissibleImpl → D.SubMatrixLowRelEqCases → (M.map ρ').subsemiringDep (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', IdealMvPolynomialCutMoveData (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def IsUnitSmallCondition_3 : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : CellData R g n),
  0 < g → IsUnit (small g : R) → M.IsAdmissibleImpl → (M.map ρ).IsAdmissibleImpl ∧ (∀ S b D, M.SmoothMatrixMembershipCondition S b D → (M.map ρ).SmoothMatrixMembershipCondition S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → CellData R g n, M.CellDataCondition M' → (M.map ρ).CellDataCondition fun a => (M' a).map ρ

def CellCharZeroCondition_2 (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → CardCarrier n) → CellData K g n →
    (Fin r → CellData K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → DenMinpolyCondition g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : CellData K g n) (M' : Fin r → CellData K g n), M.IsFormImpl S₀ →
    Q.IsPointInProof (M.evalIdentity_2 ∘ co) → M.CellDataCondition M' → P Q co M M'

def EvalIdentityFormsCondition : Prop := CellCharZeroCondition_2 fun {g n r _} _ Q co M M' => Q.LowOrbitRangeActionData (M.evalIdentity_2 ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.formsImpl (M.evalIdentity_2 ∘ co) = range (fun a => (M' a).evalIdentity_2 ∘ co) ∧ ∀ a, ∃ p ∈ icc_3 g n, (M' a).evalIdentity_2 p ≠ 0

def ValuationSubringValuationCondition_13 : Prop := CellCharZeroCondition_2 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).evalIdentity_2 p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).evalIdentity_2 p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.BelowInProof (M.evalIdentity_2 ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ icc_3 g n, ((s ^ e : Kˣ) : K) ^ p.expBound * (M' a).evalIdentity_2 p ∈ O) ∧
    ∀ a, ∃ p ∈ icc_3 g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.expBound * (M' a).evalIdentity_2 p)

def ValuationSubringIccCondition : Prop := CellCharZeroCondition_2 fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  ArithmeticCondition_4 O ev → (∃ a, ∀ p ∈ icc_3 g n, (μ : K) ^ p.expBound * (M' a).evalIdentity_2 p ∈ O) →
  (∀ a, ∃ p ∈ icc_3 g n, 1 ≤ O.valuation ((μ : K) ^ p.expBound * (M' a).evalIdentity_2 p)) → ∃ (D : CellData O g n) (Φ : _),
    D.IsAdmissibleImpl ∧ D.SubMatrixLowRelEqCases ∧ M.subsemiringDep (D.map O.subtype) μ Φ ∧ ¬(D.map ev).notInPrime ∧
    (μ = 1 → (D.map ev).OrderDualCondition → Q.ValuationCondition (M.evalIdentity_2 ∘ co) O)

def ValuationSubringValuationCondition_12 : Prop := CellCharZeroCondition_2 fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), ArithmeticCondition_4 O ev →
  Q.ValuationCondition (M.evalIdentity_2 ∘ co) O → ∃ (D : CellData O g n) (Φ : _), D.IsAdmissibleImpl ∧ D.SubMatrixLowRelEqCases ∧ M.subsemiringDep (D.map O.subtype) 1 Φ ∧
    (D.map ev).OrderDualCondition

end Arithmetic.MilnorWood.MarkedCurves
