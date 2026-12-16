import P.ArithmeticMiyaokaYau.NodalCharts.Szpiro
import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame
import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree

def GenusCondition_3 : Prop := GenusCondition fun _ Ω F _ _ _ _ _ _ _ C => 4 * (genusImpl Ω F - 1) * C.la ≤ genusImpl Ω F * C.isNonarchimedeanFactorial

def FrameGenusCondition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IrreducibleSubmoduleCondition k K] (X : Frame k K), 2 ≤ genusImpl k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def CardCarrier : Prop := GenusCondition fun L Ω F _ _ _ _ _ _ t C => ∀ (β : FieldPointAbsoluteValueStrictData L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → UnivSupCondition β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    logLeNatAbs (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ gramEqDet (Val.logHeightLeFinrank_2 β.1) (Loc.prodsImpl (Loc.tailGt_2 C.X β.1) (Loc.tailGt C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (g : ℕ) (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (X : Frame AlgebraicClosureCarrier K) {s : ℕ}
  (b : Fin s → AlgebraicClosureCarrier) (N : ℕ)

def pderivDivisibility (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def SubIffFamCondition_2 (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def ValFrameCondition (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, SubIffFamCondition_2 X (ConeFintypeDecEqLabelData.Pt v X b N) (a i)) →
  Real.exp y * placeInProof_2 v X b N 32 (fun i => pderivDivisibility X (a i)) ≤ 1

def DimValuationSubringCondition (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, SubIffFamCondition_2 X (fun w φ =>
    ∀ V : ValuationSubring K, AlgebraMapIntermediateFieldCondition V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) AlgebraicClosureCarrier),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, AlgebraMapIntermediateFieldCondition V v → ArithmeticCondition_73 X V 32 (e j)) ∧
      (∀ i, pderivDivisibility X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def TendstoFinsetSumCondition (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset AlgebraicClosureCarrier), LinearIndependent AlgebraicClosureCarrier f ∧
  Submodule.span AlgebraicClosureCarrier (.range f) = X.R w 0 ∧ NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, subalgebraInProof E a) →
    T.disjointUnionImpl (fun v => -Real.log (placeInProof_2 v X b N w f)) = finrank ℚ E * V

end

def NumberFieldGenusCondition_3 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), genusImpl AlgebraicClosureCarrier K = g →
  ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V₁ V₂ : ℝ) (Z : Finset AlgebraicClosureCarrier), BranchPointsPointsDimData C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ TendstoFinsetSumCondition X b (33 * N₀ ^ 2) 1 V₁ ∧ TendstoFinsetSumCondition X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, subalgebraInProof E a) → (∀ v ∈ S, ValFrameCondition g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def FrameAbsoluteValueCondition : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ NumberFieldCondition_6 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame AlgebraicClosureCarrier K) (s : ℕ)
  (b : Fin s → AlgebraicClosureCarrier) (v : AbsoluteValue AlgebraicClosureCarrier ℝ) (y : ℝ), BranchPointsPointsDimData C X b N₀ → IsNonarchimedean v → DimValuationSubringCondition g v X y →
    ValFrameCondition g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def FrameFinitePlaceCondition_2 : Prop := ConeFintypeDecEqLabelData.NumberFieldSmoothCurveCondition_12 fun E K _ _ _ _ _ C j => ∀ (X : Frame AlgebraicClosureCarrier K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue AlgebraicClosureCarrier ℝ), 2 ≤ genusImpl AlgebraicClosureCarrier K → X.x ∈ Set.range j → PluricanonicalDegree.HermiteCondition v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    SchemeIsIntegralCondition_5 C (l.maximalIdeal.valuation E).valuationSubring n →
      DimValuationSubringCondition (genusImpl AlgebraicClosureCarrier K) v X (-(n * Real.log (v (up q))))

def DegreeBoundCondition : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  ConeFintypeDecEqLabelData.NumberFieldSmoothCurveCondition_12 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : ComputableIrreducibleCondition F K n) (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier)
    (V : ℝ), genusImpl AlgebraicClosureCarrier K = g → (∀ y, P.RationalPointInProof F y ↔ y ∈ Set.range j) → BranchPointsPointsDimData P X b N₀ → TendstoFinsetSumCondition X b N w V →
      finrank ℚ F * (V + A) ∈ normLeEval C w ∧ ∀ h ∈ normLeEval C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end Arithmetic.Parshin.SlopeInequality
