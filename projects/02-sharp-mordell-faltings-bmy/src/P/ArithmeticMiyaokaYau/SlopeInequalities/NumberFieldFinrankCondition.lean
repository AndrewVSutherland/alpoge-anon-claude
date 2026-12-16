import P.ArithmeticMiyaokaYau.SlopeInequalities.DimFinitePlace

noncomputable section

namespace Arithmetic.Parshin

open Module FunctionFieldCurves NumberField DynamicalSetting PluricanonicalDegree
open scoped Classical

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s r : ℕ} (b : Fin s → k) (N : ℕ)

def ArithmeticCondition_54 (Q : PlaceImpl k K) : Prop := Q.oneLeFinrank 0 X.x ∧ ∃ (i j : Fin s) (l : ℕ), l ≤ N ∧ Q.val X.x = b i + l * (b j - b i)

def placeInProof_2 (w : ℕ) (f : Fin r → K) : ℝ := ⨆ Q : {Q : Fin r → PlaceImpl k K // ∀ j, ArithmeticCondition_54 X b N (Q j)}, natDegreeEqDet v X b w f Q.1

end

def ConeFintypeDecEqLabelData {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) {s : ℕ} (b : Fin s → AlgebraicClosureCarrier) (g N : ℕ) (V : ℝ) :
    Prop := ∃ (f : Fin g → K) (Z : Finset AlgebraicClosureCarrier), LinearIndependent AlgebraicClosureCarrier f ∧ Submodule.span AlgebraicClosureCarrier (.range f) = X.R 1 0 ∧
  NumberFieldCondition_2 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, subalgebraInProof E a) →
    finrank ℚ E * V ≤ T.disjointUnionImpl fun v => -Real.log (placeInProof_2 v X b N 1 f)

def OddMvPolynomialCondition : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∃ A : ℕ → ∀ s n', (Fin n' → MvPolynomial (Fin s) ℤ) → ℝ → ℝ, ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K] (C : ComputableIrreducibleCondition F K n), genusImpl AlgebraicClosureCarrier K = g →
    ∃ (X : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      MatrixDerivationCondition C g n₀ n₁ N₀ X b e A₀ ∧ ConeFintypeDecEqLabelData X b g ((N₀ + 1) ^ 2) V ∧
      ∀ m ≥ 2, ∀ (r n' : ℕ) p (u : Fin r → Fin s → AlgebraicClosureCarrier), IndexMatrixCondition p b u → ∀ ε > 0,
        NumberFieldGenusCondition_3 g n₀ n₁ N₀ m X b e u ε (V + ε * (C.H + 1) + A m s n' p ε)

def NumberFieldFinrankCondition_44 : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ (d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → ∃ A : ℝ,
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
    (C : ComputableIrreducibleCondition F K n), finrank ℚ F ≤ d → genusImpl AlgebraicClosureCarrier K = g → ∃ (Y : Frame AlgebraicClosureCarrier K) (s : ℕ) (b : Fin s → AlgebraicClosureCarrier) (V : ℝ),
      BranchPointsPointsDimData C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ ConeFintypeDecEqLabelData Y b g ((N₀ + 1) ^ 2) V ∧ NumberFieldCondition_2 fun E _ _ _ =>
        ∀ (X : Frame AlgebraicClosureCarrier K) (R : FinitePlace F →₀ ℕ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          subalgebraInProof F ≤ subalgebraInProof E → C.RationalPointInProof F X.x → (∀ l, 2 * g - 2 ≤ R l ∨ ∃ ν, DimSubmoduleCondition C X g l ν ∧ 3 * ν ≤ R l) →
          LinearIndependent AlgebraicClosureCarrier f → Submodule.span AlgebraicClosureCarrier (.range f) = X.R m 0 → InfDetFinDimData C X m f γ γ' →
            integralIdentity γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * dNotMemAdjoin l) + (2 * g - 2 + ε) * valuationLtOne_5 F) / finrank ℚ F + ε * C.H) + A)

end Arithmetic.Parshin
