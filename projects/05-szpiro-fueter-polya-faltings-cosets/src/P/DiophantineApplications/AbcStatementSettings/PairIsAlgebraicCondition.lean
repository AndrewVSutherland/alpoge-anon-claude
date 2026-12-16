module
public import P.DiophantineApplications.AbcStatementSettings.InsertAeval

@[expose] public section

namespace Arithmetic.V.BoundedDegreeImpl

open AbcStatement NumberField Height MvPolynomial Module

def NumberFieldPolynomialCondition_5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : Polynomial F) (α : F), p ≠ 0 → p.eval α = 0 →
    logHeight₁ α ≤ logHeight (fun e : Fin (p.natDegree + 1) => p.coeff e) + finrank ℚ F * Real.log 2

def MvPolynomialTotalDegreeCondition_45 : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : κ → MvPolynomial ι ℚ) (D : ℕ), (∀ j, (a j).totalDegree ≤ D) →
    ∃ c : ℝ, ∀ (F : Type) [Field F] [NumberField F] (r : ι → F),
      logHeight (fun j => aeval r (a j)) ≤ D * logHeight (fun o : Option ι => o.elim 1 r) + c * finrank ℚ F

def NumberFieldLogHeightCondition_8 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    logHeight y ≤ ∑ i, logHeight₁ (y i)

def NumberFieldLogHeightCondition_19 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {n : ℕ} (y : Fin (n + 1) → F), y 0 = 1 →
    ∀ i, logHeight₁ (y i) ≤ logHeight y

def NumberFieldLogHeightCondition_25 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (B : ℝ),
    {y : Fin (n + 1) → F | y 0 = 1 ∧ logHeight y ≤ B}.Finite

def PairIsAlgebraicCondition : Prop :=
  ∀ (P : Pair) {N : ℕ} (f : Fin (N + 1) → P.K), f 0 ≠ 0 →
    Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun i : Fin N => f i.succ / f 0)) P.K →
    ∃ (g : MvPolynomial (Fin (P.M + 1)) ℚ) (hf : ∀ i, f i ∈ P.localizationAwayMap g) (c c' : ℝ), aeval P.x g ≠ 0 ∧ 0 < c ∧
      ∀ (F : Type) [Field F] [NumberField F] (φ : P.localizationAwayMap g →ₐ[ℚ] F),
        logHeight (fun i => φ ⟨P.x i, P.subsetAdjoinMemInsertOfMemMem g i⟩) ≤
          c * logHeight (fun i => φ ⟨f i, hf i⟩) + c' * finrank ℚ F

end Arithmetic.V.BoundedDegreeImpl
