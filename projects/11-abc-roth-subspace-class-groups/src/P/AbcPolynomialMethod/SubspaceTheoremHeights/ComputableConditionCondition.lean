import P.AbcPolynomialMethod.SubspaceTheoremHeights.ArithmeticRoth
import P.EffectiveHeightBounds.KappaConstants.Kappa3
import P.EffectiveHeightBounds.FormHeights.ComputableComputableCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def NumberFieldFinrankCondition_142 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCondition L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (idealAbsNorm T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (logDiscr_5 K h₁ + S₀) ≤ h →
      affineHeight (dimInProof_4 (castLEInProof x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def ArithmeticRothCondition_7 : Prop :=
  ∀ (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ), NumberFieldFinrankCondition_25 IsUnitSubmonoidCondition → NumberFieldFinrankCondition_31 C₃ →
    NumberFieldFinrankCondition_38 finitePlace_24 → MatrixMatrixCondition_4 → AbsoluteValueMatrixCondition_4 → AbsoluteValueMaxCondition_2 →
        NumberFieldLinearIndependent → NumberFieldFinrankCondition_142 (kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24)

def arithmeticRoth_21 (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def ComputableConditionArithmeticRoth : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ), NumberFieldFinitePlaceCondition_6 →
    NumberFieldFinrankCondition_31 C₃ → NumberFieldFinrankCondition_32 C₇ → NumberFieldSubmoduleCondition_2 → NumberFieldSubmoduleCondition_4 →
        NumberFieldFinrankCondition_47 Cₛ → NumberFieldFinrankCondition_41 naturalInProof_49 →
    NumberFieldFinrankCondition_142 G → ComputableCondition_11 (kappa38 G C₃ C₇ Cₛ naturalInProof_49) arithmeticRoth_21

def NumberFieldSubmoduleCondition_12 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    ProjectiveVarietiesGeneralTypeCase (succInProof (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ NoVanishingSubsum x

def ComputableConditionCondition_2 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ), NumberFieldFinitePlaceCondition_6 →
    NumberFieldFinrankCondition_31 C₃ → NumberFieldFinrankCondition_32 C₇ → NumberFieldFinrankCondition_41 naturalInProof_49 → NumberFieldFinrankCondition_142 G →
        NumberFieldSubmoduleCondition_12 →
    ComputableCondition_6 fun n d t => kappa38 G C₃ C₇ (fun _ _ _ => 0) naturalInProof_49 n (n + 1) d t

end ExplicitBounds.SubspaceTheorem
