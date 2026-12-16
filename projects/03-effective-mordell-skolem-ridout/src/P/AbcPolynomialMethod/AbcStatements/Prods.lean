module
public import Mathlib

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset Module
open scoped Pointwise Classical

def SumProductImpl : Prop := ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ N₀ : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-η) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-η) < #(A * C)

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

def NumberFieldFinrankCondition_258 : Prop := ∀ (h d : ℕ) (ε : ℝ), 2 ≤ h → 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    c * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

end Corollaries.SumProduct
