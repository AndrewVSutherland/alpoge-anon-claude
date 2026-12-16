import P.AbcPolynomialMethod.SubspaceTheoremHeights.ProjectiveVarietiesGeneralTypeCase
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

def NumberFieldAffineHeightCondition_2 : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      affineHeight (μ • x) = affineHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      lhs L T infinitePlaceInProof_42 submoduleZMod_2 (μ • x) = lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeLogHeight x ∧ 0 ≤ affineHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → affineHeight (fun i => x (e i)) ≤ affineHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → affineHeight x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → affineHeight (L r) ≤ formHeight (L r) ∧ formHeight (L r) ≤ listHeight L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (idealAbsNorm T) ∧
      0 ≤ listHeight L ∧ 1 ≤ prodMemF L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

end ExplicitBounds.SubspaceTheorem
