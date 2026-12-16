module
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.PadicAlgCl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FilterExpCondition
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

def logInProof_3 (η : ℝ) : ℤ := ⌈Real.log 1.8 / η⌉

def AddMonoidAlgebraCondition (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 0 ≤ k ∧ Real.exp ((k + 1) * η) ≤ 1.8

def ExpCondition_14 (c : ℝ) (n : ℕ) (η : ℝ) {Λ : Type} (f : Λ → ℤ → ℕ) : Prop :=
  (∀ ℓ (k : ℤ), 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η) → Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400) →
      c * n ≤ f ℓ k) ∧
    ∀ ℓ (k : ℤ), f ℓ k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

def artinLSeries_10 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℤ → ℕ := fun k => f α.1 k + α.2 - m

def matrixInProof_106 (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : MatrixInProof := MatrixInProof.matrixInProof_42 (artinLSeries_10 m f α)

def matrixOfApply_3 (h η : ℝ) (m : ℕ) {Λ : Type} (f : Λ → ℤ → ℕ) (α : Λ × Fin (m + 1)) : ℕ → ℝ → ℝ≥0 :=
  (matrixInProof_106 m f α).of_applyInProof h η

def artinLSeries_13 (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : ℕ := 2 ^ e α.2

instance (m : ℕ) {Λ : Type} (e : ℕ → ℕ) (α : Λ × Fin (m + 1)) : NeZero (artinLSeries_13 m e α) :=
  ⟨pow_ne_zero _ two_ne_zero⟩

def matrixMatrix_3 (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E : ℝ) : ℝ :=
  h * ∑ α : Λ × Fin (m + 1), MatrixInProof.wt (matrixInProof_106 m f α) η m 0 (logInProof_3 η) * e α.2 * Real.log 2 +
    h * Fintype.card (Λ × Fin (m + 1)) * E

abbrev MvPolynomialMatrixCarrier_2 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε : ℝ) : Type :=
  mvPolynomialInProof_2 w sc h η (matrixInProof_106 m f) (artinLSeries_13 m e) (matrixMatrix_3 h η m f e E)
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) o ε

abbrev MvPolynomialMatrixCarrier_3 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (A : ℝ≥0) (D R o ε : ℝ) : Type :=
  mvPolynomialInProof_2 w sc h η (matrixInProof_119 A (matrixInProof_106 m f)) (artinLSeries_13 m e) D R o ε

def ArtinLSeriesCondition_4 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) (E ρ o ε lo U δ : ℝ) : Prop :=
  ∃ S : MvPolynomialMatrixCarrier_2 w sc h η m f e E ρ o ε, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (matrixOfApply_3 h η m f) S.y lo U δ

end ArtinLSeries.FilterExpCondition
