module

public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.GaloisReductionEstimates.EquivariantFamilies.SubmoduleExpIdentityCondition
public import P.ResidueBoxFamilies.GaloisShiftParameters.PowerSeriesCondition
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.FrobeniusWeight

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

def artinLSeries_8 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def ArtinLSeriesCondition_3 (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def icoInProof_2 {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (artinLSeries_8 β₀ η), (∑ t, (f t k : ℝ)) / N

def ArtinLSeriesCondition_7 : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, ArtinLSeriesCondition_3 β₀ η n (f t)) ∧ c₁ * n ≤ icoInProof_2 β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), IndepCondition c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.AtTopMeasureCondition sc ((fun _ => q) α) (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) h η),
        w.GenusTailGtCondition J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              MatrixInProof.wt (MatrixInProof.matrixInProof_42 fun k => f α.1 k - α.2.1) η n 0 (artinLSeries_8 β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def inlInr_24 {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def QuantitativeCondition_3 : Prop :=
  ∀ w₀ : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K Bl : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin Bl → Bool → ℤ → ℕ), 1 ≤ K ∧ (Bl : ℝ) ≤ C * K ∧
      ((K + Bl : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, ArtinLSeriesCondition_3 β₀ η n (g t)) ∧ (∀ t b, ArtinLSeriesCondition_3 β₀ η n (g' t b)) ∧
      c₁ * n ≤ icoInProof_2 β₀ η g ∧
      ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L), w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData →
      ∀ (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), IndepConditionNumberFieldIsGalois w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin Bl,
          w.MulSemiringActionCarrier sc ((fun _ => q) ν) fun τ' => MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (inlInr_24 L g g' τ ν τ')) h η,
        SubmoduleExpIdentityCondition_2 w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin Bl, ∑ τ' : L ≃ₐ[ℚ] L,
              MatrixInProof.wt (MatrixInProof.matrixInProof_42 (inlInr_24 L g g' τ ν τ')) η n 0 (artinLSeries_8 β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section startInProof_2

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def toNatInProof_2 (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def univFilter_10 {N I : ℕ} (η : ℝ) (detEqFromCols : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => detEqFromCols ν = b), polyInProof η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def QuantitativeLogCondition : Prop :=
  ∀ w₀ : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L), w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData → ∀ (sc : UltrafilterTendstoAtTopRepData) (h : ℝ), IndepConditionNumberFieldIsGalois w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (detEqFromCols : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => detEqFromCols ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → detEqFromCols ν = detEqFromCols ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.MulSemiringActionCarrier sc ((fun _ => q) ν) fun τ' =>
        MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (toNatInProof_2 K (start ν) (ψ ν τ'))) h η,
      SubmoduleExpIdentityCondition_2 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, iicRexp (frobeniusWeight L) K₀ (Real.log x) (univFilter_10 L η detEqFromCols start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, rexpInProof (Real.log x) (univFilter_10 L η detEqFromCols start ψ b) +
          ∑ b, (rexpInProof (Real.log x) (univFilter_10 L η detEqFromCols start ψ b) *
              eNNRealLeMetric (Real.log x) (univFilter_10 L η detEqFromCols start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * rexpInProof (Real.log x) (univFilter_10 L η detEqFromCols start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end startInProof_2

end ArtinLSeries
