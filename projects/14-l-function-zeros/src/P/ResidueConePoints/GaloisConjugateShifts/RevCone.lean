module

public import P.ResidueConePoints.GaloisConjugateShifts.FoundationsLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.SliceRevTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

open Classical in
theorem revCone {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (hIcoInclusion : ∀ t, ArtinLSeriesCondition_3 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (derivationAlgebraicClosure : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (hknImpl : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ univFilter_18 k r D (64 * k) → A x τ = matrixOfApply f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ univFilter_18 k r D (64 * k) → τ' ≠ τ →
      A x τ' = MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ univFilter_18 k r D (64 * k) →
      A x τ' = MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k)
        (artinLSeries_7 (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, ZeroFreeHalfPlane.Cone.finrankZMod p n
        (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : rangeFilter_8 (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [rangeFilter_8]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hallImpl
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := hallImpl _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ ZeroFreeHalfPlane.Cone.finrankZMod p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hself : ∀ a : ℕ → ℝ → ℝ≥0, ZeroFreeHalfPlane.Cone.finrankZMod p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [ArithmeticProofFramework.PrimePowerModules.hasSumGtSum]
  have htermImpl : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      ZeroFreeHalfPlane.Cone.finrankZMod p n (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        ZeroFreeHalfPlane.Cone.finrankZMod p n (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ univFilter_18 k r D (64 * k)
    · have hx' := hx
      simp only [univFilter_18, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          sliceInProof_6 f hIcoInclusion hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', hself]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          sliceInProof_8 f hIcoInclusion hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, ZeroFreeHalfPlane.Cone.finrankZMod p n
          (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => htermImpl x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, ZeroFreeHalfPlane.Cone.finrankZMod p n
          (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ rangeIoi_17 : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => ZeroFreeHalfPlane.Cone.finrankZMod p n
          (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (MatrixInProof.of_applyInProof (MatrixInProof.matrixInProof_42 (rangeFilter_8 (slice D (64 * k) (artinLSeries_7 (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (sumMemRange_3 f hIcoInclusion hβ₀ hh hη hr hk y.1 _ hD derivationAlgebraicClosure p n hknImpl).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end ArtinLSeries.GaloisConjugateShifts.SliceRevTheory
