module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.ValuationSubring
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition
open NumberField

theorem matrixGtDet_2 {K : Type} [Field K] [CharZero K] {d p m : ℕ} (aevalEqPolynomial : Fin d → Derivation ℚ K K)
    (h : Fin p → Derivation ℚ K K → K) (c : K) (A : Fin p → Fin m → K) (ℓ : Fin m → K)
    (hh : ∀ i D, h i D = c * ∑ l, A i l * (D (ℓ l) / ℓ l)) (J : Fin d → Fin p) :
    (Matrix.of fun i t => h (J i) (aevalEqPolynomial t)).det = c ^ d * ∑ τ : Fin d → Fin m,
      (∏ i, A (J i) (τ i)) * (Matrix.of fun i t => aevalEqPolynomial t (ℓ (τ i)) / ℓ (τ i)).det := by
  classical
  have mulLeAdd : (fun i t => h (J i) (aevalEqPolynomial t)) = fun i => c • ∑ l, A (J i) l • fun t => aevalEqPolynomial t (ℓ l) / ℓ l := by
    funext i t
    simp [hh, Finset.sum_apply]
  change (Matrix.detRowAlternating (n := Fin d) (R := K)).toMultilinearMap (fun i t => h (J i) (aevalEqPolynomial t)) = _
  rw [mulLeAdd, MultilinearMap.map_smul_univ, MultilinearMap.map_sum, smul_eq_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem mvPolynomialEqAlgebraMap {F : Type} [Field F] [NumberField F] (s : Finset F) :
    ∃ D : ℕ, 0 < D ∧ ∀ (w : FinitePlace F), ∀ x ∈ s, w ((D : F) * x) ≤ 1 := by
  classical
  choose e he hi using fun x : F => isIntegralPos x
  refine ⟨∏ x ∈ s, e x, Finset.prod_pos fun x _ => he x, fun w x hx => ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem e hx
  rw [hq, Nat.cast_mul, mul_comm (e x : F), mul_assoc, map_mul]
  refine mul_le_one₀ ?_ (apply_nonneg _ _) (oneBound_25 w (hi x))
  exact oneBound_25 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (q : ℤ)))

end Corollaries.LogCotangent.CorollariesLogCotangentCondition
