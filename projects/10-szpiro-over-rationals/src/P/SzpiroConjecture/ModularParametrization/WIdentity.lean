module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

public section

namespace Corollaries

open PowerSeries

variable {A : Type} [CommRing A]

private noncomputable def corollariesInProof_366 (W : WeierstrassCurve A) (t w : A⟦X⟧) : A⟦X⟧ :=
  t ^ 3 + C W.a₁ * t * w + C W.a₂ * t ^ 2 * w + C W.a₃ * w ^ 2 + C W.a₄ * t * w ^ 2 +
    C W.a₆ * w ^ 3

private lemma constantCoeffEqZero_13 (W : WeierstrassCurve A) {t w : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) :
    constantCoeff (corollariesInProof_366 W t w) = 0 := by
  simp [corollariesInProof_366, ht, hw]

private lemma powDvdSub_16 (W : WeierstrassCurve A) {t w w' : A⟦X⟧} {n : ℕ}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (h : X ^ n ∣ w - w') : X ^ (n + 1) ∣ corollariesInProof_366 W t w - corollariesInProof_366 W t w' := by
  have hg : X ∣ C W.a₁ * t + C W.a₂ * t ^ 2 + C W.a₃ * (w + w') + C W.a₄ * t * (w + w') +
      C W.a₆ * (w ^ 2 + w * w' + w' ^ 2) := by
    rw [X_dvd_iff]
    simp [ht, hw, hw']
  have he : corollariesInProof_366 W t w - corollariesInProof_366 W t w' = (w - w') * (C W.a₁ * t + C W.a₂ * t ^ 2 +
      C W.a₃ * (w + w') + C W.a₄ * t * (w + w') + C W.a₆ * (w ^ 2 + w * w' + w' ^ 2)) := by
    simp only [corollariesInProof_366]
    ring
  rw [he, pow_succ]
  exact mul_dvd_mul h hg

private lemma valueEqZero_278 {φ : A⟦X⟧} (h : ∀ n : ℕ, X ^ n ∣ φ) : φ = 0 := by
  ext m
  rw [map_zero]
  exact (X_pow_dvd_iff.mp (h (m + 1))) m (Nat.lt_succ_self m)

private lemma constantCoeffEqZero_14 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) : constantCoeff ((corollariesInProof_366 W t)^[k] 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact constantCoeffEqZero_13 W ht ih

private lemma powDivisibility_95 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ (corollariesInProof_366 W t)^[k + 1] 0 - (corollariesInProof_366 W t)^[k] 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := powDvdSub_16 W ht (constantCoeffEqZero_14 W ht (k + 1))
      (constantCoeffEqZero_14 W ht k) ih
    simpa only [Function.iterate_succ_apply'] using h

private lemma powDivisibility_29 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) {k m : ℕ} (injRingHom : k ≤ m) :
    X ^ k ∣ (corollariesInProof_366 W t)^[m] 0 - (corollariesInProof_366 W t)^[k] 0 := by
  induction m, injRingHom using Nat.le_induction with
  | base => simp
  | succ m injRingHom ih =>
    have hs : (corollariesInProof_366 W t)^[m + 1] 0 - (corollariesInProof_366 W t)^[k] 0 =
        ((corollariesInProof_366 W t)^[m + 1] 0 - (corollariesInProof_366 W t)^[m] 0) +
          ((corollariesInProof_366 W t)^[m] 0 - (corollariesInProof_366 W t)^[k] 0) := by ring
    rw [hs]
    exact dvd_add ((pow_dvd_pow X injRingHom).trans (powDivisibility_95 W ht m)) ih

private noncomputable def powerSeriesCoeff_10 (W : WeierstrassCurve A) (t : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n => coeff n ((corollariesInProof_366 W t)^[n + 1] 0)

private lemma powDivisibility_73 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) (k : ℕ) :
    X ^ k ∣ powerSeriesCoeff_10 W t - (corollariesInProof_366 W t)^[k] 0 := by
  rw [X_pow_dvd_iff]
  intro m hm
  have h := X_pow_dvd_iff.mp (powDivisibility_29 W ht (Nat.succ_le_of_lt hm)) m
    (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h
  rw [map_sub, powerSeriesCoeff_10, coeff_mk, ← h, sub_self]

private lemma constantCoeffEqZero_15 (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : constantCoeff (powerSeriesCoeff_10 W t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, powerSeriesCoeff_10, coeff_mk,
    coeff_zero_eq_constantCoeff_apply]
  exact constantCoeffEqZero_14 W ht 1

private lemma subEqZeroPowDivisibilityEq (W : WeierstrassCurve A) {t : A⟦X⟧}
    (ht : constantCoeff t = 0) : corollariesInProof_366 W t (powerSeriesCoeff_10 W t) = powerSeriesCoeff_10 W t := by
  rw [← sub_eq_zero]
  refine valueEqZero_278 fun n => ?_
  have h₁ := powDvdSub_16 W ht (constantCoeffEqZero_15 W ht)
    (constantCoeffEqZero_14 W ht n) (powDivisibility_73 W ht n)
  have h₂ := powDivisibility_73 W ht (n + 1)
  rw [Function.iterate_succ_apply'] at h₂
  have hs : corollariesInProof_366 W t (powerSeriesCoeff_10 W t) - powerSeriesCoeff_10 W t =
      (corollariesInProof_366 W t (powerSeriesCoeff_10 W t) - corollariesInProof_366 W t ((corollariesInProof_366 W t)^[n] 0)) -
        (powerSeriesCoeff_10 W t - corollariesInProof_366 W t ((corollariesInProof_366 W t)^[n] 0)) := by ring
  rw [hs]
  exact (pow_dvd_pow X (Nat.le_succ n)).trans (dvd_sub h₁ h₂)

private lemma wIdentity_50 (W : WeierstrassCurve A) {t w w' : A⟦X⟧}
    (ht : constantCoeff t = 0) (hw : constantCoeff w = 0) (hw' : constantCoeff w' = 0)
    (hf : w = corollariesInProof_366 W t w) (hf' : w' = corollariesInProof_366 W t w') : w = w' := by
  rw [← sub_eq_zero]
  refine valueEqZero_278 fun n => ?_
  induction n with
  | zero => simp
  | succ n ih =>
    have h := powDvdSub_16 W ht hw hw' ih
    rwa [← hf, ← hf'] at h

theorem wIdentity_35 : WeierstrassCurveConstantCoeff := by
  intro A _ W t ht
  refine ⟨powerSeriesCoeff_10 W t, ⟨ht, constantCoeffEqZero_15 W ht,
    (subEqZeroPowDivisibilityEq W ht).symm⟩, ?_⟩
  rintro w ⟨-, hw, hf⟩
  exact wIdentity_50 W ht hw (constantCoeffEqZero_15 W ht) hf
    (subEqZeroPowDivisibilityEq W ht).symm

end Corollaries
