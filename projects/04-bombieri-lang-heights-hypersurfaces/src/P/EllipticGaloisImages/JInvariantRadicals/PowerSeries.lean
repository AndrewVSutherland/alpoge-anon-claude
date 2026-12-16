module
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section

namespace Corollaries

open PowerSeries

variable {A : Type*} [CommRing A]

noncomputable def powerSeries_32 (u : (PowerSeries A)ˣ) : PowerSeries A :=
  X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)

theorem derivativeInProof_13 (u : (PowerSeries A)ˣ) :
    X * derivative (R := A) (u : PowerSeries A) = (u : PowerSeries A) * powerSeries_32 u := by
  have h := u.mul_inv
  rw [powerSeries_32]
  rw [mul_comm (u : PowerSeries A), mul_assoc, u.inv_mul, mul_one]

theorem powerSeriesIdentity_47 (u v : (PowerSeries A)ˣ) : powerSeries_32 (u * v) = powerSeries_32 u + powerSeries_32 v := by
  have hu := u.mul_inv
  have hvImpl := v.mul_inv
  simp only [powerSeries_32, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    _ = X * derivative (R := A) (v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) +
        X * derivative (R := A) (u : PowerSeries A) * ((u⁻¹ : (PowerSeries A)ˣ) : PowerSeries A) *
          ((v : PowerSeries A) * ((v⁻¹ : (PowerSeries A)ˣ) : PowerSeries A)) := by ring
    _ = _ := by rw [hu, hvImpl, mul_one, mul_one, add_comm]

private theorem powerSeriesEqZero_3 : powerSeries_32 (1 : (PowerSeries A)ˣ) = 0 := by
  simp [powerSeries_32]

private noncomputable def powerSeriesMultiplicative : (PowerSeries A)ˣ →* Multiplicative (PowerSeries A) where
  toFun u := Multiplicative.ofAdd (powerSeries_32 u)
  map_one' := by rw [powerSeriesEqZero_3, ofAdd_zero]
  map_mul' u v := by rw [powerSeriesIdentity_47, ofAdd_add]

theorem powerSeriesIdentity_72 (u : (PowerSeries A)ˣ) (e : ℤ) :
    powerSeries_32 (u ^ e) = C (e : A) * powerSeries_32 u := by
  have h := map_zpow (powerSeriesMultiplicative (A := A)) u e
  change Multiplicative.ofAdd (powerSeries_32 (u ^ e)) = Multiplicative.ofAdd (powerSeries_32 u) ^ e at h
  rw [← ofAdd_zsmul] at h
  rw [Multiplicative.ofAdd.injective h, zsmul_eq_mul, map_intCast]

theorem powerSeriesIdentity_36 {ι : Type*} (s : Finset ι) (u : ι → (PowerSeries A)ˣ) (e : ι → ℤ) :
    powerSeries_32 (∏ i ∈ s, u i ^ e i) = ∑ i ∈ s, C (e i : A) * powerSeries_32 (u i) := by
  have h := map_prod (powerSeriesMultiplicative (A := A)) (fun i => u i ^ e i) s
  change Multiplicative.ofAdd (powerSeries_32 (∏ i ∈ s, u i ^ e i)) =
    ∏ i ∈ s, Multiplicative.ofAdd (powerSeries_32 (u i ^ e i)) at h
  rw [← ofAdd_sum] at h
  rw [Multiplicative.ofAdd.injective h]
  exact Finset.sum_congr rfl fun i _ => powerSeriesIdentity_72 (u i) (e i)

end Corollaries
