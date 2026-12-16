import P.AbcPolynomialMethod.AuxiliaryPolynomialHouses.Kappa

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace

theorem explicitBoundsIdentity_17 (N q d t u j : ℕ) :
    explicitBounds_18 N q d t u (j + 1) = 4 * (explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t) + 2 + explicitBounds_42 N q d t u := rfl

theorem explicitBoundsIdentity_20 (N q d t u j : ℕ) :
    explicitBounds_30 N q d t u (j + 2) = explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t + (d - 1) * explicitBounds_18 N q d t u
            (j + 1) := rfl

theorem addIdentity_1278 (N q d t u : ℕ) (hd : 1 ≤ d) :
    (explicitBounds_42 N q d t u : ℝ) = 2 * N * ((u : ℝ) + 1) * ((d : ℝ) * (explicitBounds_8 N q d t * ((2 * kappa11 N q d t +
      1 / (2 * eD N q d t)) * eD N q d t + 2 * kappa11 N q d t) + explicitBounds_25 N q d t * N)) := by
  have he : 0 < eD N q d t := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have heImpl : (eD N q d t : ℝ) ≠ 0 := by positivity
  simp only [explicitBounds_42]; push_cast; field_simp; ring

theorem explicitBoundsIdentity_18 (N q d t u j : ℕ) (h' : ℝ) :
    explicitBounds_19 N q d t u h' (j + 1) = (d : ℝ) * (explicitBounds_8 N q d t * ((2 * kappa11 N q d t + 1 / (2 * eD N q d t)) *
      eD N q d t + 2 * kappa11 N q d t) + explicitBounds_25 N q d t * N) + (1 + 1 / (4 * d)) * h' * explicitBounds_30 N q d t u
          (j + 2) :=
  rfl

theorem addBound_246 (d T A e κ N : ℕ) :
    (0 : ℝ) ≤ (d : ℝ) * (T * ((2 * A + 1 / (2 * e)) * e + 2 * A) + κ * N) := by
  positivity

theorem addBound_456 (N q d t u : ℕ) : (u + 1) * N ≤ primeWittVector N q d t u := by
  unfold primeWittVector
  refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by norm_num : 2 ≤ 8))
  rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)

theorem addLeMul_14 {d N u h' X γ E κ G K : ℝ} (hd : 1 ≤ d) (hValueNonneg_24 : 0 ≤ γ) (hE0 : 0 ≤ E + κ)
    (hG : G = 4 * (E + κ) + 2 + 2 * N * (u + 1) * γ) (hNu : 1 ≤ N * (u + 1) * h') (hLe_64 : 1 / K ≤ h')
    (listHeightLog : 0 < h') (hX : (d - 1 / 4) * h' ≤ X) :
    γ + (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) + 1 / K ≤ G * X := by
  have hG0Impl : 0 ≤ G := by rw [hG]; nlinarith
  have hw : (1 + 1 / (4 * d)) * (d - 1) = d - 1 / 4 - 1 / 2 - 1 / (4 * d) := by
    field_simp; ring
  have hc : 1 + 1 / (4 * d) ≤ 2 := by
    have : 1 / (4 * d) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have e1 : (1 + 1 / (4 * d)) * h' * (E + κ + (d - 1) * G) =
      (1 + 1 / (4 * d)) * (h' * (E + κ)) + (d - 1 / 4 - 1 / 2 - 1 / (4 * d)) * (h' * G) := by
    rw [← hw]; ring
  have e2 : h' * G = 4 * (h' * (E + κ)) + 2 * h' + 2 * (N * (u + 1) * h') * γ := by rw [hG]; ring
  have e3Impl : γ ≤ (N * (u + 1) * h') * γ := le_mul_of_one_le_left hValueNonneg_24 hNu
  have e4 : (1 + 1 / (4 * d)) * (h' * (E + κ)) ≤ 2 * (h' * (E + κ)) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have e5 : 0 ≤ 1 / (4 * d) * (h' * G) := by
    have : 0 ≤ h' * G := by positivity
    positivity
  have e6 : G * ((d - 1 / 4) * h') ≤ G * X := mul_le_mul_of_nonneg_left hX hG0Impl
  rw [e1]
  nlinarith [e2, e3Impl, e4, e5, e6, hLe_64]

theorem hNHd : ExplicitBoundsCondition_19 := by
  intro N q d t u h' x J hN hd hJImpl hh _ hx j hj1 _
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (0 : ℝ) < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have listHeightLog : 0 < h' := by nlinarith
  have hNu : 1 ≤ (N : ℝ) * ((u : ℝ) + 1) * h' := by nlinarith
  have hK : ((u : ℝ) + 1) * N ≤ primeWittVector N q d t u := by exact_mod_cast addBound_456 N q d t u
  have hKpImpl : (0 : ℝ) < primeWittVector N q d t u := by nlinarith
  have hLe_64 : 1 / (primeWittVector N q d t u : ℝ) ≤ h' := by
    rw [div_le_iff₀ hKpImpl]; nlinarith [mul_le_mul_of_nonneg_left hK listHeightLog.le]
  have hxJ : ((d : ℝ) - 1 / 4) * h' ≤ x / J := by rw [le_div_iff₀ hJImpl]; exact hx
  have hMulEqJ : (explicitBounds_30 N q d t u (j + 2) : ℝ) =
      explicitBounds_30 N q d t u (j + 1) + explicitBounds_25 N q d t + ((d : ℝ) - 1) * explicitBounds_18 N q d t u (j + 1) := by
    rw [explicitBoundsIdentity_20]; push_cast [Nat.cast_sub hd]; ring
  have hOneLeMul_4 : (explicitBounds_18 N q d t u (j + 1) : ℝ) =
      4 * ((explicitBounds_30 N q d t u (j + 1) : ℝ) + explicitBounds_25 N q d t) + 2 + explicitBounds_42 N q d t u := by
    rw [explicitBoundsIdentity_17]; push_cast; ring
  rw [addIdentity_1278 N q d t u hd] at hOneLeMul_4
  refine ⟨?_, ?_⟩
  · rw [explicitBoundsIdentity_18]
    exact add_nonneg (addBound_246 _ _ _ _ _ _)
        (mul_nonneg (mul_nonneg (by positivity) listHeightLog.le) (Nat.cast_nonneg _))
  · rw [explicitBoundsIdentity_18, hMulEqJ]
    exact addLeMul_14 hd' (addBound_246 _ _ _ _ _ _)
        (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (hOneLeMul_4.trans (by ring)) hNu hLe_64 listHeightLog hxJ

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial
