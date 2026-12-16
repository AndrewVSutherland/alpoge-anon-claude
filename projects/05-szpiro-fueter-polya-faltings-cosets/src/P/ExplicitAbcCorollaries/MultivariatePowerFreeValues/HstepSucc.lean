module
public import P.ExplicitAbcCorollaries.MultivariatePowerFreeValues.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries

open Finset

private lemma valueNeZero_334 {n s : ℕ}
    {G : Fin s → MvPolynomial (Fin n) ℤ} (hG : MvPolynomialCastRingHomCondition G) : ∃ j, G j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have h0 : IsUnit (0 : MvPolynomial (Fin n) ℚ) := hG 0 fun i => by simp [h i]
  exact not_isUnit_zero h0

private lemma coeffMvPolynomial : MvPolynomialIccPrimeCondition 0 := by
  intro s G hG η _
  obtain ⟨j, hj⟩ := valueNeZero_334 hG
  set c : ℤ := (G j).coeff 0 with hc
  have hc0 : c ≠ 0 := by
    intro h
    apply hj
    rw [MvPolynomial.eq_C_of_isEmpty (G j), ← hc, h, map_zero]
  have heval : ∀ x : Fin 0 → ℤ, MvPolynomial.eval x (G j) = c := by
    intro x
    rw [MvPolynomial.eq_C_of_isEmpty (G j), MvPolynomial.eval_C]
  refine ⟨(c.natAbs : ℝ) + 1, fun z hz => ⟨0, fun X _ a b _ => ?_⟩⟩
  have hz0Impl : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  by_cases hcountImpl : iccPrime G z a b = 0
  · rw [hcountImpl, Nat.cast_zero]
    positivity
  · classical
    have hNeInProof : (filter (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
        ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (G i)) (Icc a b)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hcountImpl
      unfold iccPrime
      convert congrArg Finset.card h
      simp
    obtain ⟨x, hx⟩ := hNeInProof
    obtain ⟨_, p, _, hPowEqPolynomial_2, hdvd⟩ := Finset.mem_filter.1 hx
    have hpc : (p : ℤ) ∣ c := heval x ▸ hdvd j
    have hpleImpl : p ≤ c.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 hpc)
    have hzcImpl : (z : ℝ) ≤ c.natAbs := by exact_mod_cast (hPowEqPolynomial_2.trans_le hpleImpl).le
    have infinitePlaceInProof_41 : 1 ≤ ((c.natAbs : ℝ) + 1) / z := by
      rw [le_div_iff₀ hz0Impl]
      linarith
    have hle : (iccPrime G z a b : ℝ) ≤ #(Icc a b) := by
      unfold iccPrime
      exact_mod_cast Finset.card_filter_le _ _
    calc (iccPrime G z a b : ℝ) ≤ #(Icc a b) := hle
      _ = 1 * #(Icc a b) := (one_mul _).symm
      _ ≤ ((c.natAbs : ℝ) + 1) / z * #(Icc a b) :=
        mul_le_mul_of_nonneg_right infinitePlaceInProof_41 hcard0

theorem hstepSucc_2 : CorollariesCondition_71 := by
  intro hstepImpl n
  induction n with
  | zero => exact coeffMvPolynomial
  | succ n ih => exact hstepImpl n ih

end Corollaries
