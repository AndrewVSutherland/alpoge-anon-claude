module
public import P.DiophantineApplications.PowerFreeValueDensities.CorollariesUpdateConditionCondition3

@[expose] public section

namespace Corollaries.PowerFreeValues

private lemma powDvdMvPolynomial_4 (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (hPLeSqrt : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have hclosureImpl : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [hclosureImpl, h0, map_zero])
  rw [hclosureImpl, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have hCLeH : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem hsizeHcount : CorollariesUpdateConditionCondition_13 := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hcountImpl : iccFilter F (arithmeticAbelianHeights_15 0 e H a b) lo hi = 0 := by
    unfold iccFilter
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact powDvdMvPolynomial_4 F hF0 H hsize.2 x p hp (by simpa [arithmeticAbelianHeights_15] using hpz) hdvd
  rw [hcountImpl, Nat.cast_zero]
  positivity

end Corollaries.PowerFreeValues

end
