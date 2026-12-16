import P.NumberFieldHouses.IntegralPointsAllDegrees.RangeArithmeticCondition

namespace Arithmetic.AllDegreesForm
open NumberField Polynomial ArithmeticProofFramework Arithmetic.D modularFormCard

private theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem hmonoRange : RangeArithmeticCondition := by
  intro B hT hD argumentInProof_14 δ K _ _ i G H hdegImpl hAddBound_17 hH P hP j
  obtain ⟨h0, hmono, hgeImpl, habs, hmul⟩ := hT K
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = ∑ N ∈ Finset.range (δ + 1), B (28 * δ ^ 9) N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (δ + 2) ^ 216 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = (δ + 2) ^ 6 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = q * (S + 1) := ⟨_, rfl⟩
  have onePoint_33 : rangeInProof_9 B δ = 4 * C := by
    simp only [rangeInProof_9]
    rw [← hS, ← hq, hC, mul_assoc]
  have hpq : p ≤ q := by rw [hp, hq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq1Impl : 1 ≤ q := by rw [hq]; exact Nat.one_le_pow _ _ (by omega)
  have hcomapImpl : 1 ≤ C := by rw [hC]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hpS : p * S ≤ C := by rw [hC]; exact Nat.mul_le_mul hpq (Nat.le_succ S)
  have hx : (1 : ℝ) ≤ (δ : ℝ) + 2 := by linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have k1Impl : ((δ : ℝ) + 2) ^ 6 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have k2Impl : ((δ : ℝ) + 2) ^ 210 ≤ ((δ : ℝ) + 2) ^ 216 := pow_le_pow_right₀ hx (by norm_num)
  have k3 : (1 : ℝ) ≤ ((δ : ℝ) + 2) ^ 6 := one_le_pow₀ hx
  have k4 : ((δ : ℝ) + 2) ^ 6 * ((δ : ℝ) + 2) ^ 210 = ((δ : ℝ) + 2) ^ 216 := by rw [← pow_add]
  have k5 : (q : ℝ) = ((δ : ℝ) + 2) ^ 216 := by rw [hq, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  have k6 : (p : ℝ) = ((δ : ℝ) + 2) ^ 6 := by rw [hp, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  obtain ⟨N, hN, G', α, β, lam, hdata, hDenLeH, hpts⟩ := hD δ K i G H hdegImpl hAddBound_17 hH
  have hptImpl := hpts P hP j
  rw [onePoint_33]
  generalize ((δ : ℝ) + 2) ^ 6 = a at *
  generalize ((δ : ℝ) + 2) ^ 210 = c at *
  generalize ((δ : ℝ) + 2) ^ 216 = e at *
  clear hp hq
  have hH0 : 0 ≤ H := (valueNonneg_2 _).trans (hH 0)
  have hL : 0 ≤ Real.log (Module.finrank ℚ K) := Real.log_natCast_nonneg _
  have hE : 0 ≤ cfInProof_2 K := add_nonneg (by linarith) (by linarith)
  have hCE : (C : ℝ) * cfInProof_2 K ≤ sizeMvPolynomial C K := by simpa [cfInProof_2] using habs C 1 hcomapImpl
  have hCt : (C : ℝ) ≤ sizeMvPolynomial C K := hgeImpl C
  have h4 : (4 : ℝ) * sizeMvPolynomial C K ≤ sizeMvPolynomial (4 * C) K := by exact_mod_cast hmul C 4
  have hCardIdentity_35 : ((4 * C : ℕ) : ℝ) = 4 * (C : ℝ) := by push_cast; ring
  rw [hCardIdentity_35]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have subfieldInvFun : (C : ℝ) = e * (S + 1) := by rw [hC, ← k5]; push_cast; ring
  have he1 : (1 : ℝ) ≤ e := by rw [← k5]; exact_mod_cast hq1Impl
  have heC : e ≤ C := by rw [subfieldInvFun]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hCLeH_2 : (C : ℝ) * H ≤ 4 * C * H := by
    have : 0 ≤ (C : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hH0
    linarith
  rcases hptImpl with finsuppSingle_53 | ⟨s, t, hst, hEvalGtElim⟩
  · have a1 : c * H ≤ C * H := mul_le_mul_of_nonneg_right (k2Impl.trans heC) hH0
    have a2 : c * cfInProof_2 K ≤ C * cfInProof_2 K := mul_le_mul_of_nonneg_right (k2Impl.trans heC) hE
    have a3 : c * (H + cfInProof_2 K) = c * H + c * cfInProof_2 K := by ring
    linarith
  have httImpl := argumentInProof_14 (28 * δ ^ 9) N K G' α β lam hdata s t hst
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = B (28 * δ ^ 9) N := ⟨_, rfl⟩
  rw [← hb] at httImpl
  have hbSImpl : b ≤ S := by
    rw [hb, hS]
    exact Finset.single_le_sum (f := fun N => B (28 * δ ^ 9) N) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  have hHmono_10 : (b : ℝ) ≤ S := by exact_mod_cast hbSImpl
  have hb0Impl : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have he0 : (0 : ℝ) ≤ e := by linarith
  have isIntegralInProof_187 : (b : ℝ) * abcStatementLam G' α β lam ≤ b * (c * (H + cfInProof_2 K)) := mul_le_mul_of_nonneg_left hDenLeH hb0Impl
  have hP1 : a * (H + 1 + AbcStatement.ht t) ≤ a * (H + 1 + (b * (c * (H + cfInProof_2 K)) + sizeMvPolynomial b K)) :=
    mul_le_mul_of_nonneg_left (by linarith) ha0
  have hexpImpl : a * (H + 1 + (b * (c * (H + cfInProof_2 K)) + sizeMvPolynomial b K)) =
      (a + e * b) * H + a + e * b * cfInProof_2 K + a * sizeMvPolynomial b K := by rw [← k4]; ring
  have getDInProof_2 : e * b ≤ e * S := mul_le_mul_of_nonneg_left hHmono_10 he0
  have triMapIntCastEq : e * S + e ≤ C := by rw [subfieldInvFun]; linarith
  have logInProof_18 : (a + e * b) * H ≤ C * H := mul_le_mul_of_nonneg_right (by linarith) hH0
  have t1 : a ≤ sizeMvPolynomial C K := by linarith
  have t3Impl : e * b * cfInProof_2 K ≤ sizeMvPolynomial C K :=
    (mul_le_mul_of_nonneg_right (by linarith : e * b ≤ C) hE).trans hCE
  have t2 : a * sizeMvPolynomial b K ≤ sizeMvPolynomial C K := by
    have e1 : a * sizeMvPolynomial b K ≤ a * sizeMvPolynomial S K := mul_le_mul_of_nonneg_left (hmono b S hbSImpl) ha0
    have e2 : (p : ℝ) * sizeMvPolynomial S K ≤ sizeMvPolynomial (p * S) K := hmul S p
    have e3Impl := hmono _ _ hpS
    rw [k6] at e2
    linarith
  linarith

end Arithmetic.AllDegreesForm
