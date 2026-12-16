module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix

private lemma powEqZero_24 {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have toIntegerInProof : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hNeInProof : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have hprodImpl : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination toIntegerInProof
  rcases mul_eq_zero.1 hprodImpl with h | h
  · exact absurd (sub_eq_zero.1 h) hNeInProof
  · exact h

private lemma valueNeZero_403 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) :
    J 1 0 ≠ 0 := by
  intro hc
  have htrImpl : J 1 1 = -J 0 0 := by
    have := hJImpl.1
    rw [trace_fin_two] at this
    linear_combination this
  apply hJImpl.2 (J 0 0)
  rw [det_fin_two, hc, htrImpl]
  ring

private lemma gEqAdd_2 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := valueNeZero_403 hJImpl
  have htrImpl : J 1 1 = -J 0 0 := by
    have := hJImpl.1
    rw [trace_fin_two] at this
    linear_combination this
  have mulIdentity_22 := congrFun (congrFun hcomm 0) 0
  have subNeZero := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at mulIdentity_22 subNeZero
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination mulIdentity_22
  · linear_combination subNeZero

private lemma mulEqDet_8 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (htrImpl : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h11Impl : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at htrImpl
    linear_combination htrImpl
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, h11Impl] <;> ring

private lemma detIdentity_58 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (htrImpl : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have h11Impl : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at htrImpl
    linear_combination htrImpl
  simp [det_fin_two, h11Impl]
  ring

private lemma powEqDet_5 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (htrImpl : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have hJJ := mulEqDet_8 htrImpl
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, hJJ, mul_assoc]
  module

theorem hcommPowTwo : PrimeMatrixCondition_14 := by
  intro p _ hp J g hJImpl hdetImpl hLtInProof_10 toIntegerInProof
  have hcomm : g * J = J * g := by
    rcases hLtInProof_10 with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, toIntegerInProof, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := gEqAdd_2 hJImpl hcomm
  rw [powEqDet_5 hJImpl.1] at toIntegerInProof
  rw [detIdentity_58 hJImpl.1] at hdetImpl
  have hc := valueNeZero_403 hJImpl
  have mulIdentity_22 := congrFun (congrFun toIntegerInProof 0) 0
  have subNeZero := congrFun (congrFun toIntegerInProof 1) 0
  simp at mulIdentity_22 subNeZero
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := subNeZero.resolve_right hc
  rw [hQ, zero_mul, add_zero] at mulIdentity_22
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * hdetImpl + mulIdentity_22
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := powEqZero_24 hp
    apply hJImpl.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end Arithmetic.Variants.ModularFormHeights
