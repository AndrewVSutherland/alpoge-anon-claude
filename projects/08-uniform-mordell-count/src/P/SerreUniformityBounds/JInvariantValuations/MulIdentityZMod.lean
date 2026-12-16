module
public import P.SerreUniformityBounds.JInvariantValuations.ArithmeticVariantsCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix

private lemma nEqZero_4 {p : ℕ} [Fact p.Prime]
    {J N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : TraceZModCondition J) (hc : N * J = J * N)
    (hd : N.det = 0) : N = 0 := by
  obtain ⟨htrImpl, hns⟩ := hJImpl
  rw [Matrix.trace_fin_two] at htrImpl
  rw [Matrix.det_fin_two] at hd
  have hDMemJ : J.det = J 0 0 * J 1 1 - J 0 1 * J 1 0 := Matrix.det_fin_two J
  have h11Impl : J 1 1 = -J 0 0 := by linear_combination htrImpl
  have hC1Nonneg : J 1 0 ≠ 0 := by
    intro h0
    apply hns (J 0 0)
    rw [hDMemJ, h11Impl, h0]
    ring
  have subNeZero := congrFun (congrFun hc 1) 0
  have mulIdentity_22 := congrFun (congrFun hc 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at subNeZero mulIdentity_22
  rw [h11Impl] at subNeZero
  have hsq : (J 1 0 * N 0 0 - J 0 0 * N 1 0) ^ 2 + J.det * N 1 0 ^ 2 = 0 := by
    rw [hDMemJ, h11Impl]
    linear_combination (J 1 0) ^ 2 * hd - (J 1 0 * N 0 0) * subNeZero + (J 1 0 * N 1 0) * mulIdentity_22
  have hDetPow : N 1 0 = 0 := by
    by_contra hn
    apply hns ((J 1 0 * N 0 0 - J 0 0 * N 1 0) / N 1 0)
    rw [div_pow]
    field_simp
    linear_combination hsq
  rw [hDetPow] at hsq subNeZero mulIdentity_22
  have hCastNonnegIdentity_27 : N 0 0 = 0 := by
    have : (J 1 0 * N 0 0) ^ 2 = 0 := by linear_combination hsq
    exact (mul_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)).resolve_left hC1Nonneg
  have hNonnegativeEqLeMaxLeft : N 0 1 = 0 := by
    have : J 1 0 * N 0 1 = 0 := by linear_combination mulIdentity_22
    exact (mul_eq_zero.mp this).resolve_left hC1Nonneg
  have hDetPow_2 : N 1 1 = 0 := by
    have : J 1 0 * N 1 1 = 0 := by linear_combination subNeZero + J 1 0 * hCastNonnegIdentity_27
    exact (mul_eq_zero.mp this).resolve_left hC1Nonneg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hCastNonnegIdentity_27, hNonnegativeEqLeMaxLeft, hDetPow, hDetPow_2]

private lemma gEqOne_5 {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hJImpl : TraceZModCondition J) (hc : g * J = J * g) (hg : g ^ p = 1) : g = 1 := by
  have cardInProof_126 : (g - 1) * J = J * (g - 1) := by rw [sub_mul, mul_sub, hc, one_mul, mul_one]
  have hpowImpl : (g - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute p (Commute.one_right g), hg, one_pow, sub_self]
  have hdetImpl : (g - 1).det = 0 := by
    have := congrArg Matrix.det hpowImpl
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.mp this
  exact sub_eq_zero.mp (nEqZero_4 hJImpl cardInProof_126 hdetImpl)

private lemma mulIdentity_872 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (ha : g * J = -(J * g)) (hg : g ^ p = 1) :
    g * J = J * g := by
  have hsq : Commute (g ^ 2) J := by
    show g ^ 2 * J = J * g ^ 2
    rw [pow_two, mul_assoc, ha, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
  have hodd : 2 * ((p + 1) / 2) = p + 1 :=
    Nat.two_mul_div_two_of_even ((Fact.out : p.Prime).odd_of_ne_two hp2).add_one
  have hgg : (g ^ 2) ^ ((p + 1) / 2) = g := by rw [← pow_mul, hodd, pow_succ, hg, one_mul]
  have := (hsq.pow_left ((p + 1) / 2)).eq
  rwa [hgg] at this

theorem mulIdentityZMod : PrimeMatrixCondition_19 := by
  intro p _ hp2 J g hJImpl hgJ hg
  rcases hgJ with hc | ha
  · exact gEqOne_5 hJImpl hc hg
  · have hc := mulIdentity_872 hp2 ha hg
    have h2 : (2 : ZMod p) • (J * g) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← hc]
      rw [ha, neg_add_cancel]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have := ZMod.prime_ne_zero p 2 hp2
      simpa using this
    have hMulIdentity_10 : J * g = 0 := (smul_eq_zero.mp h2).resolve_left htwo
    have hDetIdentity_7 : J.det ≠ 0 := by simpa using hJImpl.2 0
    have hDetIdentity_11 : g.det = 0 := by
      have := congrArg Matrix.det hMulIdentity_10
      rw [Matrix.det_mul, Matrix.det_zero] at this
      exact (mul_eq_zero.mp this).resolve_left hDetIdentity_7
    have := congrArg Matrix.det hg
    rw [Matrix.det_pow, hDetIdentity_11, zero_pow (Fact.out : p.Prime).ne_zero, Matrix.det_one] at this
    exact absurd this zero_ne_one

end Arithmetic.Variants.ModularFormHeights
