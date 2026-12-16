import Mathlib

set_option autoImplicit false
namespace UniformBounds.EssFiniteTypeIffFgTopIffTheory
open Submodule
variable {Ω R : Type} [Field Ω] [Field R] [Algebra Ω R]

theorem detIdentity_2 {t₁ t₂ t₃ d sz equivPerm topIdentity_2 cardSubmodule xl xA xM bddSigmaLe eB vAddRingChar P G H v o ω : R} (d0 : d ≠ 0) (s0 : topIdentity_2 ≠ 0) (g0Impl : G ≠ 0) (starIdentitySubEqAddNeg : o ≠ 0) (finsuppStrictBound : ω ≠ 0) (e : topIdentity_2 * (H * G) = eB * vAddRingChar * o) :
    t₁ * t₂ * t₃ * (sz * equivPerm) * (cardSubmodule * xl * xA * xM * bddSigmaLe) * v / (o * ω) * (P * H * ω) = t₁ * (sz * (t₂ * (cardSubmodule * equivPerm / topIdentity_2 * (xl * vAddRingChar) * (xA * eB * (xM * P / (d * G))) * v * bddSigmaLe))) * (t₃ * d) := by
  have a : (o * ω)⁻¹ * (H * ω) = topIdentity_2⁻¹ * (eB * vAddRingChar) * ((d * G)⁻¹ * d) := by
    field_simp
    linear_combination e
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  generalize (o * ω)⁻¹ = i₁, topIdentity_2⁻¹ = i₂, (d * G)⁻¹ = i₃ at a ⊢
  linear_combination (t₁ * t₂ * t₃ * sz * equivPerm * cardSubmodule * xl * xA * xM * bddSigmaLe * v * P) * a

theorem powMemSpan {S V : Submodule Ω R} {θ d s topIdentity_2 X E v P G H Y ω : R} {l N m c a q j J A B Q : ℕ} (tr : span Ω {θ} * V ≤ S ^ c) (d0 : d ≠ 0) (m0 : 0 < m) (ha : a = l + 2 + N)
    (hQ : Q = m * (c * a + 1) * j) (hJImpl : J + m * c * q = (m * (c * a + 1) - 1) * j + 1) (hq : m * q ≤ a * j) (hB : B ≤ j) (hA : A + m * (c * a + 1) * q ≤ Q + 1)
    (ms : s ∈ S) (gMemIdeal : X ∈ V) (matrixSumApply : X ^ l * E ∈ V ^ l) (finsuppAntidiagIffDegree : X * s / topIdentity_2 ∈ V) (mv : v ∈ V ^ N) (s0 : topIdentity_2 ≠ 0) (zMod_11 : topIdentity_2 = E * (ω / Y) ^ m) (logInProof_5 : H * G = Y ^ Q)
    (endInProof_4 : X ^ A * E ^ B * (X ^ (m * (c * a + 1) * q) * P / (d * G)) ∈ V ^ A) :
    (θ ^ a * s * X ^ (l + 2) * v / ω) ^ (Q + 1) * (P * H * ω) ∈ (span Ω {θ ^ a} * S * V ^ a) ^ J * span Ω {θ ^ (m * (c * a + 1) * q) * d} := by
  obtain ⟨finsuppStrictBound, y0Impl⟩ := div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (zMod_11.symm.trans_ne s0)))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero m0.ne'
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨w', hw⟩ := Nat.exists_eq_add_of_le (hB.trans (Nat.le_mul_of_pos_left j (c * a).succ_pos))
  rw [show (m + 1) * (c * a + 1) - 1 = m * (c * a + 1) + c * a from Nat.sub_eq_of_eq_add (by ring)] at hJImpl
  rw [Nat.succ_eq_add_one] at hw
  generalize hM : (m + 1) * (c * a + 1) * q = M at *
  have eQImpl : Q = (m + 1) * (B + w') := by rw [hQ, mul_assoc, hw]
  have finiteIndexInProof_19 : J = m * (B + w') + 1 + c * r := by
    zify at hJImpl hr hw ⊢
    linear_combination hJImpl + m * hw + c * hr
  have epImpl : Q + 1 = m * (B + w') + 1 + (B + w') := by rw [eQImpl]; ring
  have hConeEquiv : a * (Q + 1) = a * J + r + M := by
    zify at finiteIndexInProof_19 epImpl hr hw hM ⊢
    linear_combination a * epImpl - a * finiteIndexInProof_19 - a * hw + (c * a + 1) * hr + hM
  obtain ⟨n, hn⟩ : ∃ n, (l + 2) * (Q + 1) = B + w' + l * w' + A + M + n := Nat.exists_eq_add_of_le (by
    have : w' ≤ Q + 1 := by omega
    nlinarith [Nat.mul_le_mul_left l this, Nat.zero_le (m * (B + w'))])
  have eVImpl : r + a * J = B + w' + l * w' + A + N * (Q + 1) + n := by
    zify at hConeEquiv hn ha ⊢
    linear_combination hn - hConeEquiv + (Q + 1) * ha
  have e₁ : (θ ^ a) ^ (Q + 1) = (θ ^ a) ^ J * θ ^ r * θ ^ M := by rw [← pow_mul, hConeEquiv, pow_add, pow_add, pow_mul]
  have e₃ : (X ^ (l + 2)) ^ (Q + 1) = X ^ (B + w') * (X ^ l) ^ w' * X ^ A * X ^ M * X ^ n := by rw [← pow_mul, hn, pow_add, pow_add, pow_add, pow_add _ (B + w'), pow_mul]
  have e₅ : topIdentity_2 ^ (B + w') * (H * G) = E ^ B * E ^ w' * ω ^ Q := by
    rw [logInProof_5, zMod_11, mul_pow, ← pow_mul, ← eQImpl, div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero Q y0Impl), pow_add]
  have hTopIdentityEqBy : (X * s / topIdentity_2) ^ (B + w') * (X ^ l * E) ^ w' * (X ^ A * E ^ B * (X ^ M * P / (d * G))) * v ^ (Q + 1) * X ^ n ∈ V ^ (r + a * J) := by
    rw [eVImpl, pow_add V, pow_add V, pow_add V, pow_add V (B + w'), pow_mul V, pow_mul V]
    exact mul_mem_mul (mul_mem_mul (mul_mem_mul (mul_mem_mul (pow_mem_pow _ finsuppAntidiagIffDegree _) (pow_mem_pow _ matrixSumApply _)) endInProof_4) (pow_mem_pow _ mv _)) (pow_mem_pow _ gMemIdeal _)
  have le : span Ω {θ} ^ r * V ^ (r + a * J) ≤ (S ^ c) ^ r * V ^ (a * J) := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    exact mul_le_mul' (pow_le_pow_left' tr r) le_rfl
  have eT : (span Ω {θ ^ a} * S * V ^ a) ^ J = span Ω {θ ^ a} ^ J * (S ^ (m * (B + w') + 1) * ((S ^ c) ^ r * V ^ (a * J))) := by
    rw [mul_pow, mul_pow, ← pow_mul V, ← pow_mul S, ← mul_assoc (S ^ _), ← pow_add, ← finiteIndexInProof_19, mul_assoc]
  rw [div_pow, mul_pow, mul_pow] at hTopIdentityEqBy
  rw [eT, div_pow, mul_pow, mul_pow, mul_pow, e₁, e₃, pow_succ ω, show s ^ (Q + 1) = s ^ (m * (B + w') + 1) * s ^ (B + w') by rw [epImpl, pow_add],
    detIdentity_2 d0 (pow_ne_zero _ s0) (right_ne_zero_of_mul (logInProof_5.trans_ne (pow_ne_zero Q y0Impl))) (pow_ne_zero Q finsuppStrictBound) finsuppStrictBound e₅]
  exact mul_mem_mul (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) (mul_mem_mul (pow_mem_pow _ ms _)
    (le (mul_mem_mul (pow_mem_pow _ (mem_span_singleton_self _) _) hTopIdentityEqBy)))) (mem_span_singleton_self _)
theorem detLeCard {κ : Type} {P : MvPolynomial κ Ω} {q : ℕ} (l : P.totalDegree < q + 1) {γ : κ →₀ ℕ} (m : γ ∈ P.support) (i : κ) : γ i ≤ q :=
  Nat.lt_succ_iff.1 (((MvPolynomial.monomial_le_degreeOf i m).trans (MvPolynomial.degreeOf_le_totalDegree P i)).trans_lt l)
theorem mvPolynomialEqSupport_5 {κ : Type} [Fintype κ] (P : MvPolynomial κ Ω) (u : κ → R) (n : κ → ℕ) (c : Ω) :
    c • (MvPolynomial.aeval u P * ∏ b, u b ^ n b) = ∑ γ ∈ P.support, (c * P.coeff γ) • ∏ b, u b ^ (γ b + n b) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [pow_add, Finset.prod_mul_distrib, Algebra.smul_def, map_mul]
  ring
theorem valueNeZero_171 {a b q : ℕ} (ha : a ≤ q) (hb : b ≤ q) (n : a ≠ b) : (a + (q - b)) % (q + 1) ≠ q := by
  rcases lt_or_gt_of_ne n with r | r
  · rw [Nat.mod_eq_of_lt] <;> omega
  · rw [Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt] <;> omega
end UniformBounds.EssFiniteTypeIffFgTopIffTheory
