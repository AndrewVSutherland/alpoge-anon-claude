import P.ArithmeticHyperbolicity.ModelsAndBlowups.ToAffinePoint
import P.ArithmeticHyperbolicity.ModelsAndBlowups.Subst

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic.ZetaFrameTheory

open Arithmetic.Hyperbolic

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n : ℕ}
  {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {ι : Type}
  {s : ι → K} {S : ι → Polynomial (MvPolynomial (Fin n) k)}

def valuesInProof (Δ : MvPolynomial (Fin n) k) (S : ι → Polynomial (MvPolynomial (Fin n) k)) (p :
    Space n × ℂ) :
    ι → ℂ :=
  fun i => toAffinePoint_14 p (S i) / toAffinePoint_14 p (Polynomial.C Δ)

theorem aevalIdentity_49 (hS : ∀ i, subalgebraMetric ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) k)), subalgebraMetric ξ t P = aeval ξ Δ ^ d * aeval s G ∧
      ∀ p : Space n × ℂ, toAffinePoint_14 p (Polynomial.C Δ) ≠ 0 →
        toAffinePoint_14 p P = toAffinePoint_14 p (Polynomial.C Δ) ^ d * aeval (valuesInProof Δ S p) G := by
  induction G using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, Polynomial.C (C a), ?_, fun p _ => ?_⟩
    · simp [subalgebraMetric]
    · simp [toAffinePoint_14]
  | add G H hG hH =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    obtain ⟨e, Q, hQ, hQ'⟩ := hH
    refine ⟨d + e, Polynomial.C Δ ^ e * P + Polynomial.C Δ ^ d * Q, ?_, fun p hp => ?_⟩
    · rw [← subalgebraMetricIdentity] at hP hQ ⊢
      simp only [map_add, map_mul, map_pow, hP, hQ, subalgebraMetricIdentity, polynomialEqMvPolynomial_2]
      ring
    · simp only [map_add, map_mul, map_pow, hP' p hp, hQ' p hp]
      ring
  | mul_X G i hG =>
    obtain ⟨d, P, hP, hP'⟩ := hG
    refine ⟨d + 1, P * S i, ?_, fun p hp => ?_⟩
    · rw [← subalgebraMetricIdentity] at hP ⊢
      rw [map_mul, hP, subalgebraMetricIdentity, hS, map_mul, aeval_X]
      ring
    · have h : toAffinePoint_14 p (S i) = toAffinePoint_14 p (Polynomial.C Δ) * valuesInProof Δ S p i := by
        simp only [valuesInProof, mul_div_cancel₀ _ hp]
      rw [map_mul, hP' p hp, map_mul, aeval_X, h]
      ring

theorem polynomialEqAeval_27 (hS : ∀ i, subalgebraMetric ξ t (S i) = aeval ξ Δ * s i) (G : MvPolynomial ι k) :
    ∃ d : ℕ, ∀ d' ≥ d, ∃ P : Polynomial (MvPolynomial (Fin n) k), subalgebraMetric ξ t P = aeval ξ Δ ^ d'
        * aeval s G ∧
      ∀ p : Space n × ℂ, toAffinePoint_14 p (Polynomial.C Δ) ≠ 0 →
        toAffinePoint_14 p P = toAffinePoint_14 p (Polynomial.C Δ) ^ d' * aeval (valuesInProof Δ S p) G := by
  obtain ⟨d, P, hP, hP'⟩ := aevalIdentity_49 hS G
  refine ⟨d, fun d' hd => ⟨Polynomial.C Δ ^ (d' - d) * P, ?_, fun p hp => ?_⟩⟩
  · rw [← subalgebraMetricIdentity] at hP ⊢
    rw [map_mul, map_pow, hP, subalgebraMetricIdentity, polynomialEqMvPolynomial_2, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hd]
  · rw [map_mul, map_pow, hP' p hp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]

theorem polynomialNeZero_4 {Z : UniformlyEncardCondition n} (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) {p : Space n × ℂ} (hp : p ∈
    Z.pts) :
    toAffinePoint_14 p (Polynomial.C Δ) ≠ 0 := by
  rw [hZImpl.polynomialEqEval_4]
  exact hp.2

theorem aevalEqZero_29 {Z : UniformlyEncardCondition n} (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z)
    (hS : ∀ i, subalgebraMetric ξ t (S i) = aeval ξ Δ * s i) {G : MvPolynomial ι k} (hG : aeval s G = 0)
    {p : Space n × ℂ} (hp : p ∈ Z.pts) : aeval (valuesInProof Δ S p) G = 0 := by
  obtain ⟨d, P, hP, hP'⟩ := aevalIdentity_49 hS G
  have h0 := hZImpl.valueEqZero_232 (S := P) (by rw [subalgebraMetricIdentity, hP, hG, mul_zero]) hp
  rw [hP' p (polynomialNeZero_4 hZImpl hp)] at h0
  exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (polynomialNeZero_4 hZImpl hp))

theorem detIdentityIdentity_5 {κ : Type} [Fintype κ] (c : ℂ) (v : κ → ℂ) : detIdentity (fun j => c * v j) = ‖c‖ ^
    2 * detIdentity v := by
  simp [detIdentity, mul_pow, Finset.mul_sum]

theorem ptsLeEval {Z : UniformlyEncardCondition n} (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (hB : MvPolynomialPolynomialCondition_2)
    (hS : ∀ i, subalgebraMetric ξ t (S i) = aeval ξ Δ * s i) {κ : Type} [Fintype κ] (F : MvPolynomial ι k)
    (G : κ → MvPolynomial ι k) (hd : DominatesImpl k (fun j => aeval s (G j)) (aeval s F)) :
    ∃ B : ℝ, ∀ p ∈ Z.pts, ‖aeval (valuesInProof Δ S p) F‖ ^ 2 ≤ B * detIdentity fun j => aeval (valuesInProof Δ S
        p) (G j) := by
  obtain ⟨d₀, hF⟩ := polynomialEqAeval_27 hS F
  choose d hG using fun j => polynomialEqAeval_27 hS (G j)
  obtain ⟨P, hP, hP'⟩ := hF (d₀ + ∑ j, d j) (Nat.le_add_right _ _)
  choose Q hQ hQ' using fun j => hG j (d₀ + ∑ j, d j)
    (le_add_left (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))
  have hdom : DominatesImpl k (fun j => subalgebraMetric ξ t (Q j)) (subalgebraMetric ξ t P) := by
    simp only [hP, hQ]
    exact hd.pivotInProof _
  obtain ⟨B, hB'⟩ := hB k K κ n ξ t Δ Z P Q hZImpl hdom
  refine ⟨B, fun p hp => ?_⟩
  have hΔ := polynomialNeZero_4 hZImpl hp
  have h1 := hB' p hp
  simp only [← derivationIdentity_3, hP' p hΔ, hQ' _ p hΔ, detIdentityIdentity_5, norm_mul, mul_pow] at h1
  have hc : 0 < ‖toAffinePoint_14 p (Polynomial.C Δ) ^ (d₀ + ∑ j, d j)‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (pow_ne_zero _ hΔ)) 2
  nlinarith

end Arithmetic.Hyperbolic.ZetaFrameTheory
