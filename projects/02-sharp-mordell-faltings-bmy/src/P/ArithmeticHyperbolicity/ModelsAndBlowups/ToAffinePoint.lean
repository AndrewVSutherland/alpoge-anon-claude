import P.ArithmeticHyperbolicity.ModelsAndBlowups.Dominates

noncomputable section

open MvPolynomial

namespace Arithmetic.Hyperbolic

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

def polynomialMvPolynomial_11 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  Polynomial.eval₂RingHom (aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

theorem subalgebraMetricIdentity (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    polynomialMvPolynomial_11 ξ t S = subalgebraMetric ξ t S := rfl

theorem polynomialEqMvPolynomial_2 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    subalgebraMetric ξ t (Polynomial.C h) = aeval ξ h :=
  Polynomial.eval₂_C _ _

variable [Algebra k ℂ]

def toAffinePoint_14 (p : Space n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  Polynomial.eval₂RingHom (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

theorem derivationIdentity_3 (p : Space n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    toAffinePoint_14 p S = derivationInProof_2 (polynomialMvPolynomial_8 S) p := by
  have hcomp : (eval p.1).comp (map (algebraMap k ℂ)) =
      (aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom :=
    RingHom.ext fun h => by simp [eval_map, aeval_def]
  rw [derivationInProof_2, polynomialMvPolynomial_8, Polynomial.eval₂_map, hcomp]
  rfl

theorem polynomialEqEval_7 (p : Space n × ℂ) (h : MvPolynomial (Fin n) k) :
    toAffinePoint_14 p (Polynomial.C h) = eval p.1 (map (algebraMap k ℂ) h) := by
  rw [toAffinePoint_14, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, eval_map]
  exact aeval_def p.1 h

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : UniformlyEncardCondition n}

theorem AlgebraMapPolynomialCondition.valueEqZero_232 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z)
    {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : polynomialMvPolynomial_11 ξ t S = 0) {p : Space n × ℂ} (hp : p ∈ Z.pts) : toAffinePoint_14 p S = 0 := by
  obtain ⟨P, hP, -, hkerImpl⟩ := hZImpl.2.1
  obtain ⟨Q, rfl⟩ := (hkerImpl S).1 hS
  have hPp : toAffinePoint_14 p P = 0 := by
    rw [derivationIdentity_3, ← hP]
    exact hp.1
  rw [map_mul, hPp, zero_mul]

theorem AlgebraMapPolynomialCondition.hdiffMapSubEq (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (hS : polynomialMvPolynomial_11 ξ t S = polynomialMvPolynomial_11 ξ t S') {p : Space n × ℂ}
    (hp : p ∈ Z.pts) : toAffinePoint_14 p S = toAffinePoint_14 p S' := by
  have hdiff := hZImpl.valueEqZero_232 (S := S - S') (by rw [map_sub, hS, sub_self]) hp
  rwa [map_sub, sub_eq_zero] at hdiff

theorem AlgebraMapPolynomialCondition.polynomialEqEval_4 (hZImpl : AlgebraMapPolynomialCondition ξ t Δ Z) (p : Space n × ℂ) :
    toAffinePoint_14 p (Polynomial.C Δ) = eval p.1 Z.metricStrictBound := by
  rw [hZImpl.1]
  exact polynomialEqEval_7 p Δ

end Arithmetic.Hyperbolic
