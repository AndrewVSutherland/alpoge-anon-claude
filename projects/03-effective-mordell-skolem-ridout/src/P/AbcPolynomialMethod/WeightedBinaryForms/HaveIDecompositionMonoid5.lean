module
public import P.AbcPolynomialMethod.WeightedBinaryForms.PrimeCoprimeCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.WittDerivationOperator
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

private theorem isWeightedHomogeneous_24 {w : Fin 2 → ℕ} {φ : intermediateFieldFrame p} {δ : ℕ} (c : intermediateFieldAlgebraicClosure p)
    (h : φ.IsWeightedHomogeneous w δ) : (C c * φ).IsWeightedHomogeneous w δ := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact h (right_ne_zero_of_mul hn)

private theorem primeInProof_18 : Prime (X 0 : intermediateFieldFrame p) := by
  have h := Polynomial.prime_X (R := MvPolynomial (Fin 1) (intermediateFieldAlgebraicClosure p))
  rw [← finSuccEquiv_X_zero (R := intermediateFieldAlgebraicClosure p) (n := 1)] at h
  exact (MulEquiv.prime_iff (finSuccEquiv (intermediateFieldAlgebraicClosure p) 1).toMulEquiv).mp h

theorem haveIDecompositionMonoid_4 (isWeightedHomogeneous_40 : PrimeMvPolynomialCondition_22) : PrimeCoprimeCondition_4 := by
  intro p _ a b x ha hb _ hMulEqLtOfLeOfLt hx
  haveI : DecompositionMonoid (intermediateFieldFrame p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (intermediateFieldFrame p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (intermediateFieldFrame p); exact inferInstance)
  have hValueEqZero_18 : (b : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    intro hdvd
    have h1 := Nat.le_of_dvd hb hdvd
    have h2 := Nat.le_mul_of_pos_left b ha
    omega
  have hToNNRealEqBy_5 : ((x 0 : ℤ) : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    exact fun h => hx (h.mul_right (x 1))
  have hIsWeightedHomogeneous : ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff (intermediateFieldAlgebraicClosure p) p]
    exact fun h => hx (h.mul_left (x 0))
  have hMvPolynomialIdentity_71 : castRingHomInProof p (mvPolynomialInProof_15 a b x) =
      C (((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ b - C (((x 0 : ℤ) : intermediateFieldAlgebraicClosure p) ^ b) * X 1 ^ a := by
    simp [castRingHomInProof, mvPolynomialInProof_15]
  have hpd : pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x)) = C ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ (b - 1) := by
    rw [hMvPolynomialIdentity_71, map_sub, pderiv_C_mul, pderiv_C_mul, Derivation.leibniz_pow, Derivation.leibniz_pow,
      pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, mul_zero, sub_zero, nsmul_eq_mul, smul_eq_mul, mul_one, map_mul, map_natCast]
    ring
  have hc : (b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a ≠ 0 := mul_ne_zero hValueEqZero_18 (pow_ne_zero _ hIsWeightedHomogeneous)
  have hX : ¬ (X 0 : intermediateFieldFrame p) ∣ castRingHomInProof p (mvPolynomialInProof_15 a b x) := by
    rintro ⟨e, he⟩
    have h := congrArg (eval (![0, 1] : Fin 2 → intermediateFieldAlgebraicClosure p)) he
    rw [hMvPolynomialIdentity_71] at h
    simp [zero_pow hb.ne', hToNNRealEqBy_5] at h
  have hIsRelPrimeEqBy : IsRelPrime (X 0 : intermediateFieldFrame p) (castRingHomInProof p (mvPolynomialInProof_15 a b x)) := by
    intro d cardInProof_132 hDenLeH
    obtain ⟨e, he⟩ := cardInProof_132
    rcases primeInProof_18.irreducible.isUnit_or_isUnit he with hd | hu
    · exact hd
    · exact absurd (dvd_trans ⟨↑hu.unit⁻¹, by rw [he, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩ hDenLeH) hX
  have hIsRelPrimeIdentity : IsRelPrime (C ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) : intermediateFieldFrame p) (castRingHomInProof p (mvPolynomialInProof_15 a b x)) :=
    fun d hd _ => isUnit_of_dvd_unit hd ((Ne.isUnit hc).map C)
  refine ⟨(C ((b : intermediateFieldAlgebraicClosure p) * ((x 1 : ℤ) : intermediateFieldAlgebraicClosure p) ^ a) * X 0 ^ (b - 1)) ^ p,
    C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * castRingHomMvPolynomial p (mvPolynomialInProof_15 a b x),
    -(C (b : intermediateFieldAlgebraicClosure p) * X 1 ^ p * pderiv 0 (castRingHomInProof p (mvPolynomialInProof_15 a b x))), p • ((b - 1) • Arithmetic.Roth.wt a b 0), ?_,
    (isWeightedHomogeneous_24 _ ((isWeightedHomogeneous_X (intermediateFieldAlgebraicClosure p) (Arithmetic.Roth.wt a b) 0).pow (b - 1))).pow p,
    (hIsRelPrimeIdentity.mul_left hIsRelPrimeEqBy.pow_left).pow_left, ?_⟩
  · rw [polynomialPderiv, hpd]
  · rw [(isWeightedHomogeneous_40 p a b 0 (mvPolynomialInProof_15 a b x)).1, ← map_neg]
    congr 1
    ring

end Arithmetic.Roth.WittDerivationOperator
