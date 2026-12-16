import P.EffectiveAbelianVarieties.ThetaValueIntegrality.SymCastSmulEqNsmul
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.AevalIdentity

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

theorem MvPolynomialIsHomogeneousCondition_5.presheafMemLocalRing [IsLocalRing R] (hF : MvPolynomialIsHomogeneousCondition_5 W R r t B F) (hW : subringMvPolynomial W) (b : GeneratesIntermediateFieldCondition r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * sym a c)
    (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : V (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) := ⟨_, rfl⟩
  have differentiableAtGtTop : OpensDifferentiableAtToMulData W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.subDotProductSmulDotProduct hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, smulFstSmulSndEq, Prod.smul_fst, symEq_2, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, S (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G := fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • weierstrassPIdentity (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) = r ^ 2 • weierstrassPIdentity l := by
      rw [symEq, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul, inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • weierstrassPIdentity l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = sym (weierstrassPIdentity (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, symEq, ← Nat.cast_smul_eq_nsmul ℝ, symIdentity, symIdentity, symIdentity_3]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [S, hG, Pi.smul_apply, smul_eq_mul, algebraicIndependentEqZero, smul_add, Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← mulEqPow, powEqI, ← mul_assoc, ← addEqMul, mulOneMulRightCancelEq (t := 0) (k * (l.1 ⬝ᵥ l.2)), oneIdentity,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (sumEqCard_2 (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := intermediateFieldIdentity_13 hW differentiableAtGtTop period c
  obtain ⟨l, y, hy, one⟩ := b.specMapIdentity_3 (finiteDimensionalNeIsIntegral_2 c)
  have u : IsRat (nNeValuation r l) := isRatInProof_6 (isRatInProof_2 l) r₀
  have h₁ : P c G (nNeValuation r l) ∈ R := by
    rw [P, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by simpa using b.symMemR (finiteDimensionalNeIsIntegral_2 c) (isRatInProof_2 _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((up d).1 ⬝ᵥ (up d).2 : ℤ))
        (R.mul_mem (by simpa using b.symMemR (isRatInProof_2 _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • up d) using 2
    rw [nNeValuation, nNeValuation, addIdentity_8, symEq, Int.cast_natCast, pow_succ r j, Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem (R.mul_mem (R.mul_mem hy (b.symMemR (finiteDimensionalNeIsIntegral_2 c) u (-1))) h₁)
    (b.powMemR hW hr hz j (up c)) using 1
  have h₂ : ex ((-1 : ℤ) * sym (mvPolynomialEqAeval c) (nNeValuation r l)) * ex ((1 : ℝ) * sym (mvPolynomialEqAeval c) (nNeValuation r l)) = 1 := by
    simp [← addEqMul, oneIdentity]
  rw [ha, intermediateFieldInProof_18, show nNeValuation (r ^ 2 * r ^ j) (up c) = mvPolynomialEqAeval c from (wittVectorIdentity c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize algebraicIndependentEqZero 1 (mvPolynomialEqAeval c) (intermediateFieldInProof W) (r ^ j • z) = T
  rw [algebraicIndependentEqZero, add_comm _ (mvPolynomialEqAeval c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * intermediateFieldInProof W (mvPolynomialEqAeval c + nNeValuation r l) * h₂)

end ExplicitAbelianVarieties
