import P.AbcPolynomialMethod.WittTaylorShifts.LogValue

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open MvPolynomial WittVectorDegrees ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

private def finsuppSingle_39 (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) : jacInProof_2 s m →₀ ℕ :=
  Finsupp.single (Sum.inl (some v.1, v.2.succ)) 1 +
    Finsupp.single (Sum.inr v.1) (p ^ (v.2 + 1 : ℕ))

private def mvPolynomialInProof_827 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ} (v : Fin s × Fin m) :
    MvPolynomial (jacInProof_2 s m) R :=
  X (Sum.inl (some v.1, v.2.succ)) * X (Sum.inr v.1) ^ p ^ (v.2 + 1 : ℕ)

private theorem mvPolynomialEqMonomial_26 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (v : Fin s × Fin m) :
    (mvPolynomialInProof_827 p v : MvPolynomial (jacInProof_2 s m) R) =
      monomial (finsuppSingle_39 p v) 1 := by
  simp [mvPolynomialInProof_827, finsuppSingle_39, X, monomial_pow, monomial_mul_monomial]

private theorem finsuppEqPow_12 (p : ℕ) {s m : ℕ} (v : Fin s × Fin m) :
    Finsupp.weight (smoothTransitionLog p) (finsuppSingle_39 p v) = 2 * p ^ (v.2 + 1 : ℕ) := by
  simp [finsuppSingle_39, smoothTransitionLog, Finsupp.weight_single]
  ring

private theorem bindEqSupport_3 (p : ℕ) {R : Type} [CommRing R] {s m : ℕ}
    (q : mvPolynomialInProof_51 R s m) :
    bind₁ (mvPolynomialInProof_827 p) q =
      ∑ b ∈ q.support, monomial (∑ v ∈ b.support, b v • finsuppSingle_39 p v) (q.coeff b) := by
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, bind₁_monomial, mvPolynomialEqMonomial_26, monomial_pow, one_pow,
    ← monomial_sum_one, C_mul_monomial, mul_one]

theorem primeCharP_5 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticSubmoduleMatrixCondition_14 p K := by
  intro p _ K _ _ _ R _ _ s m W V q hq hW
  refine ⟨bind₁ (mvPolynomialInProof_827 p) q, fun a => ?_, fun a ha => ?_, ?_⟩
  · rw [bindEqSupport_3, coeff_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [coeff_monomial]
    split_ifs
    exacts [hq b, V.zero_mem]
  · rw [bindEqSupport_3] at ha
    obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
    rw [Finset.mem_singleton.mp (support_monomial_subset hab)]
    calc _ = ∑ v ∈ b.support, b v * (2 * p ^ (v.2 + 1 : ℕ)) := by
          simp [map_sum, map_nsmul, finsuppEqPow_12]
      _ ≤ 2 * ∑ v ∈ b.support, b v * elimInProof_12 p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun v _ => ?_
          calc b v * (2 * p ^ (v.2 + 1 : ℕ)) = 2 * (b v * (1 * p ^ (v.2 + 1 : ℕ))) := by ring
            _ ≤ _ := by rw [elimInProof_12]; gcongr; omega
      _ ≤ 2 * W := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using Nat.mul_le_mul_left 2 (hW b hb)
  · intro A _ _ f x u' u x' t hx' _ ht hxu
    have hcoeff : ∀ i, ∀ j ≤ m, (x i).coeff j = (u' i).coeff j := by simpa using hxu
    have hinv : ∀ i, x' i = t i := fun i => by
      have h := hx' i
      rw [hcoeff i 0 (Nat.zero_le m)] at h
      linear_combination t i * h - x' i * (by simpa using ht i : t i * (u' i).coeff 0 = 1)
    rw [pow_zero, one_mul, ← coe_eval₂Hom, ← coe_eval₂Hom, eval₂Hom_bind₁]
    congr 2
    funext v
    simp [mvPolynomialInProof_827, logValueImpl, hinv, hcoeff v.1 (v.2 + 1) v.2.isLt]

end ExplicitBounds.SharpInequalityReduction
