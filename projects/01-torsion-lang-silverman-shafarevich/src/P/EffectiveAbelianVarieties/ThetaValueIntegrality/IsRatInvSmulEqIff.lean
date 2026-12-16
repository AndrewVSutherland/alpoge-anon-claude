import P.EffectiveAbelianVarieties.ThetaValueIntegrality.MvPolynomialIsHomogeneousCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.PMembership

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

namespace GeneratesIntermediateFieldCondition

theorem mono {R' : Subring ℂ} (b : GeneratesIntermediateFieldCondition r W κ R) (le : R ≤ R') : GeneratesIntermediateFieldCondition r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem symMemR (b : GeneratesIntermediateFieldCondition r W κ R) (hx : IsRat x) (hz : IsRat z) (t : ℤ) : ex (t * sym x z) ∈ R := by
  obtain ⟨q, e⟩ := symEqQ hx hz
  simpa [e] using b.2.1 (t * q)

theorem isRightMembership (b : GeneratesIntermediateFieldCondition r W κ R) (hx : IsRat x) : κ * intermediateFieldInProof W x ∈ R := by
  obtain ⟨a, rfl⟩ := xIdentity_21 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - ChartsAndUniformization.natDegreeEqEval c)).2.1 c

theorem specMapIdentity_3 (b : GeneratesIntermediateFieldCondition r W κ R) (hx : IsRat x) : ∃ l, ∃ u ∈ R, u * (κ * intermediateFieldInProof W (x + nNeValuation r l)) = 1 := by
  obtain ⟨a, rfl⟩ := xIdentity_21 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨up c, _, h₁, ?_⟩
  rw [nNeValuation, ← wittVectorIdentity, ← actionEq_3, ← addIdentity_32]
  exact div_mul_cancel₀ _ h₀

theorem rMembership_2 (b : GeneratesIntermediateFieldCondition r W κ R) (k₀ : k ≠ 0) (hx : IsRat x) (l) :
    intermediateFieldInProof_18 W κ k x l ∈ R := by
  have u : IsRat (nNeValuation k l) := isRatInProof_6 (isRatInProof_2 l) k₀
  rw [intermediateFieldInProof_18, algebraicIndependentEqZero, mul_left_comm]
  exact R.mul_mem (by simpa using b.symMemR u hx 1) (b.isRightMembership (isRatInProof_9 hx u))

theorem dEqNatDegree (b : GeneratesIntermediateFieldCondition r W κ R) (hW : subringMvPolynomial W) (k₀ : k ≠ 0) (l) : ∃ u ∈ R, ∃ c : toLexInProof (Fin h) k,
    ∀ z, intermediateFieldInProof_18 W κ k z l = u * intermediateFieldInProof_18 W κ k z (up c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := polynomialIdentity (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show up (0 : toLexInProof (Fin h) k) = 0 by ext <;> simp [up], zero_add, zero_add] at hm
  have e₁ : nNeValuation k l = mvPolynomialEqAeval c + weierstrassPIdentity m := by
    rw [nNeValuation, hm, addIdentity_8, symEq, smul_add, wittVectorIdentity, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := symIdentity_6 1 (mvPolynomialEqAeval c) (weierstrassPIdentity m) (intermediateFieldInProof W)
  rw [hW.intermediateFieldIdentity_2, symEq_3, ← mulEqPow, ← inv_smul_eq_iff₀ (valueNeZero _)] at e₂
  refine ⟨_, R.mul_mem (b.symMemR (isRatInProof_2 m) (finiteDimensionalNeIsIntegral_2 c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [intermediateFieldInProof_18, intermediateFieldInProof_18, e₁, ← e₂, nNeValuation, ← wittVectorIdentity]
  simp only [Pi.smul_apply, smul_eq_mul, ex, ← Complex.exp_neg]
  push_cast
  ring_nf

end GeneratesIntermediateFieldCondition

end ExplicitAbelianVarieties
