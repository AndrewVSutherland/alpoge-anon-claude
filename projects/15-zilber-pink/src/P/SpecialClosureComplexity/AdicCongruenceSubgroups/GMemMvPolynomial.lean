import P.SpecialClosureComplexity.AdicRootDecompositions.IsNilpotentLtAbs
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
open Matrix Finset PureShimura.L WeilRestrictionEmbeddings IndexIInfLeIndexIInfNeZeroTheory
section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : MatrixMvPolynomialCondition n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : SubsemiringDepSubringCondition n l} (d : subInProof_13 L l c a β B δ w t)
  {y : MatrixMvPolynomialCondition n ℚ_[l]}
theorem matrixSubring_7 [PureShimuraBounds.T.Sc] (matrixMembership : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) (c : ℕ) : PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun C : ℕ => ∀ {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
    (d : subInProof_13 L l c a β B δ w t), ∃ π : ℤ → FlipCondition n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, matrixInProof_25 (subIffIdeal l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, matrixMembership⟩ := matrixMembership c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.cardIdentityEqZero.2.1
  choose π p1 p2 p3Impl using fun k => matrixMembership _ L _ _ _ d.ok.1 d.x (topUniqueBiSupMono z (by have := d.ok.1.1; omega)) (d.valuationLePow.1 _ (by simp)) {k}
  refine ⟨π, mulEqSubring z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨iccISupSubtypeEq z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (rangeMeasure d)).eq, ← mulVec_mulVec, m],
    fun i => mulVecMulVecMulVecSmulMem_3 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← mulIdentity_3, iffEndMemEigenspaceIff.1 d.ty.1.cardIdentityEqZero.2.2.1, Int.cast_zero, zero_smul, valueEqZero]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (p3Impl k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (p3Impl i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(p3Impl k j y q).1 o, ← o]
    · rw [(p3Impl k j y q).2 o]; exact zero_mem _
theorem gMemMvPolynomial_5 [PureShimuraBounds.T.Sc] (xIdentity_6 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (c : ℕ) : PureShimuraBounds.T.matrixInProof_7 (PureShimuraBounds.T.subringInProof_5 c) (PureShimuraBounds.T.mvPolynomialInProof_3 1) PureShimuraBounds.T.subringInProof_5 fun C : ℕ => ∀ {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {β : ℕ}, SubringLamCondition L (subIffIdeal l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], matrixInProof_7 L y g → matrixInProof_7 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), matrixInProof_7 L y g → subringInProof (subIffIdeal l) (l ^ (C * β + j))⁻¹ y → g ∈ mvPolynomialInProof_23 L (subIffIdeal l) (l ^ j)⁻¹ := by
  obtain ⟨C, xIdentity_6⟩ := xIdentity_6 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (xIdentity_6 _ L _ _ _ o).2.1 y g k⁻¹ e (iffSubmoduleMemIInf.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, matrixInProof_7 L y g → subringInProof (subIffIdeal l) (l ^ (C * β + j))⁻¹ y → matrixInProof_7 L (-y) g⁻¹ ∧ matrixInProof_25 (subIffIdeal l) (l ^ j)⁻¹ (g.1 - 1) ∧ matrixInProof_25 (subIffIdeal l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (xIdentity_6 _ L _ _ _ o).2.2 y e.1
      obtain rfl := expIdentity_7 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (mvPolynomialPolynomial _)).trans (mvPolynomialPolynomial β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (mvPolynomialPolynomial _)).ne'] at this
      exact ⟨a, this, by simpa using (matrixInProof_185 this (inv_le_one_of_one_le₀ (mvPolynomialPolynomial j))).add matrixMatrix_2⟩
  exact (mvPolynomialIffMatrix_2 (by positivity)).2 ⟨subalgebraMembership_3 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (subringInProof_108 p)).2.2⟩, (k y g e p).2.1⟩
end PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
