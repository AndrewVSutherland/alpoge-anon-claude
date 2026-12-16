import P.SpecialClosureComplexity.AdicCongruenceSubgroups.CenterInvariant
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix Finset genSubgroupEquiv CoeffConstantZeroCondition
open L (mulVecDotProductEq mulIdentity_3 matrixMapSmulEq valueEqZero matrixInProof_14)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) {e : FlipCondition n K} {s y : MatrixMvPolynomialCondition n K} {i : ℤ}
  {k β : Fin R.m}
variable {R}
variable [CharZero K] (h : filterInProof_5 R e)
include h
omit h
theorem factorialSingleIdentity [PureShimuraBounds.T.Sc] (idealSpan_3 : ContinuousFderivCondition) : PureShimura.AdicIndexBounds.T.IsAlgClosedDenCondition := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d smImpl sl t z o ta a0 singleIdentity matrixInProof_62 => by
  have := (idealSpan_3 n n L L K T R e e e d d ⟨smImpl, smImpl, smImpl.1, rfl, fun a => (smImpl.2.2.1 _ (by rw [mulVec_mulVec, smImpl.1])).symm⟩ sl).2.2
  have h : filterInProof_5 R e := ⟨smImpl, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * isKillingDistinct L K = isKillingDistinct L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨smImpl.1, smImpl.2.1, fun a w => ⟨smImpl.2.2.1 a w, isMaximalIffAlgebraMap smImpl w⟩⟩
  choose v _ q using (cardIdentityEqZero R ta).1 matrixInProof_62
  obtain ⟨x, matrixAddBoundGt, u, ex, aLePow, ⟨k, w, hPowIdentity_18⟩, complexDimension⟩ := h.top t z o ta q
  have valuationSubringInProof_2 : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.valuationSubringInProof_2 k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.mulEqDiagonal_2 s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, b0Impl, b1Impl⟩ := A
    have m := mvPolynomialInProof_113 R ta (b0Impl ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨singleIdentity, b, b, h.coeffEqF (sub_mem matrixAddBoundGt (h.ez.1 x matrixAddBoundGt)) fun k p => by rw [map_sub, h.aevalEqSupport p matrixAddBoundGt, sub_self], a0,
      (R.continuousLinearMapProj β).1⟩, ⟨matrixInProof_62, (cardIdentityEqZero R matrixAddBoundGt).2 fun k => ⟨_, (aLePow k).1.trans (by norm_num), (aLePow k).2⟩, finsuppStrictBound R ta matrixAddBoundGt, m, m⟩,
      fun y i j p p1 p2 y0Impl i0 => ?_, fun _ => mvPolynomialInProof_113 R matrixAddBoundGt (b1Impl ▸ (aLePow β).2), False.elim⟩, ⟨ta, matrixAddBoundGt, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, singleIdentity, a0, matrixInProof_62⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => yMembership_2 l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 y0Impl i0
    rw [f a ta i _ p1 (q k), f x matrixAddBoundGt j _ p2 (aLePow k).2]
    exact ⟨(aLePow k).1, fun _ => complexDimension k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b b0Impl => by
    have : u β ≠ 1 := fun z => A ⟨β, b, b0Impl, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.valuationSubringInProof_2 β b).1, by rw [valuationSubringInProof_2 a ta v q, b0Impl, neg_zero], (valuationSubringInProof_2 x matrixAddBoundGt u (fun k => (aLePow k).2) β).trans z⟩
    have := abs_le.1 (aLePow β).1
    omega
  obtain ⟨β, b, b0Impl⟩ := h.cardIdentity_2 w matrixAddBoundGt aLePow
  obtain ⟨g, tg, eg, twoNeZeroSub, hPowEqBy_67⟩ := h.mul matrixAddBoundGt aLePow
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have g0Impl : g ≠ 0 := fun z => mul_ne_zero N.ne' hPowIdentity_18 (Int.cast_eq_zero.1 ((hPowEqBy_67 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.valuationSubringInProof_2 β b
  have b1Impl : u (R.valuationSubringInProof_2 β) = 0 := by rw [valuationSubringInProof_2 x matrixAddBoundGt u fun k => (aLePow k).2, b0Impl, neg_zero]
  have polynomialEqMvPolynomial : e *ᵥ R.c β = R.c β := colIdentity smImpl b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => mvPolynomialInProof_113 R tg (by rw [hPowEqBy_67 k w, z, mul_zero])
  replace twoNeZeroSub := WeilRestrictionEmbeddings.topUniqueBiSupMono twoNeZeroSub hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [polynomialEqMvPolynomial, sub_self, valueEqZero, zero_mul], g0Impl, (R.continuousLinearMapProj β).1⟩,
    ⟨twoNeZeroSub, b'.2.1, finsuppStrictBound R tg (gam_2 R β), z0 β b b0Impl, z0 _ b'.1 b1Impl⟩, fun y i j p p1 p2 y0Impl i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨polynomialEqMvPolynomial, mvPolynomialInProof_113 R (gam_2 R β) ((R.co β).2.1 ▸ isAdicCompleteIdeal_2 R β β), mvPolynomialInProof_113 R (gam_2 R β) (by
      rw [isAdicCompleteIdeal_2, (subringInProof_2 β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 y0Impl => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, gam_2 R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr polynomialEqMvPolynomial⟩, tg, eg, g0Impl, twoNeZeroSub⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 y0Impl i0
    rw [f g tg i _ p1 (hPowEqBy_67 k w)] at i0
    rw [f _ (gam_2 R β) j _ p2 (isAdicCompleteIdeal_2 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, b0Impl, mul_zero])) fun r => i0 (by rw [r, b1Impl, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 y0Impl i0
    rw [f g tg i _ p1 (hPowEqBy_67 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (aLePow k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (valueEqZero_261 R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => zModIff R _ (finsuppStrictBound R tg (R.dec y).1) fun k o => z0 k (h.rtImpl p o) (B k (h.rtImpl p o) ((f k o).trans z)),
      fun l => zModIff R _ (yMembership_2 le_rfl (finsuppStrictBound R tg (R.dec y).1)) fun k o => yMembership_2 (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.rtImpl p o) z).le)
          (nonpos_of_mul_nonneg_right (complexDimension k (h.rtImpl p o))))) (mvPolynomialInProof_113 R tg (hPowEqBy_67 k (h.rtImpl p o)))⟩⟩
end PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
