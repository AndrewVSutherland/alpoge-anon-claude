import P.SpecialClosureComplexity.AdicRootDecompositions.SubalgebraMatrixXIdentity
import P.SpecialClosureComplexity.AdicRootDecompositions.FullCondition
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.GMemMvPolynomial

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
open Matrix Finset PureShimura.L WeilRestrictionEmbeddings IndexIInfLeIndexIInfNeZeroTheory
theorem subalgebraMatrixXIdentity_3 [PureShimuraBounds.T.Sc] (de : PureShimura.AdicIndexBounds.T.MatrixLieCondition) (xIdentity_6 : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_2) (matrixMembership : PureShimura.AdicIndexBounds.T.FinrankValuationConditionCondition) : PureShimura.AdicIndexBounds.T.MvPolynomialSubgroupCondition_28 := by
  intro c
  obtain ⟨C₀, de⟩ := de c
  obtain ⟨subalgebraMatrix, subalgebraConditionGt⟩ := gMemMvPolynomial_5 xIdentity_6 c
  obtain ⟨expSym, existsPrimeIcc⟩ := matrixSubring_7 matrixMembership c
  refine ⟨C₀ + 2 * (subalgebraMatrix + expSym + 2), fun C hC => ?_⟩
  obtain ⟨_, de⟩ := de C (by omega)
  refine ⟨subalgebraMatrix + C + 4 + expSym, fun n L l _ a β B δ w t d hB => ?_⟩
  replace de := de n L l a β B δ w t d
  obtain ⟨cjImpl, subalgebraConditionGt⟩ := subalgebraConditionGt d.ok.1
  obtain ⟨π, p1, p2⟩ := existsPrimeIcc d
  obtain ⟨s, j₀, e1, e2⟩ := subringIdentity_11 (subIffIdeal l) d.ty.1.mem.2.2.2.2.2
  have subringInProof_90 : d.e *ᵥ s • d.E = s • d.E := by rw [mulVec_smul, d.ty.1.mem.2.1]
  have optionInProof_2 := (wt L d.h 0).smul_mem s d.ty.1.cardIdentityEqZero.2.2.2.1
  have E1Impl := (wt L d.x 1).smul_mem s (d.ty.1.one hB)
  generalize s • d.E = E at e1 e2 subringInProof_90 optionInProof_2 E1Impl
  obtain ⟨X, hX⟩ := evalIffAeval (isNilpotentInProof_4 d.ty.1.cardIdentityEqZero.2.1 E1Impl one_ne_zero)
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ mvPolynomialPolynomial 1
  have b0Impl : (0 : ℝ) ≤ l ^ β := by positivity
  obtain ⟨hb, be, -, signType_3⟩ := d.valuationLePow
  have K' : ∀ g ∈ subgroupInProof_7 L l, g ∈ rangeIdentity_2 d.h' → g ∈ d.K' := fun g m f => ⟨m, gMembership_7 (norm_nonneg _) m f⟩
  have hMulEqZero_9 : ∀ j : ℕ, X (j * l ^ (subalgebraMatrix * β + C * β)) ∈ d.P C := fun j => by
    obtain ⟨v1, v2, v3, gLePow⟩ := existsIsNoetherianNoetherian d (hX (j * l ^ (subalgebraMatrix * β + C * β))).1 (by rw [mulVec_smul, subringInProof_90])
    have := subalgebraConditionGt _ _ (C * β) (hX (j * l ^ (subalgebraMatrix * β + C * β))).1 (mul_one ((l : ℝ) ^ (subalgebraMatrix * β + C * β))⁻¹ ▸ subringInProof_119 (by
      rw [map_mul, ← zpow_natCast, nlImpl, _root_.zpow_neg, zpow_natCast]
      exact mul_le_of_le_one_left (by positivity) (oneBound_73 _ j)) e2)
    exact ⟨⟨⟨⟨this, v1⟩, v2⟩, gMembership_7 (by positivity) this (gLePow (Submodule.smul_mem _ _ optionInProof_2)).1⟩, gMembership_7 (by positivity) this v3⟩
  have z := d.ty.1.mem.2.2.2.1
  have eeImpl : d.e *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x := by rw [mulVec_mulVec, d.ty.1.powMemIdeal.1]
  have x0 : d.e *ᵥ d.x ∈ wt L d.x 0 := iffEndMemEigenspaceIff.2 (by
    rw [mulVec_mulVec, ← rangeMeasure, ← mulVec_mulVec, valueEqZero_5, mulVec_zero, Int.cast_zero, zero_smul])
  have hSubIdentity_24 : ∀ s, (X s).1 *ᵥ d.e *ᵥ d.x = d.e *ᵥ d.x - s • E := fun s => by
    have : ad L _ (s • E) *ᵥ d.e *ᵥ d.x = -(s • E) := by
      rw [matrixMapSmulEq, smul_mulVec, mulVec_mulVec, (d.ty.1.powMemIdeal.2.2 E subringInProof_90).1, ← mulVec_mulVec, mulVecDotProductEq, iffEndMemEigenspaceIff.1 E1Impl, Int.cast_one, one_smul,
        mulVec_neg, subringInProof_90, smul_neg]
    rw [addIdentity_162 (hX s).1 (by rw [this, mulVec_neg, valueEqZero_5, neg_zero]), this, sub_eq_add_neg]
  have sep : ∀ j ∈ range (l ^ (a - (subalgebraMatrix + C + 4 + expSym) * β)), ∀ j' ∈ range (l ^ (a - (subalgebraMatrix + C + 4 + expSym) * β)), ∀ g : SubsemiringDepSubringCondition n l,
      g.1 * d.e = d.e → (X (j' * l ^ (subalgebraMatrix * β + C * β)) * t)⁻¹ * g * (X (j * l ^ (subalgebraMatrix * β + C * β)) * t) ∈ subgroupInProof_7 L l → j = j' :=
    fun j m j' m' g ge k => by
    have := (cardInProof_3 (cardInProof_3 signType_3 ((mvPolynomialIffMatrix_2 (norm_nonneg _)).1 k).2.1 b0Impl one_pos.le) ⟨signType_3.2, signType_3.1⟩ (by positivity) b0Impl).1.inlIdentity
      (be.inlIdentity (hb d.x (by simp)) b0Impl b0Impl) (by positivity) (by positivity)
    rw [show ∀ t₀ A A' : SubsemiringDepSubringCondition n l, t₀⁻¹ * t * ((A' * t)⁻¹ * g * (A * t)) * (t₀⁻¹ * t)⁻¹ = t₀⁻¹ * (A'⁻¹ * (g * (A * t₀))) from
      fun _ _ _ => by group] at this
    simp only [Units.val_mul, ← mulVec_mulVec, d.tt.2.2 0 _ x0, mul_zero, zpow_zero, one_smul] at this
    rw [show g.1 *ᵥ (X _).1 *ᵥ d.e *ᵥ d.x = (X _).1 *ᵥ d.e *ᵥ d.x by
      rw [hSubIdentity_24, ← subringInProof_90, ← mulVec_smul, ← mulVec_sub, mulVec_mulVec, ge], mulVec_mulVec _ (X _)⁻¹.1, ← Units.val_mul, (hX _).2, hSubIdentity_24,
      mulVec_sub, mulVec_smul, powIdentity_86 d x0, powIdentity_86 d E1Impl, mul_zero, neg_zero, zpow_zero, one_smul, smul_smul] at this
    have := (subringInProof_129 (be.inlIdentity (hb d.x (by simp)) b0Impl b0Impl) (le_mul_of_one_le_left (by positivity) (by
      rw [mul_one, ← pow_add]; exact mvPolynomialPolynomial _))).add (subringInProof_108 this) j₀
    rw [← sub_eq_add_neg, sub_sub_cancel, Pi.smul_apply, e1, smul_eq_mul, mul_one, mul_one, ← sub_mul, map_mul, map_mul,
      ← zpow_natCast (l : ℚ_[l]), nlImpl, nlImpl, neg_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, mul_right_comm,
      mul_inv_le_iff₀ (by positivity)] at this
    exact jIdentity (mem_range.1 m) (mem_range.1 m') (p := (subalgebraMatrix + C + 4) * β) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (this.trans_eq (by ring))
  have tb : ∀ (M : FlipCondition n ℚ_[l]) (f : ℤ → ℤ), (∀ k ∈ Icc (-2 : ℤ) 2, -f k ≤ (2 * a : ℕ)) → (∀ i, ∀ y ∈ wt L d.x i, M *ᵥ y =
      (l : ℚ_[l]) ^ f i • y) → matrixInProof_25 (subIffIdeal l) (l ^ (2 * a) * l ^ (expSym * β)) M := fun M f h k i j => by
    rw [← mul_one M, ← p1, mul_sum, Matrix.sum_apply]
    refine logBound_12 _ (by positivity) fun q m => ?_
    rw [show M * π q = (l : ℚ_[l]) ^ f q • π q from aEqB_2 fun y => by rw [← mulVec_mulVec, k q _ ((p2 q).2 y).1, smul_mulVec]]
    exact subringInProof_119 (x := π q i) (by rw [nlImpl, ← zpow_natCast]; exact zpow_le_zpow_right₀ l1 (h q m)) ((p2 q).1 i) j
  have memSupMapAddMem := gMemRangeIdentity d d.tt.1.1 d.tt.1.2
  classical
  refine ⟨l ^ (a - (subalgebraMatrix + C + 4 + expSym) * β), ⟨⟨inf_le_left, fun g m => k3 d (Nat.le_mul_of_pos_left _ (by omega)) m.1.1.1.1,
    fun g m => ⟨k3 d (le_add_left (Nat.le_mul_of_pos_left _ (by omega))) m, gMembership_13 (by positivity)
      (mvPolynomialBound_7 (by positivity) (powBoundInProof_394 (by omega)) m)⟩, d.tt.1.1, ?_⟩, ⟨{↑(1 : SubsemiringDepSubringCondition n l)}, (card_singleton _).le, fun k m o ho =>
      mem_singleton.2 ((congrArg (k • ·) (mem_singleton.1 ho)).trans (QuotientGroup.eq.2 (by
        simpa using K' k m.1 (gMemRangeIdentity d m.1.1 m.2).2))), fun k m => ?_⟩, (range _).image fun j : ℕ => X (j * l ^ (subalgebraMatrix * β + C * β)),
    (card_image_of_injOn fun j m j' m' e => sep j m j' m' 1 (one_mul _) (by
      rw [show X _ = X _ from e, mul_one, inv_mul_cancel]; exact one_mem _)).trans (card_range _), forall_mem_image.2 fun j m =>
    ⟨hMulEqZero_9 j, ⟨_, inv_mem (Subgroup.subset_closure ⟨_, (hX _).1⟩), by
      rw [inv_mul_cancel_right, inv_mul_cancel]; exact one_mem _⟩, forall_mem_image.2 fun j' m' g _ ge k => by
        rw [sep j m j' m' g ge k]⟩⟩, by rw [← pow_add]; exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)⟩
  · have := cardInProof_3 (g := d.t₀) ⟨tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) d.tt.2.2,
      tb _ _ (fun k m => by push_cast; nlinarith [mem_Icc.1 m]) fun _ _ => powIdentity_86 d⟩ signType_3 (by positivity) b0Impl
    rw [mul_inv_cancel_left, ← pow_add, ← pow_add] at this
    exact ProdFilterNotMulProdFilterMemPrimeTheory.xLePow this (powBoundInProof_181 (by nlinarith only [Nat.zero_le ((subalgebraMatrix + C + 3) * β)]))
  obtain ⟨m, hm, u, ⟨sl, -, rfl, hs⟩, k1Impl⟩ := de k m
  have : t⁻¹ * sl.prod * t ∈ d.K' := by
    refine (fun h : sl.prod ∈ d.K'.comap (MulAut.conj t⁻¹).toMonoidHom => by simpa using h) (list_prod_mem fun g q => ?_)
    obtain ⟨y, ⟨⟨y, rfl⟩, y1Impl⟩, y2, hRLeY⟩ := hs g q
    rw [neg_neg] at y1Impl
    change d.e *ᵥ y ∈ _ at y1Impl
    have eyImpl : ∀ y, d.e *ᵥ d.e *ᵥ y = d.e *ᵥ y := fun y => by rw [mulVec_mulVec, d.ty.1.powMemIdeal.1]
    have : t⁻¹ * g * t ∈ d.K' := K' _ (k3 d le_rfl (subalgebraConditionGt _ _ β (cjImpl _ g t d.tt.1.1 hRLeY) (by
      have : subringInProof (subIffIdeal l) (1 * (l ^ (expSym * β) * ((l : ℝ) ^ (C / 2 * β))⁻¹)) (d.t₀⁻¹.1 *ᵥ d.e *ᵥ y) := fun i => by
        rw [← one_mulVec (d.e *ᵥ y), ← p1, sum_mulVec, mulVec_sum, Finset.sum_apply]
        refine logBound_12 _ (by positivity) fun q _ => ?_
        rw [powIdentity_86 d ((p2 q).2 _).1]
        rcases le_or_gt q 0 with o | o
        · exact subringInProof_119 (by rw [nlImpl]; exact zpow_le_one_of_nonpos₀ l1 (by nlinarith)) ((p2 q).1.inlIdentity y2 (by positivity) (by positivity)) i
        · rw [← eyImpl, submoduleISupInduction_2 (fun y => π q *ᵥ d.e *ᵥ y = 0) (by simp) (fun x y p p' => by rw [mulVec_add, mulVec_add, p, p', add_zero])
            (fun j o' y m => by_contra fun z => by
              obtain ⟨r1, r2, addBound⟩ := (p2 q).2 (d.e *ᵥ y)
              have := (d.ty.1.subalgebraGt _ j q (r2 (eyImpl y)) (addBound j (mulVecMulVecMulVecSmulMem_3 (d.ty.1.powMemIdeal.2.2 _ d.ty.1.mem.1).1.symm m)) r1 z (by omega)).2 hB
              nlinarith) y1Impl]
          simp; positivity
      have := signType_3.2.inlIdentity this b0Impl (by positivity)
      rw [mulVec_mulVec, ← Units.val_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_right] at this
      refine subringInProof_129 this ?_
      rw [one_mul, ← mul_assoc, ← pow_add, mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity), ← pow_add]
      exact powBoundInProof_181 (by nlinarith only [Nat.mul_le_mul_right β (by omega : subalgebraMatrix + expSym + 2 ≤ C / 2)]))))
      (mul_mem (mul_mem (inv_mem memSupMapAddMem.2) (existsIsNoetherianNoetherian d hRLeY (eyImpl y)).2.2.1) memSupMapAddMem.2)
    simpa using this
  have := mul_mem this k1Impl
  rw [show t⁻¹ * sl.prod * t * ((m * sl.prod * t)⁻¹ * (k * t)) = (m * t)⁻¹ * k * t by group] at this
  exact ⟨m * t, mul_mem ⟨hm.1.1, hm.2⟩ d.tt.1, mem_singleton.2 (QuotientGroup.eq.2 (by rw [mul_one]; exact inv_mem this)), 1,
    one_mem _, by rw [mul_one]; exact this.1⟩
end PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
