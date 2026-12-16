import P.SpecialClosureComplexity.AdicRootDecompositions.IsNilpotentLtAbs

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
open Matrix Finset PureShimura.L WeilRestrictionEmbeddings IndexIInfLeIndexIInfNeZeroTheory
section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {h y z : MatrixMvPolynomialCondition n K} {g : GL (Fin n) K} {i j : ℤ}
theorem idealSpanMonoLe (o : i ≤ j) : lo L h i ≤ lo L h j := iSup₂_le fun _ p _ => yMembership_2 (p.trans o)
theorem comapMulVecLinMem (p : y ∈ lo L h i) (q : z ∈ lo L h j) : ad L K y *ᵥ z ∈ lo L h (i + j) :=
  submoduleISupInduction_2 (ad L K · *ᵥ z ∈ _) (by simp [valueEqZero]) (fun x y p q => by rw [addIdentity_2, add_mulVec]; exact add_mem p q) (fun _ a y p =>
    submoduleISupInduction_2 (ad L K y *ᵥ · ∈ _) (by simp) (fun x z p q => mulVec_add (ad L K y) x z ▸ add_mem p q)
      (fun _ b _ q => yMembership_2 (add_le_add a b) (submoduleMembership_16 p q)) q) p
theorem mulEqComap [CharZero K] (e : matrixInProof_7 L y g) (p : y ∈ lo L h j) (o : j ≤ 0) (q : z ∈ lo L h i) : g.1 *ᵥ z - z ∈ lo L h (j + i) := by
  have k : ∀ w ∈ lo L h (j + i), ad L K y *ᵥ w ∈ lo L h (j + i) := fun w m => idealSpanMonoLe (by omega) (comapMulVecLinMem p m)
  simpa [sub_add] using add_mem (addMemW e _ k (k _ (comapMulVecLinMem p q))) (comapMulVecLinMem p q)
end
theorem existsPowUnboundedOfOneLtOneLtCast {n l : ℕ} [Fact l.Prime] (g : SubsemiringDepSubringCondition n l) : ∃ i : ℕ, Bd (subIffIdeal l) (l ^ i) g := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt ‖fun i j => (g.1 i j, g⁻¹.1 i j)‖ (Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt : (1 : ℝ) < l)
  have k := fun i j => ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (g.1 i j, g⁻¹.1 i j)) i)).trans hi.le
  exact ⟨i, fun i j => (norm_fst_le _).trans (k i j), fun i j => (norm_snd_le _).trans (k i j)⟩

set_option maxHeartbeats 800000 in
theorem subgroupInProof_5 (xIdentity_6 : MvPolynomialSubgroupCondition_2) (matrixMembership : FinrankValuationConditionCondition) (logLeFinrank : GeneralPositionCountCondition_2) : AddSubgroupRowCondition := by
  intro c
  obtain ⟨subalgebraMatrix, subalgebraConditionGt⟩ := gMemPow xIdentity_6 c
  obtain ⟨_, existsPrimeIcc⟩ := existsPrimeIcc matrixMembership c
  obtain ⟨expSym, matrixMembership⟩ := matrixMembership c
  refine ⟨0, fun C _ => ⟨subalgebraMatrix + 3 + 2 * expSym, fun n L l _ a β B δ w t d hB u ⟨sl, _, hu, hs⟩ => ?_⟩⟩
  obtain ⟨cjImpl, subalgebraConditionGt⟩ := subalgebraConditionGt d.ok.1
  obtain ⟨π, p1, p2⟩ := existsPrimeIcc d
  obtain ⟨-, -, NumberFieldLamCondition, primePadicAlgCl_2, m, hm⟩ := d.ty.1.two hB
  have tiImpl : ∀ {i y}, y ∈ wt L d.x i → t⁻¹.1 *ᵥ y = _ := fun m => (congrArg (·⁻¹.1 *ᵥ _) (d.tt.2.1 hB)).trans (powIdentity_86 d m)
  have memSupMapAddMem := gMemRangeIdentity d d.tt.1.1 d.tt.1.2
  have l1 : (1 : ℝ) ≤ l := pow_one (l : ℝ) ▸ mvPolynomialPolynomial 1
  have evalIdentity : ∀ y y', d.e *ᵥ y = y → d.e *ᵥ y' = y' → d.e *ᵥ ad L _ y *ᵥ y' = ad L _ y *ᵥ y' := fun y y' p p' => by
    rw [mulVec_mulVec, ← (d.ty.1.powMemIdeal.2.2 y p).1, ← mulVec_mulVec, p']
  have mulNotMemNonunits : ∀ y ∈ lo L d.h (-1), d.e *ᵥ y = y → y ∈ wt L d.h (-m) ∧ (m = 0 → y = 0) := fun y p q => q ▸
    submoduleISupInduction_2 (fun y => d.e *ᵥ y ∈ wt L d.h (-m) ∧ (m = 0 → d.e *ᵥ y = 0)) (by simp) (fun x y p q => mulVec_add d.e x y ▸
      ⟨add_mem p.1 q.1, fun o => by rw [p.2 o, q.2 o, add_zero]⟩) (fun j o y p => by
        by_cases z : d.e *ᵥ y = 0
        · exact ⟨z ▸ zero_mem _, fun _ => z⟩
        have k := mulVecMulVecMulVecSmulMem_3 (d.ty.1.powMemIdeal.2.2 _ d.ty.1.mem.1).1.symm p
        obtain rfl := (hm _ j (by rw [mulVec_mulVec, d.ty.1.powMemIdeal.1]) k z).resolve_left (by omega)
        rw [abs_of_neg (by omega), neg_neg]
        exact ⟨k, by omega⟩) p
  have differentiableOnIdentity : ∀ y ∈ lo L d.h (-1), ∀ y' ∈ lo L d.h (-1), d.e *ᵥ y = y → d.e *ᵥ y' = y' → ad L _ y *ᵥ y' = 0 := fun y p y' p' q q' =>
    by_contra fun z => z (by
      rw [(mulNotMemNonunits y' p' q').2 ((hm _ _ (evalIdentity y y' q q') (submoduleMembership_16 (mulNotMemNonunits y p q).1 (mulNotMemNonunits y' p' q').1) z).elim (by omega) fun o => by
        rcases abs_cases (-m + -m) with k | k <;> omega), mulVec_zero])
  obtain ⟨y, y1Impl, y2, hRLeY, maxInProof⟩ : ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ subringInProof (subIffIdeal l) 1 y ∧ matrixInProof_7 L y u := hu ▸
    List.prod_induction (fun u => ∃ y ∈ lo L d.h (-1), d.e *ᵥ y = y ∧ subringInProof (subIffIdeal l) 1 y ∧ matrixInProof_7 L y u)
      (fun _ _ ⟨y, a1, a2, a3, a4Impl⟩ ⟨y', b1Impl, b2Impl, b3Impl, b4Impl⟩ => ⟨_, add_mem a1 b1Impl, by rw [mulVec_add, a2, b2Impl], a3.add b3Impl,
        addEqMul a4Impl b4Impl (differentiableOnIdentity y a1 y' b1Impl a2 b2Impl)⟩) ⟨0, zero_mem _, mulVec_zero _, fun _ => by simp, xEqN⟩ fun g q => by
      obtain ⟨_, ⟨⟨y, rfl⟩, y1Impl⟩, y2, hRLeY⟩ := hs g q
      exact ⟨_, neg_neg d.h ▸ y1Impl, (mulVec_mulVec y d.e d.e).trans (congrArg (· *ᵥ y) d.ty.1.powMemIdeal.1),
        subringInProof_129 y2 (inv_le_one_of_one_le₀ (mvPolynomialPolynomial _)), hRLeY⟩
  have st : ∀ s, s ∈ MulAction.stabilizer (SubsemiringDepSubringCondition n l) (↑(u * t) : SubsemiringDepSubringCondition n l ⧸ d.K') ↔ (u * t)⁻¹ * (s * (u * t)) ∈ d.K' := fun s =>
    eq_comm.trans QuotientGroup.eq
  intro S
  have valuationLePow : ∀ s ∈ S, Bd (subIffIdeal l) (l ^ (2 * expSym * β)) (t⁻¹ * s * t) := by
    choose ρ _ r2 addBound using fun k => matrixMembership _ L _ _ _ d.ok.1 d.h d.ty.1.cardIdentityEqZero.1 (d.valuationLePow.1 _ (by simp)) {k}
    have û := cjImpl y u t d.tt.1.1 maxInProof
    have ŷ := mulVecAddAddMemMem (mulIdentity_218 (inv_mem d.tt.1.1) (inv_mem memSupMapAddMem.1)) y1Impl
    obtain ⟨X, hX⟩ := evalIffAeval û.1
    have hSubIdentity_20 := (hX (0 - 1)).1
    rw [← (hX 0).2, expIdentity_7 (hX 0).1 (g' := 1) (by rw [zero_smul]; exact xEqN), expIdentity_7 (hX 1).1 (g' := t⁻¹ * u * t) (by rwa [one_smul]), mul_one] at hSubIdentity_20
    have : ∀ s ∈ S, matrixInProof_25 (subIffIdeal l) (l ^ (2 * expSym * β)) (t⁻¹ * s * t).1 := fun s k i j => by
      have f := mulIdentity_218 (mul_mem (mul_mem (inv_mem d.tt.1.1) k.1.1) d.tt.1.1)
        (mul_mem (mul_mem (inv_mem memSupMapAddMem.1) (gMemRangeIdentity d k.1.1 k.1.2).1) memSupMapAddMem.1)
      rw [show (t⁻¹ * s * t).1 = ∑ i ∈ Icc (-c : ℤ) c, ρ i * ((u * t)⁻¹ * (s * (u * t))).1 * ρ i from mulEqSubring d.ty.1.cardIdentityEqZero.1 fun i o v p => by
        have q := mulVecAddAddMemMem f (mulEqComap û ŷ (by omega) (yMembership_2 le_rfl p))
        have q' := add_mem (mulEqComap hSubIdentity_20 (Submodule.smul_mem _ _ ŷ) (by omega) (add_mem (idealSpanMonoLe (by omega) q)
          (yMembership_2 le_rfl (mulVecMulVecMulVecSmulMem_3 f p)))) q
        rw [mulVec_sub, sub_add_cancel, sub_add_sub_cancel] at q'
        have := submoduleISupInduction_2 (ρ i *ᵥ · = 0) (mulVec_zero _) (fun x y p q => by rw [mulVec_add, p, q, add_zero])
          (fun j o y p => (addBound i j y p).2 (by rintro rfl; omega)) q'
        rw [mulVec_sub, (addBound i i _ (mulVecMulVecMulVecSmulMem_3 f p)).1 rfl, sub_eq_zero] at this
        rw [sum_mulVec, sum_eq_single i (fun k _ o => by rw [← mulVec_mulVec, (addBound k i v p).2 o.symm, mulVec_zero])
          fun k => (k (mem_Icc.2 o)).elim, ← mulVec_mulVec, (addBound i i v p).1 rfl, ← this, ← mulVec_mulVec, mulVec_mulVec v,
          mulVec_mulVec v, ← Units.val_mul, ← Units.val_mul]
        congr 3
        group, Matrix.sum_apply]
      exact logBound_12 _ (by positivity) fun q _ => (((r2 q).mul ((st s).1 k.2).1.2.1.1 (by positivity) one_pos.le).mul (r2 q)
        (by positivity) (by positivity) i j).trans_eq (by ring)
    exact fun s k => ⟨this s k, by simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this _ (inv_mem k)⟩
  refine ⟨?_, fun s k => ProdFilterNotMulProdFilterMemPrimeTheory.xLePow (valuationLePow s k) (powBoundInProof_181 (Nat.mul_le_mul_right _ (by omega)))⟩
  obtain ⟨s, j₀, e1, e2⟩ := subringIdentity_11 (subIffIdeal l) (y := d.F) fun z => d.ty.1.mem.2.2.2.2.2 (by
    have := iffEndMemEigenspaceIff.1 (d.ty.1.two hB).2.1
    rw [← primePadicAlgCl_2, z, mulVec_zero, valueEqZero, zero_mulVec] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num))
  have derivationAlgebraicClosure_2 : d.e *ᵥ s • d.F = s • d.F := by rw [mulVec_smul, d.ty.1.mem.2.2.1]
  have naturalInProof_55 := (wt L d.h 0).smul_mem s d.ty.1.cardIdentityEqZero.2.2.2.2
  replace NumberFieldLamCondition := (wt L d.x (-2)).smul_mem s NumberFieldLamCondition
  generalize s • d.F = F at e1 e2 derivationAlgebraicClosure_2 naturalInProof_55 NumberFieldLamCondition
  obtain ⟨X, hX⟩ := evalIffAeval (isNilpotentInProof_4 d.ty.1.cardIdentityEqZero.2.1 NumberFieldLamCondition (by omega))
  have modularFormInProof : ad L _ F *ᵥ y ∈ wt L d.x (-1) := by
    rw [← one_mulVec y, ← p1, sum_mulVec, mulVec_sum]
    refine sum_mem fun k _ => ?_
    by_cases z : ad L _ F *ᵥ π k *ᵥ y = 0
    · exact z ▸ zero_mem _
    obtain ⟨r1, r2, addBound⟩ := (p2 k).2 y
    have m0 : -m ≠ 0 := fun o => z (by rw [(mulNotMemNonunits y y1Impl y2).2 (by omega), mulVec_zero, mulVec_zero])
    have q := abs_le.1 (d.ty.1.subalgebraGt _ _ _ (r2 y2) (addBound _ (mulNotMemNonunits y y1Impl y2).1) r1 (fun o => z (by rw [o, mulVec_zero])) m0).1
    have q' := abs_le.1 (d.ty.1.subalgebraGt _ _ _ (evalIdentity _ _ derivationAlgebraicClosure_2 (r2 y2)) (submoduleMembership_16 naturalInProof_55 (addBound _ (mulNotMemNonunits y y1Impl y2).1)) (submoduleMembership_16 NumberFieldLamCondition r1) z (by omega)).1
    exact (show -2 + k = -1 by omega) ▸ submoduleMembership_16 NumberFieldLamCondition r1
  obtain ⟨Y, hY⟩ := evalIffAeval (isNilpotentInProof_4 d.ty.1.cardIdentityEqZero.2.1 modularFormInProof (by omega))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (l : ℚ_[l]) ^ ((subalgebraMatrix * β + β : ℕ) - a : ℤ) := ⟨_, rfl⟩
  have analyticAtInProof : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have toXInProof : ∀ (j : ℕ) (k : ℤ) z g, k ≤ -1 → z ∈ wt L d.x k → d.e *ᵥ z = z → subringInProof (subIffIdeal l) 1 z → matrixInProof_7 L ((j * σ) • z) g →
      t⁻¹ * g * t ∈ d.K' := fun j k z g o p q r e => by
    have := k3 d le_rfl (subalgebraConditionGt _ _ β (cjImpl _ g t d.tt.1.1 e) (by
      rw [mulVec_smul, tiImpl p, smul_smul, hσ, mul_assoc, ← zpow_add₀ analyticAtInProof, ← mul_one (_⁻¹ : ℝ)]
      refine subringInProof_119 ?_ r
      rw [map_mul, nlImpl, ← zpow_natCast, ← _root_.zpow_neg]
      exact (mul_le_of_le_one_left (by positivity) (oneBound_73 _ j)).trans (zpow_le_zpow_right₀ l1 (by nlinarith))))
    exact ⟨this, gMembership_7 (norm_nonneg _) this (mul_mem (mul_mem (inv_mem memSupMapAddMem.2) (existsIsNoetherianNoetherian d e (by rw [mulVec_smul, q])).2.2.1) memSupMapAddMem.2)⟩
  have encodeBoundElim : ∀ j : ℕ, X (j * σ) ∈ S := fun j => by
    have e := (hX (j * σ)).1
    have k := cjImpl y u _ (inv_mem (subalgebraMembership_3 e)) maxInProof
    rw [inv_inv, addIdentity_162 e (by
      rw [matrixMapSmulEq, smul_mulVec, smul_mulVec, mulVec_smul, yEqZero_2 d.ty.1.cardIdentityEqZero.2.1 (submoduleMembership_16 NumberFieldLamCondition modularFormInProof) (by norm_num), smul_zero, smul_zero]),
      matrixMapSmulEq, smul_mulVec] at k
    have := expIdentity_7 k (addEqMul maxInProof (hY (j * σ)).1 (by
      rw [mulVec_smul, differentiableOnIdentity y y1Impl _ (zero_add (-1 : ℤ) ▸ comapMulVecLinMem (yMembership_2 le_rfl naturalInProof_55) y1Impl) y2 (evalIdentity _ _ derivationAlgebraicClosure_2 y2), smul_zero]))
    refine ⟨⟨subalgebraMembership_3 e, ((existsIsNoetherianNoetherian d e (by rw [mulVec_smul, derivationAlgebraicClosure_2])).2.2.2 (Submodule.smul_mem _ _ naturalInProof_55)).2⟩, (st _).2 ?_⟩
    rw [← mul_assoc (X _), mul_inv_eq_iff_eq_mul.1 this]
    simpa [mul_assoc] using mul_mem (toXInProof j _ _ _ le_rfl modularFormInProof (evalIdentity _ _ derivationAlgebraicClosure_2 y2) (one_mul (1 : ℝ) ▸ (matrixInProof_368 _ L one_pos.le e2).inlIdentity hRLeY
      one_pos.le one_pos.le) (hY _).1) (toXInProof j _ _ _ (by omega) NumberFieldLamCondition derivationAlgebraicClosure_2 e2 e)
  obtain ⟨i, hi⟩ := existsPowUnboundedOfOneLtOneLtCast t
  obtain ⟨T, -, hT⟩ := logLeFinrank _ L l (i + 2 * expSym * β + i) β
  have : Finite (S ⧸ (subgroupInProof_7 L l).subgroupOf S) := (Subgroup.index_ne_zero_iff_finite).1 (comapDistinct S.subtype (subgroupInProof_7 L l) T fun s => (hT s s.2.1.1 (by
    have := cardInProof_3 (cardInProof_3 hi (valuationLePow s s.2) (by positivity) (by positivity)) ⟨hi.2, hi.1⟩ (by positivity) (by positivity)
    rwa [← pow_add, ← pow_add, show t * (t⁻¹ * s * t) * t⁻¹ = s by group] at this)).imp fun _ k => ⟨k.1, k3 d le_rfl k.2⟩).1
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective (fun j : Fin (l ^ (a - (subalgebraMatrix + 3 + 2 * expSym) * β)) =>
    ((⟨_, encodeBoundElim j⟩ : S) : S ⧸ (subgroupInProof_7 L l).subgroupOf S)) fun j' j e => Fin.ext (jIdentity j.2 j'.2 (p := (subalgebraMatrix + 3) * β)
      (Nat.mul_le_mul_right _ (by omega)) ?_).symm))
  · rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (by omega)
  have k : (X ((j' : ℕ) * σ))⁻¹ * X ((j : ℕ) * σ) ∈ subgroupInProof_7 L l :=
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (s := (subgroupInProof_7 L l).subgroupOf S) (a := ⟨_, encodeBoundElim j'⟩) (b := ⟨_, encodeBoundElim j⟩)).1 e)
  have submoduleInProof_41 := d.valuationLePow.1 d.x (by simp)
  have subgroupRingAut : ∀ r : ℚ_[l], ad L _ (r • F) *ᵥ d.x = (r * (2 : ℕ)) • F := fun r => by
    rw [matrixMapSmulEq, smul_mulVec, mulVecDotProductEq, iffEndMemEigenspaceIff.1 NumberFieldLamCondition, ← neg_smul, smul_smul]; norm_num
  rw [(hX _).2] at k
  have := (subringInProof_108 submoduleInProof_41).add (one_mul ((l : ℝ) ^ β) ▸ ((mvPolynomialIffMatrix_2 (norm_nonneg _)).1 k).2.1.1.inlIdentity submoduleInProof_41 one_pos.le (by positivity)) j₀
  rw [addIdentity_162 (hX _).1 (by rw [subgroupRingAut, matrixMapSmulEq, smul_mulVec, mulVec_smul, valueEqZero_5, smul_zero, smul_zero]), neg_add_cancel_left, subgroupRingAut,
    Pi.smul_apply, e1, smul_eq_mul, mul_one, ← sub_mul, map_mul, map_mul, hσ, nlImpl, neg_sub, zpow_sub₀ (one_pos.trans_le l1).ne',
    zpow_natCast, zpow_natCast] at this
  have p : ∀ k, (0 : ℝ) < l ^ k := fun k => one_pos.trans_le (mvPolynomialPolynomial k)
  have := (mul_le_mul_of_nonneg_left (toNNRealSubmodule d (k := 2) (by omega) 2 ⟨1, rfl⟩) (mul_nonneg ((subIffIdeal l).ν.nonneg _)
    (div_pos (p _) (p _)).le)).trans this
  rw [mul_inv_le_iff₀ (p _), ← mul_div_assoc, div_le_iff₀ (p _), ← pow_add, ← pow_add] at this
  exact this.trans (powBoundInProof_181 (by linarith))

end PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
