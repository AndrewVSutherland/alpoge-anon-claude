import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DomLeBiSup

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix Finset genSubgroupEquiv CoeffConstantZeroCondition
open L (MvPolynomialIsHomogeneousCondition mulVecDotProductEq mulIdentity_3 matrixMapNegEq matrixMapSmulEq traceIdentityTraceMulCommEq vecMulTransposeDotProductMulVecEq)

theorem completionIdentity {ι : Type} [Fintype ι] (x : ι → ℝ) {s : ℝ} (h : 1 ≤ s) :
    ∃ k ≤ Fintype.card ι, ∀ i, s ^ 3 ^ k < x i → (s ^ 3 ^ k) ^ 3 ≤ x i := by
  by_contra! w
  choose f a b using fun k : Fin (Fintype.card ι + 1) => w k k.is_le
  have : ∀ k k', k < k' → f k ≠ f k' := fun k k' l e => ((b k).trans_le ((pow_mul s _ 3).ge.trans
    (pow_le_pow_right₀ h (Nat.pow_le_pow_right three_pos (show k + 1 ≤ k'.1 from l))))).not_gt (e ▸ a k')
  simpa using Fintype.card_le_of_injective f fun k k' e => le_antisymm (not_lt.1 fun l => this _ _ l e.symm)
    (not_lt.1 fun l => this _ _ l e)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K} {T W : Submodule K (MatrixMvPolynomialCondition n K)} {R : MemLineSpanInclData L T} {e p : FlipCondition n K}
  {s x y : MatrixMvPolynomialCondition n K} {k β δ : Fin R.m} {r t : ℝ} {g : GL (Fin n) K}
def dNotMemAdjoin (v : Val K) (y : MatrixMvPolynomialCondition n K) : ℝ := ⨆ i, v.ν (y i)
theorem powerSeriesIdentity_21 : 0 ≤ dNotMemAdjoin v y := Real.iSup_nonneg fun _ => v.ν.nonneg _
theorem subringInProof_302 : subringInProof v (dNotMemAdjoin v y) y := le_ciSup (f := fun i => v.ν (y i)) (Finite.bddAbove_range _)
theorem logBound_23 (h : subringInProof v r y) (p : 0 ≤ r) : dNotMemAdjoin v y ≤ r := Real.iSup_le h p
theorem mulInvMulMulMulCommEq (c : K) : dNotMemAdjoin v (c • y) = v.ν c * dNotMemAdjoin v y := by
  simp only [dNotMemAdjoin, Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (v.ν.nonneg c)]
theorem valuePos_17 (h : y ≠ 0) : 0 < dNotMemAdjoin v y := let ⟨i, o⟩ := Function.ne_iff.1 h; (v.ν.pos o).trans_le (subringInProof_302 i)
theorem mulBoundInProof_196 : dNotMemAdjoin v (ad L K x *ᵥ y) ≤ dNotMemAdjoin v x * dNotMemAdjoin v y := logBound_23 (matrixInProof_25.inlIdentity (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact logBound_12 _ powerSeriesIdentity_21 fun k _ => (map_mul v.ν _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _)
    (IndexIInfLeIndexIInfNeZeroTheory.matrixInProof_508 (L.c k) i j)).trans (subringInProof_302 k))) subringInProof_302 powerSeriesIdentity_21 powerSeriesIdentity_21) (mul_nonneg powerSeriesIdentity_21 powerSeriesIdentity_21)
theorem matrixInProof_260 (h : ∀ j k, v.ν (x j) * v.ν (y k) ≤ r) (p : 0 ≤ r) : dNotMemAdjoin v x * dNotMemAdjoin v y ≤ r := by
  rw [dNotMemAdjoin, Real.iSup_mul_of_nonneg powerSeriesIdentity_21]
  exact Real.iSup_le (fun j => by rw [dNotMemAdjoin, Real.mul_iSup_of_nonneg (v.ν.nonneg _)]; exact Real.iSup_le (h j) p) p
theorem coeffGtLePow (m : s ∈ T) (k : Fin R.m) : v.ν (R.α k s) ≤ dNotMemAdjoin v s := le_of_mul_le_mul_right (by
  rw [← mulInvMulMulMulCommEq, ← ((R.mulEqDiagonal_2 s m).2 k).1]; exact mulBoundInProof_196) (valuePos_17 (R.continuousLinearMapProj k).1)
theorem subringMembership_59 {ι : Type} (S : Finset ι) {f : ι → MatrixMvPolynomialCondition n K} (p : 0 ≤ r) (h : ∀ i ∈ S, subringInProof v r (f i)) : subringInProof v r (∑ i ∈ S, f i) :=
  fun j => by rw [Finset.sum_apply]; exact logBound_12 _ p fun i m => h i m j
theorem subringInProof_206 (b : ∀ k, matrixInProof_25 v r (R.π k)) (p : 1 ≤ r) (q : 0 ≤ t) (h : subringInProof v t y) : subringInProof v (r * t) (y - ∑ k, R.π k *ᵥ y) :=
  subringInProof_103 (subringInProof_39 h (le_mul_of_one_le_left q p)) (subringMembership_59 _ (by positivity) fun k _ => (b k).inlIdentity h (by positivity) q)
theorem neBotIffMemIff (m : g ∈ G L K) (x y : MatrixMvPolynomialCondition n K) : (g.1 *ᵥ x) ⬝ᵥ isKillingDistinct L K *ᵥ g.1 *ᵥ y = x ⬝ᵥ isKillingDistinct L K *ᵥ y := by
  rw [← vecMul_transpose g.1 x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 m).1.isKillingDistinct g.mul_inv]
def diagonalFMembership (W : Submodule K (MatrixMvPolynomialCondition n K)) (p : FlipCondition n K) : Prop := (∀ y, p *ᵥ y ∈ W) ∧ ∀ y ∈ W, p *ᵥ y = y
theorem diagonalFMembership.cjImpl (h : diagonalFMembership W p) (m : g ∈ subgroupInProof_42 L W) (a : ∀ y ∈ W, ad L K x *ᵥ y ∈ W) :
    (ad L K (g.1 *ᵥ x) * p).trace = (ad L K x * p).trace := by
  have b : p * (g⁻¹.1 * p * g.1) = g⁻¹.1 * p * g.1 := aEqB_2 fun y => by
    simp only [← mulVec_mulVec]; exact h.2 _ (m.2.2 _ (h.1 _))
  have c : g⁻¹.1 * p * g.1 * (ad L K x * p) = ad L K x * p := aEqB_2 fun y => by
    simp only [← mulVec_mulVec]; rw [h.2 (g.1 *ᵥ _) (m.2.1 _ (a _ (h.1 y))), lieLeNorm]
  rw [(WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 m.1).1.singleIdentity_3 g.mul_inv, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc, ← b, ← mul_assoc, trace_mul_comm, c]
theorem diagonalFMembership.colIdentity (h : diagonalFMembership W p) (a : ∀ w ∈ W, ad L K x *ᵥ w ∈ W) (b : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) :
    (ad L K (ad L K x *ᵥ y) * p).trace = 0 := by
  have c : ∀ x y, (∀ w ∈ W, ad L K y *ᵥ w ∈ W) → ad L K x * ad L K y * p = ad L K x * p * (ad L K y * p) := fun x y b =>
    aEqB_2 fun w => by simp only [← mulVec_mulVec]; rw [h.2 _ (b _ (h.1 w))]
  rw [mulIdentity_3, sub_mul, trace_sub, c x y b, c y x a, trace_mul_comm, sub_self]
variable [CharZero K]
theorem mulIdentity_5 (k : Fin R.m) (a b : MatrixMvPolynomialCondition n K) : (R.π (R.valuationSubringInProof_2 k) *ᵥ a) ⬝ᵥ isKillingDistinct L K *ᵥ b = a ⬝ᵥ isKillingDistinct L K *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← valuationSubringEqMul, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem iBound_3 (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k) {i : ℤ} (a : y ∈ lo L s i) (o : R.π k *ᵥ y ≠ 0) : u k ≤ i :=
  not_lt.1 fun l => o (castDiv (LinearMap.ker (R.π k).mulVecLin) (fun _ b _ c => valueEqZero_261 R k m c fun z =>
    (b.trans_lt l).ne' (Int.cast_injective ((q k).symm.trans z))) a)
theorem matrixInProof_78 (d : (isKillingDistinct L K).det ≠ 0) (m : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, R.α k s = u k)
    (a : ∀ x ∈ lo L s 0, x ⬝ᵥ isKillingDistinct L K *ᵥ y = 0) : y ∈ lo L s (-1) := by
  have z : ∀ w, (∀ x, x ⬝ᵥ isKillingDistinct L K *ᵥ w = 0) → w = 0 := fun w h => eq_zero_of_mulVec_eq_zero d (dotProduct_eq_zero_iff.1 fun x =>
    (dotProduct_comm _ _).trans (h x))
  refine zModIff R _ ((congrArg (· ∈ lo L s (-1)) (z _ fun x => ?_)).mpr (zero_mem _)) fun k o => yMembership_2 (not_lt.1 fun l => o (z _ fun x => ?_)) (mvPolynomialInProof_113 R m (q k))
  · have := a _ (yMembership_2 le_rfl (finsuppStrictBound R m (R.dec x).1))
    rwa [sub_dotProduct, sum_dotProduct, ← (Function.Involutive.bijective (valuationSubringEqK R)).sum_comp, sum_congr rfl fun k _ => mulIdentity_5 k x y,
      ← dotProduct_sum, ← mulVec_sum, ← dotProduct_sub, ← mulVec_sub] at this
  · obtain ⟨c, w⟩ := existsSubmoduleMemSpanSingleton R (R.valuationSubringInProof_2 k) x
    rw [← mulIdentity_5, ← w]
    exact a _ (Submodule.smul_mem _ _ (yMembership_2 (j := -u k) (by omega) (mvPolynomialInProof_113 R m (by rw [((R.mulEqDiagonal_2 s m).2 k).2, q, Int.cast_neg]))))
def kkImpl (R : MemLineSpanInclData L T) (k : Fin R.m) : K := R.z (R.valuationSubringInProof_2 k) ⬝ᵥ isKillingDistinct L K *ᵥ R.z k
omit [CharZero K] in
theorem toSubringInProof (k : Fin R.m) (y : MatrixMvPolynomialCondition n K) : R.c k ⬝ᵥ isKillingDistinct L K *ᵥ y = R.z (R.valuationSubringInProof_2 k) ⬝ᵥ isKillingDistinct L K *ᵥ ad L K y *ᵥ R.z k := by
  rw [MemLineSpanInclData.c, vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, mulVec_neg, dotProduct_neg, neg_neg]
theorem traceIdentity_35 (k : Fin R.m) (y : MatrixMvPolynomialCondition n K) : R.c k ⬝ᵥ isKillingDistinct L K *ᵥ y = kkImpl R k * (ad L K y * R.π k).trace := by
  have : kkImpl R k • R.π k = vecMulVec (R.z k) (R.z (R.valuationSubringInProof_2 k) ᵥ* isKillingDistinct L K) := aEqB_2 fun w => by
    obtain ⟨c, q⟩ := existsSubmoduleMemSpanSingleton R k w
    rw [vecMulVec_mulVec, ← dotProduct_mulVec, ← (R.continuousLinearMapProj (R.valuationSubringInProof_2 k)).2.1, mulIdentity_5, smul_mulVec, ← q, mulVec_smul, dotProduct_smul, smul_smul,
      op_smul_eq_smul, smul_eq_mul, mul_comm, kkImpl]
  rw [← smul_eq_mul, ← trace_smul, ← mul_smul_comm, this, mul_vecMulVec, trace_vecMulVec, dotProduct_comm (_ *ᵥ _),
    ← dotProduct_mulVec, toSubringInProof]
theorem aevalEqCoeff (a : ∀ s ∈ T, R.α k s = 0) : False := two_ne_zero ((starIdentity R k).symm.trans (a _ (gam_2 R k)))
theorem addIdentity_979 (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) (j : Fin R.m) : R.A j δ = R.A j k + R.A j β :=
  Int.cast_injective (α := K) (by rw [Int.cast_add, ← isAdicCompleteIdeal_2, ← isAdicCompleteIdeal_2, ← isAdicCompleteIdeal_2, a _ (gam_2 R j)])
variable (h : filterInProof_5 R e)
include h
theorem filterInProof_5.BallEncardCondition (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) :
    (k = β ∧ R.A β k = 2) ∨ (k = R.valuationSubringInProof_2 β ∧ R.A β k = -2) ∨ (-1 ≤ R.A β k ∧ R.A β k ≤ 1 ∧ β ≠ k ∧ β ≠ R.valuationSubringInProof_2 k) := by
  obtain rfl | d := eq_or_ne k β
  · exact .inl ⟨rfl, (R.co k).2.1⟩
  obtain rfl | d' := eq_or_ne k (R.valuationSubringInProof_2 β)
  · exact .inr (.inl ⟨rfl, by rw [(subringInProof_2 β β).2, (R.co β).2.1]⟩)
  have := abs_le.1 ((h.valuationSubringInProof_2 β w).2.2 k d d')
  exact .inr (.inr ⟨this.1, this.2, d.symm, fun q => d' (by rw [q, valuationSubringEqK])⟩)
theorem filterInProof_5.matrixEqOne_4 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : R.A β k = -1 := by
  have := addIdentity_979 a β
  rw [(R.co β).2.1] at this
  obtain ⟨rfl, -⟩ | ⟨-, b⟩ | ⟨-, b, -⟩ := h.BallEncardCondition w δ
  · exact (aevalEqCoeff fun s m => right_eq_add.1 (a s m)).elim
  all_goals obtain ⟨-, c⟩ | ⟨rfl, c⟩ | ⟨c, -⟩ := h.BallEncardCondition w k
  any_goals omega
  exact (aevalEqCoeff fun s m => by rw [a s m, ((R.mulEqDiagonal_2 s m).2 β).2, neg_add_cancel]).elim
theorem filterInProof_5.evalEqZero_11 (w : e *ᵥ R.z β = R.z β) (a : 0 ≤ R.A β k) : ad L K (R.z β) *ᵥ R.z k = 0 := by_contra fun o => by
  obtain ⟨δ, d, -⟩ := h.up w o fun q => by rw [q, (subringInProof_2 β β).2, (R.co β).2.1] at a; omega
  have := h.matrixEqOne_4 w d
  omega
theorem filterInProof_5.sumIdentity_13 (w : e *ᵥ R.z β = R.z β) (a : ∀ s ∈ T, R.α δ s = R.α k s + R.α β s) : ∃ c : K,
    ad L K (R.z β) *ᵥ R.z k = c • R.z δ ∧ R.z k = c • ad L K (R.z (R.valuationSubringInProof_2 β)) *ᵥ R.z δ := by
  have b : ad L K (R.z (R.valuationSubringInProof_2 β)) *ᵥ ad L K (R.z β) *ᵥ R.z k = R.z k := by
    rw [evalInProof, h.evalEqZero_11 (k := k) (h.valuationSubringInProof_2 β w).1 (by rw [(subringInProof_2 β k).1, h.matrixEqOne_4 w a]; norm_num), mulVec_zero, add_zero, mulVecDotProductEq (R.z _), matrixMapNegEq, neg_mulVec,
      ((R.mulEqDiagonal_2 _ (R.co β).1).2 k).1, ((R.co β).2.2 k).1, h.matrixEqOne_4 w a]
    simp
  have c : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = R.α δ s • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [evalInProof, ((R.mulEqDiagonal_2 s t).2 k).1, ((R.mulEqDiagonal_2 s t).2 β).1, matrixMapSmulEq, smul_mulVec, mulVec_smul, a s t, add_smul, add_comm]
  have o : ad L K (R.z β) *ᵥ R.z k ≠ 0 := fun o => (R.continuousLinearMapProj k).1 (by rw [← b, o, mulVec_zero])
  obtain t | ⟨j, l, t⟩ := sigmaInProof R fun s t => ⟨_, c s t⟩
  · exact (aevalEqCoeff fun s m => (smul_eq_zero.1 ((c s m).symm.trans ((R.mulEqDiagonal_2 s m).1 _ t))).resolve_right o).elim
  obtain rfl : j = δ := R.inj _ _ fun s m => smul_left_injective K o (show _ • _ = _ • _ by
    rw [← c s m, ← t, mulVec_smul, ((R.mulEqDiagonal_2 s m).2 j).1, smul_comm])
  exact ⟨l, t.symm, by rw [← mulVec_smul, t, b]⟩
theorem filterInProof_5.sym (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : R.A β k = R.A k β := by
  have := (h.centerInvariant w (gam_2 R k) (isAdicCompleteIdeal_2 R k)).symm.trans ((congrArg _ (sum_congr rfl fun _ _ => mul_comm _ _)).trans
    (h.centerInvariant w' (gam_2 R β) (isAdicCompleteIdeal_2 R β)))
  have m := (powPos_9 w).1
  have m' := (powPos_9 w').1
  obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨a, b, c, d⟩ := h.BallEncardCondition w k
  · rfl
  · rw [(subringInProof_2 β β).1, (subringInProof_2 β β).2]
  obtain ⟨a', b'⟩ := abs_le.1 ((h.valuationSubringInProof_2 k w').2.2 β c d)
  generalize R.A β k = x at *
  generalize R.A k β = y at *
  interval_cases x <;> interval_cases y <;> omega
theorem filterInProof_5.kkImpl (w : e *ᵥ R.z β = R.z β) (w' : e *ᵥ R.z k = R.z k) : kkImpl R β = kkImpl R k :=
  h.mulEqPosDef (SubmoduleMvPolynomialCondition.kkImpl R · = SubmoduleMvPolynomialCondition.kkImpl R k) w' rfl (fun β γ a b p q => h.evalEqZero_11 a (Eq.ge (by_contra fun o => p (Eq.trans (by
    have := traceIdentityTraceMulCommEq (L := L) (R.c β) (R.c γ)
    rw [toSubringInProof, toSubringInProof, ((R.mulEqDiagonal_2 _ (gam_2 R γ)).2 β).1, ((R.mulEqDiagonal_2 _ (gam_2 R β)).2 γ).1, isAdicCompleteIdeal_2, isAdicCompleteIdeal_2, h.sym b a] at this
    simp only [mulVec_smul, dotProduct_smul] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 o) this) q)))) w
theorem filterInProof_5.mulEqSubmonoid {U : Finset (Fin R.m)} (u0 : ∀ k ∈ U, e *ᵥ R.z k = R.z k ∧ R.valuationSubringInProof_2 k ∉ U) (u1 : ∀ β k δ, e *ᵥ R.z β = R.z β →
    e *ᵥ R.z k = R.z k → (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) → β ∉ U → k ∉ U → δ ∉ U) (w : e *ᵥ R.z k = R.z k) :
    k ∈ U ↔ 0 < ∑ β ∈ U, R.A β k := by
  have a : ∀ k, e *ᵥ R.z k = R.z k → R.valuationSubringInProof_2 k ∉ U → 0 ≤ ∑ β ∈ U, R.A β k ∧ (k ∈ U → 0 < ∑ β ∈ U, R.A β k) := fun k w o => by
    choose σ a b using h.ratFuncEqTop w
    have c : ∀ j, R.A k (σ j) = -R.A k j := fun j => Int.cast_injective (α := K) (by
      rw [← isAdicCompleteIdeal_2, a j _ (gam_2 R k), isAdicCompleteIdeal_2, starIdentity]; push_cast; ring)
    have d : ∀ j, σ (σ j) = j := fun j => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
    have p : ∀ j ∈ U.filter (σ · ∉ U), 0 ≤ R.A k j := fun j m => not_lt.1 fun l => by
      obtain ⟨m, m'⟩ := mem_filter.1 m
      obtain ⟨-, q⟩ | ⟨rfl, -⟩ | ⟨q, -⟩ := h.BallEncardCondition w j
      exacts [by omega, o m, u1 _ _ j (h.valuationSubringInProof_2 k w).1 (b j (u0 j m).1) (fun s t => by
        rw [a j s t, ((R.mulEqDiagonal_2 s t).2 k).2, show R.A k j = -1 by omega]; push_cast; ring) o m' m]
    rw [sum_congr rfl fun β m => h.sym (u0 β m).1 w, ← sum_filter_add_sum_filter_not U (σ · ∈ U), sum_involution (fun j _ => σ j)
      (fun j _ => by rw [c, add_neg_cancel]) (fun j _ o z => o (by have := c j; rw [z] at this; omega))
      (fun j m => by simpa only [mem_filter, d, and_comm] using m) fun j _ => d j, zero_add]
    refine ⟨sum_nonneg p, fun m => sum_pos' p ⟨k, mem_filter.2 ⟨m, ?_⟩, by rw [(R.co k).2.1]; norm_num⟩⟩
    rwa [R.inj (σ k) (R.valuationSubringInProof_2 k) fun s t => by rw [a k s t, ((R.mulEqDiagonal_2 s t).2 k).2, (R.co k).2.1]; push_cast; ring]
  refine ⟨fun m => (a k w (u0 k m).2).2 m, fun l => by_contra fun o => l.not_ge ?_⟩
  have := (a _ (h.valuationSubringInProof_2 k w).1 (by rwa [valuationSubringEqK])).1
  rwa [sum_congr rfl fun β _ => (subringInProof_2 k β).2, sum_neg_distrib, neg_nonneg] at this
end PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
