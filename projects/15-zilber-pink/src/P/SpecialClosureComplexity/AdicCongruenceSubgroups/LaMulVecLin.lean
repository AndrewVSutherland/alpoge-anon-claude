import P.SpecialClosureComplexity.AdicCongruenceSubgroups.MulISupOfNonnegTraceMulComm

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix Finset genSubgroupEquiv CoeffConstantZeroCondition
open L (MvPolynomialIsHomogeneousCondition mulVecDotProductEq matrixMapSmulEq traceIdentityTraceMulCommEq)
open LinearMap (range)
variable {n n' : ℕ} {L : LieLattice n} (L' : LieLattice n') {K : Type} [Field K] (v : Val K) {T Q : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T)
  (e : FlipCondition n K) (ψ : Matrix (Fin n') (Fin n) K) (B S : ℝ) {x y : MatrixMvPolynomialCondition n K} {k : Fin R.m} {s : ℝ} {g : GL (Fin n) K}

structure subgroupInProof_4 : Prop where
  hy : filterInProof_5 R e
  psImpl : ψ * e = ψ ∧ ∀ a, ψ * ad L K (e *ᵥ a) = ad L' K (ψ *ᵥ a) * ψ
  genIdentity : R.subgroupInProof_3 v e ψ B ∧ R.subgroupInProof_3 v e e B ∧ R.TwoFamGenSymData v ψ B ∧ ∀ k, matrixInProof_25 v B (R.π k)
  nu : 1 ≤ B ∧ B < S ∧ 1 ≤ B * v.ν 2
  gp : ∀ k, S * dNotMemAdjoin v (R.z k) < dNotMemAdjoin v (ψ *ᵥ R.z k) → S ^ 3 * dNotMemAdjoin v (R.z k) ≤ dNotMemAdjoin v (ψ *ᵥ R.z k)
open Classical in
def U : Finset (Fin R.m) := univ.filter fun k => S * dNotMemAdjoin v (R.z k) < dNotMemAdjoin v (ψ *ᵥ R.z k)
def aaImpl : MatrixMvPolynomialCondition n K := ∑ β ∈ U v R ψ S, R.c β
def P : Submodule K (MatrixMvPolynomialCondition n K) := range e.mulVecLin ⊓ lo L (aaImpl v R ψ S) 0
variable {L' v R e ψ B S}
theorem indicatorMin : k ∈ U v R ψ S ↔ S * dNotMemAdjoin v (R.z k) < dNotMemAdjoin v (ψ *ᵥ R.z k) := by simp [U]
theorem tMembership : aaImpl v R ψ S ∈ T := sum_mem fun β _ => gam_2 R β
theorem avImpl (k : Fin R.m) : R.α k (aaImpl v R ψ S) = (∑ β ∈ U v R ψ S, R.A β k : ℤ) := by simp only [aaImpl, map_sum, isAdicCompleteIdeal_2, Int.cast_sum]
theorem inrFIff : Zd L (n * n) (aaImpl v R ψ S) := (cardIdentityEqZero R tMembership).2 fun k => ⟨_, (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (n : ℤ)
  fun β _ => ((R.co β).2.2 k).2).trans (by
    rw [nsmul_eq_mul]; push_cast; gcongr; exact (card_le_univ _).trans ((Fintype.card_fin _).trans_le (CoeffConstantZeroCondition.card R)))), avImpl k⟩
theorem rangeIff_2 (h : subringInProof_5 L e) : y ∈ range e.mulVecLin ↔ e *ᵥ y = y :=
  ⟨fun ⟨x, m⟩ => by rw [← m, mulVecLin_apply, mulVec_mulVec, h.1], fun m => ⟨y, m⟩⟩
theorem rangeMembership_22 (h : subringInProof_5 L e) (a : x ∈ P v R e ψ S) : (∀ w ∈ range e.mulVecLin, ad L K x *ᵥ w ∈ range e.mulVecLin) ∧
    ∀ w ∈ P v R e ψ S, ad L K x *ᵥ w ∈ P v R e ψ S :=
  have := fun w m => (rangeIff_2 h).2 (colIdentity (y := w) h ((rangeIff_2 h).1 a.1) ((rangeIff_2 h).1 m))
  ⟨this, fun w m => ⟨this w m.1, comapMulVecLinMem a.2 m.2⟩⟩
variable [CharZero K]
theorem overSpec (σ : K ≃+* K) (i : ∀ x, v.ν (σ x) = v.ν x) (p : ψ.map σ = ψ) (t : ∀ s, σ ∘ s ∈ T ↔ s ∈ T) :
    σ ∘ aaImpl v R ψ S = aaImpl v R ψ S := by
  have b : ∀ x y, σ ∘ (ad L K x *ᵥ y) = ad L K (σ ∘ x) *ᵥ (σ ∘ y) := fun x y => by rw [mulVecDotProductEq_7, algebraMapIdentity_2]
  have u : ∀ s ∈ T, ∃ s' ∈ T, s = σ ∘ s' := fun s m =>
    have : s = σ ∘ σ.symm ∘ s := funext fun k => by simp
    ⟨_, (t _).1 (this ▸ m), this⟩
  have a : ∀ k, ∀ s ∈ T, ad L K (σ ∘ s) *ᵥ (σ ∘ R.z k) = σ (R.α k s) • (σ ∘ R.z k) := fun k s m => by
    rw [← b, ((R.mulEqDiagonal_2 s m).2 k).1, WeilRestrictionEmbeddings.mapsEq]
  have o : ∀ k, σ ∘ R.z k ≠ 0 := fun k z => (R.continuousLinearMapProj k).1 (WeilRestrictionEmbeddings.subMemSubmodule_2 σ (z.trans (WeilRestrictionEmbeddings.valueEqZero_36 σ).symm))
  choose τ l w using fun k => (sigmaInProof R (y := σ ∘ R.z k) fun s m => let ⟨s', m', q⟩ := u s m; ⟨_, q ▸ a k s' m'⟩).resolve_left
    fun m => (R.continuousLinearMapProj k).1 ((R.continuousLinearMapProj k).2.1.symm.trans ((R.continuousLinearMapProj k).2.2.2 _ ((t _).1 m)))
  have c : ∀ k, ∀ s ∈ T, R.α (τ k) (σ ∘ s) = σ (R.α k s) := fun k s m => smul_left_injective K (o k) (show _ • _ = _ • _ by
    rw [← a k s m, ← w, mulVec_smul, ((R.mulEqDiagonal_2 _ ((t s).2 m)).2 _).1, smul_comm])
  have m : ∀ {n} (y : MatrixMvPolynomialCondition n K), dNotMemAdjoin v (σ ∘ y) = dNotMemAdjoin v y := fun y => iSup_congr fun k => i _
  rw [show σ ∘ aaImpl v R ψ S = ∑ β ∈ U v R ψ S, σ ∘ R.c β from funext fun k => by simp [aaImpl]]
  refine sum_bijective τ (Finite.injective_iff_bijective.1 fun j k q => R.inj _ _ fun s m => σ.injective (by
    rw [← c j s m, q, c k s m])) (fun k => ?_) fun k _ => ?_
  · rw [indicatorMin, indicatorMin, ← m, ← m (ψ *ᵥ R.z k), mulVecDotProductEq_7, p, ← w, mulVec_smul, mulInvMulMulMulCommEq, mulInvMulMulMulCommEq, mul_left_comm,
      mul_lt_mul_iff_right₀ (v.ν.pos fun z => o k (by rw [← w, z, zero_smul]))]
  · have q : σ ∘ R.c k = (l (R.valuationSubringInProof_2 k) * l k) • R.c (τ k) := by
      rw [MemLineSpanInclData.c, b, ← w, ← w, R.inj (τ (R.valuationSubringInProof_2 k)) (R.valuationSubringInProof_2 (τ k)) fun s m => by
        obtain ⟨s, m', rfl⟩ := u s m
        rw [c _ s m', ((R.mulEqDiagonal_2 _ m).2 _).2, c k s m', ((R.mulEqDiagonal_2 s m').2 k).2, map_neg], mulVec_smul, matrixMapSmulEq, smul_mulVec, smul_smul, MemLineSpanInclData.c]
    have := c k _ (gam_2 R k)
    rw [q, map_smul, starIdentity, starIdentity, map_ofNat, smul_eq_mul, mul_eq_right₀ two_ne_zero] at this
    rw [q, this, one_smul]
variable (h : subgroupInProof_4 L' v R e ψ B S)
include h
theorem subgroupInProof_4.mulEqSubmonoid : (∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k) ∧ ∀ k, e *ᵥ R.z k = R.z k → (k ∈ U v R ψ S ↔ 0 < ∑ β ∈ U v R ψ S, R.A β k) := by
  obtain ⟨B1Impl, BSImpl, B2Impl⟩ := h.nu
  have S1 := B1Impl.trans_lt BSImpl
  have a : ∀ k ∈ U v R ψ S, e *ᵥ R.z k = R.z k := fun k m => (h.hy.ez.2 k).resolve_right fun z => (indicatorMin.1 m).not_ge (logBound_23 (by
    rw [← h.psImpl.1, ← mulVec_mulVec, z, mulVec_zero]
    exact fun i => v.ν.map_zero.trans_le (mul_nonneg (by positivity) powerSeriesIdentity_21)) (mul_nonneg (by positivity) powerSeriesIdentity_21))
  refine ⟨a, fun k => h.hy.mulEqSubmonoid (fun k m => ⟨a k m, fun m' => ?_⟩) fun β k δ w w' q b c d => ?_⟩
  · have p := (mul_le_mul (h.gp k (indicatorMin.1 m)) (indicatorMin.1 m').le (mul_nonneg (by positivity) powerSeriesIdentity_21) powerSeriesIdentity_21).trans
      (matrixInProof_260 (h.genIdentity.1.1 k (a k m)) (by positivity))
    have q := B2Impl.trans (mul_le_mul_of_nonneg_left (((congrArg v.ν (starIdentity R k)).ge.trans (coeffGtLePow (gam_2 R k) k)).trans mulBoundInProof_196) (by positivity))
    have := mul_le_mul_of_nonneg_left q (show 0 ≤ S ^ 4 by positivity)
    have := mul_le_mul_of_nonneg_left p (show 0 ≤ B by positivity)
    have := pow_le_pow_right₀ S1.le (show 2 ≤ 4 by norm_num)
    nlinarith
  · obtain ⟨l, p, p'⟩ := h.hy.sumIdentity_13 w q
    have a1 : v.ν l * dNotMemAdjoin v (ψ *ᵥ R.z δ) ≤ S * dNotMemAdjoin v (R.z β) * (S * dNotMemAdjoin v (R.z k)) := by
      rw [← mulInvMulMulMulCommEq, ← mulVec_smul, ← p, ← w, mulVec_mulVec, h.psImpl.2, ← mulVec_mulVec, w]
      exact mulBoundInProof_196.trans (mul_le_mul (not_lt.1 (mt indicatorMin.2 b)) (not_lt.1 (mt indicatorMin.2 c)) powerSeriesIdentity_21 (mul_nonneg (by positivity) powerSeriesIdentity_21))
    have a2 : dNotMemAdjoin v (R.z k) ≤ v.ν l * (dNotMemAdjoin v (R.z (R.valuationSubringInProof_2 β)) * dNotMemAdjoin v (R.z δ)) := by
      rw [p', mulInvMulMulMulCommEq]; exact mul_le_mul_of_nonneg_left mulBoundInProof_196 (v.ν.nonneg l)
    have a3 := matrixInProof_260 (h.genIdentity.2.1.1 β w) (by positivity)
    rw [w, (h.hy.valuationSubringInProof_2 β w).1] at a3
    have a4Impl : 0 < S ^ 2 * (v.ν l * dNotMemAdjoin v (R.z δ)) := mul_pos (by positivity) (mul_pos (v.ν.pos fun z => (R.continuousLinearMapProj k).1 (by
      rw [p', z, zero_smul])) (valuePos_17 (R.continuousLinearMapProj δ).1))
    have := mul_le_mul_of_nonneg_left (h.gp δ (indicatorMin.1 d)) (v.ν.nonneg l)
    have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (sq_nonneg S) (powerSeriesIdentity_21 (v := v) (y := R.z β)))
    have := mul_lt_mul_of_pos_left (a3.trans_lt BSImpl) a4Impl
    nlinarith
theorem subgroupInProof_4.aevalEqSupport : e *ᵥ aaImpl v R ψ S = aaImpl v R ψ S := by
  rw [aaImpl, mulVec_sum]; exact sum_congr rfl fun β m => colIdentity h.hy.smImpl (h.mulEqSubmonoid.1 β m) (h.hy.valuationSubringInProof_2 β (h.mulEqSubmonoid.1 β m)).1
theorem subgroupInProof_4.valuationBound_7 (m : y ∈ P v R e ψ S) : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0 := fun k w => by_contra fun o =>
  ((h.mulEqSubmonoid.2 k (h.mulEqSubmonoid.1 k w)).1 w).not_ge (iBound_3 tMembership avImpl m.2 o)
theorem subgroupInProof_4.inlGtInr : diagonalFMembership (P v R e ψ S) (e - ∑ β ∈ U v R ψ S, R.π β) := ⟨fun y => zModIff R ((P v R e ψ S).comap (mulVecLin _)) (by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec, sum_eq_zero (s := U v R ψ S)
      fun k _ => (R.continuousLinearMapProj k).2.2.2 _ (R.dec y).1, sub_zero]
    exact ⟨⟨_, rfl⟩, yMembership_2 le_rfl (finsuppStrictBound R tMembership (h.hy.ez.1 _ (R.dec y).1))⟩) fun k _ => by
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, sum_mulVec]
    by_cases m : k ∈ U v R ψ S
    · rw [sum_eq_single_of_mem k m fun j _ q => (R.continuousLinearMapProj k).2.2.1 j q, (R.continuousLinearMapProj k).2.1, h.mulEqSubmonoid.1 k m, sub_self]; exact zero_mem _
    rw [sum_eq_zero fun j q => (R.continuousLinearMapProj k).2.2.1 j fun z => m (z ▸ q), sub_zero]
    obtain w | w := h.hy.ez.2 k <;> rw [w]
    exacts [⟨⟨_, w⟩, yMembership_2 (not_lt.1 (mt (h.mulEqSubmonoid.2 k w).2 m)) (mvPolynomialInProof_113 R tMembership (avImpl k))⟩, zero_mem _],
  fun y m => by rw [sub_mulVec, sum_mulVec, sum_eq_zero (h.valuationBound_7 m), sub_zero, (rangeIff_2 h.hy.smImpl).1 m.1]⟩
omit [CharZero K] in
theorem subgroupInProof_4.low (m : ∀ k ∈ U v R ψ S, R.π k *ᵥ y = 0) (p : 0 ≤ s) (a : subringInProof v s y) : subringInProof v (S * (B * s)) (ψ *ᵥ y) := by
  obtain ⟨B1Impl, BSImpl, -⟩ := h.nu
  have S1 := B1Impl.trans_lt BSImpl
  have := h.genIdentity.1.2 _ (R.dec y).1 (B * s) (by positivity) fun k _ => (coeffGtLePow (R.dec y).1 k).trans
    (logBound_23 (subringInProof_206 h.genIdentity.2.2.2 B1Impl p a) (by positivity))
  rw [mulVec_mulVec, h.psImpl.1] at this
  rw [← sub_add_cancel y (∑ k, R.π k *ᵥ y), mulVec_add, mulVec_sum]
  refine (subringInProof_39 this (by gcongr)).add (subringMembership_59 _ (by positivity) fun k _ => subringInProof_39 subringInProof_302 ?_)
  by_cases w : k ∈ U v R ψ S
  · rw [m k w, mulVec_zero]; exact logBound_23 (fun i => v.ν.map_zero.trans_le (by positivity)) (by positivity)
  have := logBound_23 ((h.genIdentity.2.2.2 k).inlIdentity a (by positivity) p) (by positivity)
  obtain ⟨c, q⟩ := existsSubmoduleMemSpanSingleton R k y
  rw [← q, mulInvMulMulMulCommEq] at this
  rw [← q, mulVec_smul, mulInvMulMulMulCommEq]
  exact (mul_le_mul_of_nonneg_left (not_lt.1 (mt indicatorMin.2 w)) (v.ν.nonneg c)).trans ((mul_left_comm _ _ _).trans_le (by gcongr))
theorem subgroupInProof_4.isOpenMemTarget (l : Q ≤ range e.mulVecLin) (a : ∀ y ∈ Q, ∀ s, 0 ≤ s → subringInProof v s y → subringInProof v (S * (B * s)) (ψ *ᵥ y)) :
    CondSuccCondition v ((B / S) ^ 2) Q (lo L (aaImpl v R ψ S) 0) ∧ Module.finrank K Q ≤ Module.finrank K (P v R e ψ S) := by
  obtain ⟨B1Impl, BSImpl, -⟩ := h.nu
  have S1 := B1Impl.trans_lt BSImpl
  have r : (B / S) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).2 BSImpl) two_ne_zero
  have b : ∀ y ∈ Q, ∀ s, 0 ≤ s → subringInProof v s y → subringInProof v ((B / S) ^ 2 * s) (y - (e - ∑ β ∈ U v R ψ S, R.π β) *ᵥ y) := fun y m s p q => by
    rw [sub_mulVec, (rangeIff_2 h.hy.smImpl).1 (l m), sub_sub_cancel, sum_mulVec]
    refine subringMembership_59 _ (by positivity) fun k w => subringInProof_39 subringInProof_302 (le_of_mul_le_mul_left ?_ (show 0 < S ^ 3 by positivity))
    have := logBound_23 (h.genIdentity.2.2.1 k y _ (by positivity) (a y m s p q)) (by positivity)
    obtain ⟨c, t⟩ := existsSubmoduleMemSpanSingleton R k y
    rw [← t, mulVec_smul, mulInvMulMulMulCommEq] at this
    rw [← t, mulInvMulMulMulCommEq, mul_left_comm]
    exact ((mul_le_mul_of_nonneg_left (h.gp k (indicatorMin.1 w)) (v.ν.nonneg c)).trans this).trans_eq (by field_simp)
  refine ⟨fun y m s p q => ⟨_, (h.inlGtInr.1 y).2, ?_, b y m s p q⟩, LinearMap.finrank_le_finrank_of_injective
    (f := (mulVecLin _).restrict fun y _ => h.inlGtInr.1 y) ((injective_iff_map_eq_zero _).2 fun y z => Subtype.ext (by_contra fun o => ?_))⟩
  · simpa only [sub_sub_cancel] using subringInProof_103 q (subringInProof_39 (b y m s p q) (mul_le_of_le_one_left p r.le))
  · have := b y y.2 _ powerSeriesIdentity_21 subringInProof_302
    rw [show _ *ᵥ y.1 = 0 from congrArg Subtype.val z, sub_zero] at this
    exact (mul_lt_of_lt_one_left (valuePos_17 o) r).not_ge (logBound_23 this (mul_nonneg (sq_nonneg _) powerSeriesIdentity_21))
theorem subgroupInProof_4.overEqLift (m : k ∈ U v R ψ S) (a : x ∈ P v R e ψ S) : (∀ y ∈ P v R e ψ S, aaImpl v R ψ S ⬝ᵥ isKillingDistinct L K *ᵥ ad L K x *ᵥ y = 0) ∧
    ∀ g ∈ subgroupInProof_42 L (range e.mulVecLin), g ∈ subgroupInProof_42 L (P v R e ψ S) → aaImpl v R ψ S ⬝ᵥ isKillingDistinct L K *ᵥ g.1 *ᵥ x = aaImpl v R ψ S ⬝ᵥ isKillingDistinct L K *ᵥ x := by
  have t : ∀ y, aaImpl v R ψ S ⬝ᵥ isKillingDistinct L K *ᵥ y = kkImpl R k * ((ad L K y * e).trace - (ad L K y * (e - ∑ β ∈ U v R ψ S, R.π β)).trace) :=
    fun y => by
      rw [mul_sub (ad L K y), trace_sub, sub_sub_cancel, Finset.mul_sum, trace_sum, Finset.mul_sum, aaImpl, sum_dotProduct]
      exact sum_congr rfl fun β w => by rw [traceIdentity_35, h.hy.kkImpl (h.mulEqSubmonoid.1 β w) (h.mulEqSubmonoid.1 k m)]
  have j : diagonalFMembership (range e.mulVecLin) e := ⟨fun y => ⟨y, rfl⟩, fun y => (rangeIff_2 h.hy.smImpl).1⟩
  have b := rangeMembership_22 h.hy.smImpl a
  exact ⟨fun y w => by rw [t, j.colIdentity b.1 (rangeMembership_22 h.hy.smImpl w).1, h.inlGtInr.colIdentity b.2 (rangeMembership_22 h.hy.smImpl w).2, sub_self, mul_zero],
    fun g p q => by rw [t, t, j.cjImpl p b.1, h.inlGtInr.cjImpl q b.2]⟩
theorem subgroupInProof_4.mvPolynomialIffAeval (d : (isKillingDistinct L K).det ≠ 0) (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, y ⬝ᵥ isKillingDistinct L K *ᵥ x = 0) :
    y ∈ lo L (- -aaImpl v R ψ S) (-1) := (neg_neg (aaImpl v R ψ S)).symm ▸ matrixInProof_78 d tMembership avImpl fun x w => by
  rw [← (rangeIff_2 h.hy.smImpl).1 m, mulVec_mulVec, ← h.hy.smImpl.2.1, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, traceIdentityTraceMulCommEq]
  exact a _ ⟨⟨x, rfl⟩, comapBound_2 (h.hy.smImpl.2.2.1 _ h.aevalEqSupport).symm w⟩
theorem subgroupInProof_4.evalEqSuccAbove (m : y ∈ range e.mulVecLin) (a : ∀ x ∈ P v R e ψ S, ∀ w ∈ P v R e ψ S, y ⬝ᵥ isKillingDistinct L K *ᵥ ad L K x *ᵥ w = 0) :
    ∑ k, R.π k *ᵥ y ∈ range e.mulVecLin ∧ ∀ x ∈ P v R e ψ S, (∑ k, R.π k *ᵥ y) ⬝ᵥ isKillingDistinct L K *ᵥ x = 0 := by
  refine ⟨sum_mem fun k _ => ?_, fun x w => ?_⟩
  · obtain ⟨c, q⟩ := existsSubmoduleMemSpanSingleton R k y
    by_cases o : R.π k *ᵥ y = 0
    · rw [o]; exact zero_mem _
    · rw [← q]; exact Submodule.smul_mem _ _ ⟨_, h.hy.rtImpl ((rangeIff_2 h.hy.smImpl).1 m) o⟩
  rw [← (Function.Involutive.bijective (valuationSubringEqK R)).sum_comp, sum_dotProduct]
  refine sum_eq_zero fun k _ => (mulIdentity_5 k y x).trans ?_
  by_cases o : R.π k *ᵥ x = 0
  · rw [o, mulVec_zero, dotProduct_zero]
  obtain ⟨c, q⟩ := existsSubmoduleMemSpanSingleton R k x
  have b := h.hy.rtImpl ((rangeIff_2 h.hy.smImpl).1 w.1) o
  have := a (R.c k) ⟨⟨_, colIdentity h.hy.smImpl b (h.hy.valuationSubringInProof_2 k b).1⟩, yMembership_2 le_rfl (finsuppStrictBound R tMembership (gam_2 R k))⟩ _
    ⟨⟨_, b⟩, yMembership_2 (iBound_3 tMembership avImpl w.2 o) (mvPolynomialInProof_113 R tMembership (avImpl k))⟩
  rw [((R.mulEqDiagonal_2 _ (gam_2 R k)).2 k).1, starIdentity, mulVec_smul, dotProduct_smul, smul_eq_zero] at this
  rw [← q, mulVec_smul, dotProduct_smul, this.resolve_left two_ne_zero, smul_zero]
omit h
theorem subfieldInProof_56 {c : ℕ} {r r' : ℝ} (p : subfieldInProof_2 L v c Q x r g) (l : r ≤ r') : subfieldInProof_2 L v c Q x r' g :=
  let ⟨s, a, b, q⟩ := p; ⟨s, a, b, fun g m => let ⟨y, m, t, w⟩ := q g m; ⟨y, m, subringInProof_39 t l, w⟩⟩

set_option maxHeartbeats 600000 in
theorem aevalLeEval (idealSpan_3 : ContinuousFderivCondition) (genIdentity : ExpLieCondition) (fa : subalgebraInProof_13) (un : MvPolynomialSubringCondition_4) (xIdentity_6 : MvPolynomialSubgroupCondition_2) : MvPolynomialLinearMapCondition := by
  intro n n'
  obtain ⟨c₀, genIdentity⟩ := genIdentity n n'
  refine ⟨c₀ + n * n + 3 ^ (n + n + 1), fun c hc => ?_⟩
  have h3 := Nat.le_of_add_right_le hc
  replace hc := Nat.le_of_add_left_le hc
  obtain ⟨C₃, genIdentity⟩ := genIdentity c (by omega)
  obtain ⟨C₁, fa⟩ := fa c
  obtain ⟨C₂, un⟩ := un c
  obtain ⟨_, xIdentity_6⟩ := xIdentity_6 c
  refine ⟨(C₃ + 1) * ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1)), fun L L' K _ _ T T' R R' v b e e' ψ pd i j l => ?_⟩
  obtain ⟨b0Impl, d, ok⟩ := b1Impl pd.ok.1
  replace ok := ok C₃
  have addBound_13 : b ≤ b ^ (C₃ + 1) := le_self_pow₀ b0Impl C₃.succ_ne_zero
  have boundedDegreeMvPolynomial_6 : b ^ C₃ ≤ b ^ (C₃ + 1) := pow_le_pow_right₀ b0Impl C₃.le_succ
  rw [pow_mul] at l ⊢
  generalize b ^ (C₃ + 1) = B at *
  have B1Impl := b0Impl.trans addBound_13
  have finrankEqSubmodule : ∀ {k k'}, k ≤ k' → B ^ k ≤ B ^ k' := pow_le_pow_right₀ B1Impl
  obtain ⟨s, s0, hs⟩ : ∃ s, 0 ≤ s ∧ s ^ 3 ^ (n + n + 1) = v.ν (ψ i j) :=
    ⟨_, by positivity, Real.rpow_inv_natCast_pow (v.ν.nonneg _) (by positivity)⟩
  have BsImpl : B ^ (C₁ + 2 * C₂ + 2) < s := lt_of_pow_lt_pow_left₀ _ s0 (by rwa [hs, ← pow_mul])
  have s1 := ((one_le_pow₀ B1Impl).trans_lt BsImpl).le
  obtain ⟨k, kl, gp⟩ := completionIdentity (Sum.elim (fun k => dNotMemAdjoin v (ψ *ᵥ R.z k) / dNotMemAdjoin v (R.z k)) fun k => dNotMemAdjoin v (ψ *ᵥ R'.z k) / dNotMemAdjoin v (R'.z k)) s1
  have NumberFieldIndepConditionCondition : (s ^ 3 ^ k) ^ 3 ≤ v.ν (ψ i j) := by
    rw [← hs, ← pow_mul, ← pow_succ]
    have := CoeffConstantZeroCondition.card R; have := CoeffConstantZeroCondition.card R'
    simp only [Fintype.card_sum, Fintype.card_fin] at kl
    exact pow_le_pow_right₀ s1 (Nat.pow_le_pow_right three_pos (by omega))
  have modularFormEta : s ≤ s ^ 3 ^ k := le_self_pow₀ s1 (by positivity)
  generalize s ^ 3 ^ k = S at *
  replace BsImpl := BsImpl.trans_le modularFormEta
  have BSImpl : B < S := (le_self_pow₀ B1Impl (by omega)).trans_lt BsImpl
  have S1 := B1Impl.trans_lt BSImpl
  have smImpl := pd.psImpl.1.1
  have G : ∀ T T' (R : MemLineSpanInclData L T) (R' : MemLineSpanInclData L T'), RangeIsAlgClosedCondition L' R v R' c b e e' ψ → (∀ k, S < dNotMemAdjoin v (ψ *ᵥ R.z k) / dNotMemAdjoin v (R.z k) →
      S ^ 3 ≤ dNotMemAdjoin v (ψ *ᵥ R.z k) / dNotMemAdjoin v (R.z k)) → subgroupInProof_4 L' v R e ψ B S := fun T T' R R' pd gp => by
    have hy := (idealSpan_3 n n' L L' K T R e e' ψ d (b1Impl pd.ok.2).2.1 pd.psImpl.1 pd.psImpl.2.1).2.2
    have m : ∀ {m} (φ : Matrix (Fin m) (Fin n) K), R.subgroupInProof_3 v e φ (b ^ C₃) → R.subgroupInProof_3 v e φ B := fun φ a =>
      ⟨fun i w j k => (a.1 i w j k).trans boundedDegreeMvPolynomial_6, fun s t r p q => subringInProof_39 (a.2 s t r p q) (by gcongr)⟩
    have := genIdentity L L' K T T' R R' v b e e' ψ pd
    obtain ⟨x, q⟩ := Nat.dvd_factorial two_pos (show 2 ≤ 2 * c by have := ok.1; omega)
    refine ⟨⟨smImpl, pd.psImpl.2.1, ⟨hy.1, fun k => (hy.2 k).1⟩, fun k => (hy.2 k).2.2⟩, ⟨pd.psImpl.1.2.2.1, pd.psImpl.1.2.2.2.2⟩,
      ⟨m ψ this.1, m e this.2.1, fun k y s p q => subringInProof_39 (pd.valuationLePow.2.2.2.2.1 k y s p q) (by gcongr),
        fun k => valGtBound (pd.valuationLePow.2.2.1 k) addBound_13⟩, ⟨B1Impl, BSImpl, ok.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩,
      fun k a => (le_div_iff₀ (valuePos_17 (R.continuousLinearMapProj k).1)).1 (gp k ((lt_div_iff₀ (valuePos_17 (R.continuousLinearMapProj k).1)).2 a))⟩
    rw [q, Nat.cast_mul, mul_assoc, map_mul, Nat.cast_ofNat]
    exact mul_le_of_le_one_right (v.ν.nonneg _) (WeilRestrictionEmbeddings.natAbsIsNonarchimedean ((isIntegral_natCast _).mul (.det fun _ _ => isIntegral_intCast _)))
  have h := G T T' R R' pd fun k => gp (.inl k)
  have h' := G T' T R' R ⟨pd.ok, ⟨pd.psImpl.1, pd.psImpl.2.2, pd.psImpl.2.1⟩, pd.valuationLePow.1, pd.valuationLePow.2.1, pd.valuationLePow.2.2.2.1, pd.valuationLePow.2.2.1, pd.valuationLePow.2.2.2.2.2,
    pd.valuationLePow.2.2.2.2.1⟩ fun k => gp (.inr k)
  have matrixInProof_62 : Zd L c (aaImpl v R ψ S) := WeilRestrictionEmbeddings.topUniqueBiSupMono inrFIff (by omega)
  have la := subringInProof_39 ((genIdentity L L' K T T' R R' v b e e' ψ pd).2.2 _ tMembership matrixInProof_62) boundedDegreeMvPolynomial_6
  have la' := subringInProof_39 la (le_self_pow₀ B1Impl (Nat.succ_ne_zero 1))
  replace xIdentity_6 := (xIdentity_6 n L K v b pd.ok.1).1
  have sub : Lie.Sub L (range e.mulVecLin) := fun x p y q => (rangeIff_2 smImpl).2 (colIdentity smImpl ((rangeIff_2 smImpl).1 p) ((rangeIff_2 smImpl).1 q))
  have zMod_34 := (rangeIff_2 smImpl).2 h.aevalEqSupport
  have r1 : S⁻¹ < 1 := inv_lt_one_of_one_lt₀ S1
  have dualInProof_5 : B ^ C₁ * (B / S) ^ 2 ≤ S⁻¹ := by
    rw [div_pow, ← mul_div_assoc, ← pow_add, div_le_iff₀ (by positivity), pow_two, inv_mul_cancel_left₀ (by positivity)]
    exact (finrankEqSubmodule (by omega)).trans BsImpl.le
  have U1Impl := (un n L K v _ ((b1Impl ok).2.2 1) _ _ S⁻¹ matrixInProof_62 la' sub zMod_34 (by positivity) (r1.le.trans (one_le_pow₀ B1Impl))).2
  have U2Impl := (un n L K v _ ((b1Impl ok).2.2 1) _ _ _ (topUniqueIcc matrixInProof_62) (fun k => (v.ν.map_neg _).trans_le (la' k)) sub (neg_mem zMod_34)
    (by positivity) le_rfl).1
  replace fa := fun Q => fa n L K v B ok _ _ _ (fun _ => Q) {0} matrixInProof_62 la sub zMod_34 (sq_nonneg _) (dualInProof_5.trans_lt r1) rfl
  clear genIdentity un G gp idealSpan_3
  obtain ⟨β, m⟩ : (U v R ψ S).Nonempty := by_contra fun o => by
    have := h.low (y := Pi.single j 1) (fun k m => (o ⟨k, m⟩).elim) one_pos.le (fun k => by rw [Pi.single_apply]; split_ifs <;> simp) i
    rw [mulVec_single_one, mul_one] at this
    exact (NumberFieldIndepConditionCondition.trans this).not_gt (by nlinarith [mul_pos (one_pos.trans S1) (one_pos.trans S1)])
  have w : ∀ u, subfieldInProof_2 L v c (range e.mulVecLin) (aaImpl v R ψ S) S⁻¹ u → ∀ y s, 0 ≤ s → subringInProof v s y → subringInProof v s (u.1 *ᵥ y) := fun u p y s q t => by
    simpa using ((valGtBound (U1Impl u p).2.1 (mul_inv_le_one_of_le₀ ((pow_mul B _ _).ge.trans ((finrankEqSubmodule (by omega)).trans BsImpl.le))
      (by positivity))).add matrixMatrix_2).inlIdentity t one_pos.le q
  have key : ∀ Q ≤ range e.mulVecLin, (∀ x ∈ Q, ∀ y ∈ Q, ad L K x *ᵥ y ∈ Q) → (∀ y ∈ Q, ∀ s, 0 ≤ s → subringInProof v s y →
      subringInProof v (S * (B * s)) (ψ *ᵥ y)) → Module.finrank K (P v R e ψ S) ≤ Module.finrank K Q →
      ∃ u ∈ subgroupInProof_42 L (range e.mulVecLin), (P v R e ψ S).map u.1.mulVecLin = Q ∧ subringInProof v B (u.1 *ᵥ aaImpl v R ψ S) ∧
        ∀ a' ∈ range e.mulVecLin, subringInProof v (B * B) a' → (∀ y ∈ Q, (u.1 *ᵥ aaImpl v R ψ S - a') ⬝ᵥ isKillingDistinct L K *ᵥ y = 0) →
        ∃ u u', subfieldInProof_2 L v c (range e.mulVecLin) (aaImpl v R ψ S) S⁻¹ u ∧ subfieldInProof_2 L v c (range e.mulVecLin) (-aaImpl v R ψ S)
          (B ^ ((C₁ + 2 * C₂ + 2) * 3 ^ (n + n + 1))) u' ∧ a' = (u * u').1 *ᵥ aaImpl v R ψ S := fun Q a1 a2 a3 a4Impl => by
    obtain ⟨u, p, q⟩ := fa Q fun i z => by obtain rfl : i = 0 := z; exact ⟨a1, a2, (h.isOpenMemTarget a1 a3).1, a4Impl⟩
    replace p := subfieldInProof_56 p dualInProof_5
    have p' := (U1Impl u p).2.2.1
    have t : u ∈ subgroupInProof_42 L (range e.mulVecLin) := ⟨xIdentity_6 (U1Impl u p).1, fun y m => (U1Impl u p).2.2.2.1.le ⟨y, m, rfl⟩,
      fun y m => (U1Impl _ p').2.2.2.1.le ⟨y, m, rfl⟩⟩
    refine ⟨u, t, q 0 rfl, w u p _ _ (by positivity) la, fun a' m l z => ?_⟩
    have m' : aaImpl v R ψ S - u⁻¹.1 *ᵥ a' ∈ range e.mulVecLin := sub_mem zMod_34 (t.2.2 a' m)
    obtain ⟨u', p', f⟩ := U2Impl _ ⟨m', h.mvPolynomialIffAeval d m' fun x o => by
      rw [← neBotIffMemIff t.1, mulVec_sub, idealInProof_6]; exact z _ ((q 0 rfl).le ⟨x, o, rfl⟩)⟩ (subringInProof_103 la' (w _ p' _ _ (by positivity) (pow_two B ▸ l)))
    refine ⟨u, u', p, subfieldInProof_56 p' ?_, by rw [evalGtIdentity, ← neg_neg (u'.1 *ᵥ _), ← mulVec_neg, f, neg_add_eq_sub, sub_sub_cancel_left, neg_neg, idealInProof_6]⟩
    rw [← pow_mul, ← pow_add]
    exact finrankEqSubmodule ((by omega : _ ≤ C₁ + 2 * C₂ + 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
  clear U1Impl U2Impl fa w
  have lw := fun y m s => h.low (y := y) (s := s) (h.valuationBound_7 m)
  refine ⟨aaImpl v R ψ S, S⁻¹, ⟨tMembership, fun z => ((h.mulEqSubmonoid.2 β (h.mulEqSubmonoid.1 β m)).1 m).ne' (Int.cast_eq_zero.1 ((avImpl β).symm.trans (by
    rw [z, map_zero]))), h.aevalEqSupport, matrixInProof_62, fun σ i _ => overSpec σ i⟩, by positivity, ?_, ?_, fun 𝒜 is g o => ?_⟩
  · rw [← hs, inv_pow]
    exact (inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ s0 modularFormEta _).trans (pow_le_pow_right₀ S1.le hc)) (by positivity)).trans
      (one_le_pow₀ B1Impl)
  · obtain ⟨u, t, q, l, f⟩ := key (P v R' e ψ S) inf_le_left (fun x a => (rangeMembership_22 smImpl a).2) (fun y m s => h'.low (h'.valuationBound_7 m))
      (h'.isOpenMemTarget inf_le_left lw).2
    have hRangeEqZMod : u.1 *ᵥ aaImpl v R ψ S ∈ range e.mulVecLin := t.2.1 _ zMod_34
    have := h'.evalEqSuccAbove hRangeEqZMod fun x a y a' => by
      obtain ⟨x, p, rfl⟩ := q.ge a
      obtain ⟨y, p', rfl⟩ := q.ge a'
      rw [mulVecLin_apply, mulVecLin_apply, ← (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 t.1).1.colIdentity]
      exact (neBotIffMemIff t.1 _ _).trans ((h.overEqLift m p).1 y p')
    exact ⟨_, (R'.dec _).1, f _ (sub_mem hRangeEqZMod this.1) (subringInProof_206 h'.genIdentity.2.2.2 B1Impl (by positivity) l) fun y a => by
      rw [sub_sub_cancel]; exact this.2 y a⟩
  have gVImpl : ∀ g ∈ 𝒜, ∀ y ∈ range e.mulVecLin, g.1 *ᵥ y ∈ range e.mulVecLin := fun g m y p => (rangeIff_2 smImpl).2 (by
    rw [mulVec_mulVec, WeilRestrictionEmbeddings.mulIff_3.1 (is.1 m).2, ← mulVec_mulVec, (rangeIff_2 smImpl).1 p])
  have subgroupNormSq : g ∈ G L K := (is.1 o).1.1
  obtain ⟨u, t, q, -, f⟩ := key ((P v R e ψ S).map g.1.mulVecLin) (by rintro _ ⟨y, a, rfl⟩; exact gVImpl g o y a.1) (by
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, a', rfl⟩
    exact ⟨_, (rangeMembership_22 smImpl a).2 y a', (WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 subgroupNormSq).1.colIdentity x y⟩) (by
    rintro _ ⟨y, a, rfl⟩ s p q
    exact is.2 g o y _ (lw y a s p (lieLeNorm g y ▸ (subringInProof_148 one_pos.le (is.1 (inv_mem o)).1 p q).1)))
    (Submodule.equivMapOfInjective g.1.mulVecLin (Function.LeftInverse.injective (g := (g⁻¹.1 *ᵥ ·)) (lieLeNorm g)) _).finrank_eq.le
  refine f _ (gVImpl g o _ zMod_34) (subringInProof_148 one_pos.le (is.1 o).1 (by positivity) (pow_two B ▸ la')).1 ?_
  rintro _ ⟨y, a, rfl⟩
  have c : ∀ u g : GL (Fin n) K, (P v R e ψ S).map g.1.mulVecLin ≤ (P v R e ψ S).map u.1.mulVecLin → ∀ y ∈ P v R e ψ S,
      (u⁻¹ * g).1 *ᵥ y ∈ P v R e ψ S := fun u g q y a => by
    obtain ⟨x, p, z⟩ := q ⟨y, a, rfl⟩
    rwa [evalGtIdentity, show g.1 *ᵥ y = u.1 *ᵥ x from z.symm, lieLeNorm]
  rw [mulVecLin_apply, sub_dotProduct, neBotIffMemIff subgroupNormSq, ← idealInProof_6 u (g.1 *ᵥ y), neBotIffMemIff t.1, ← evalGtIdentity, sub_eq_zero]
  exact (h.overEqLift m a).2 (u⁻¹ * g) (mul_mem (inv_mem t) ⟨subgroupNormSq, gVImpl g o, gVImpl _ (inv_mem o)⟩)
    ⟨(G L K).mul_mem ((G L K).inv_mem t.1) subgroupNormSq, c u g q.ge, c g u q.le⟩
end PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
