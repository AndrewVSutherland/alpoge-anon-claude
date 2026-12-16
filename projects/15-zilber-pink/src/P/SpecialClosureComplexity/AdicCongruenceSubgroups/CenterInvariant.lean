import P.SpecialClosureComplexity.AdicCongruenceSubgroups.DivisorsDec

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SubmoduleMvPolynomialCondition
open Matrix Finset genSubgroupEquiv CoeffConstantZeroCondition
open L (mulVecDotProductEq mulIdentity_3 matrixMapSmulEq valueEqZero matrixInProof_14)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {T : Submodule K (MatrixMvPolynomialCondition n K)} (R : MemLineSpanInclData L T) {e : FlipCondition n K} {s y : MatrixMvPolynomialCondition n K} {i : ℤ}
  {k β : Fin R.m}

theorem evalInProof (a b c : MatrixMvPolynomialCondition n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [mulIdentity_3, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem finsuppStrictBound (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := addLeN.2 (by rw [(R.mulEqDiagonal_2 s t).1 y m, Int.cast_zero, zero_smul])
theorem mvPolynomialInProof_113 (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := addLeN.2 (h ▸ ((R.mulEqDiagonal_2 s t).2 k).1)
theorem cardIdentityEqZero (t : s ∈ T) {c : ℕ} : Zd L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.continuousLinearMapProj k).1 ((R.continuousLinearMapProj k).2.1.symm.trans (WeilRestrictionEmbeddings.iccISupSubtypeEq z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => valueEqZero_261 R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => zModIff R _ (le_biSup (wt L s) (i := 0) (by simp) (finsuppStrictBound R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (mvPolynomialInProof_113 R t b)⟩
theorem isMaximalIffAlgebraMap (h : subringInProof_5 L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ matrixInProof_14 L K)) inf_le_left fun b y m => by
    rw [mulVecDotProductEq, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem colIdentity (h : subringInProof_5 L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem gam_2 (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem isAdicCompleteIdeal_2 (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure filterInProof_5 (e : FlipCondition n K) : Prop where
  smImpl : subringInProof_5 L e
  sl : R.submoduleInProof_25 e
  ez : SubmoduleSubalgebraMonoConditionData R e
  valuationSubringInProof_2 : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.valuationSubringInProof_2 k) = R.z (R.valuationSubringInProof_2 k) ∧ Zd L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.valuationSubringInProof_2 k → |R.A k j| ≤ 1
open Classical in
def H (e : FlipCondition n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : FlipCondition n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem logInProof_21 : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem cardLeN_7 : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (CoeffConstantZeroCondition.card R))
theorem powPos_9 (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, logInProof_21.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ cardLeN_7)⟩
variable [CharZero K] (h : filterInProof_5 R e)
theorem subringInProof_2 (k j : Fin R.m) : R.A (R.valuationSubringInProof_2 k) j = -R.A k j ∧ R.A j (R.valuationSubringInProof_2 k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← isAdicCompleteIdeal_2, ← isAdicCompleteIdeal_2, MemLineSpanInclData.c, valuationSubringEqK, mulVecDotProductEq, map_neg, MemLineSpanInclData.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← isAdicCompleteIdeal_2, ← isAdicCompleteIdeal_2, ((R.mulEqDiagonal_2 _ (gam_2 R j)).2 k).2])⟩
include h
theorem filterInProof_5.rtImpl (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.ez.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := existsSubmoduleMemSpanSingleton R k y
  rw [← w, mulVec_mulVec, aevalElim R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, sumIdentityMulVecSumEq R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem filterInProof_5.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (y0Impl : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) y0Impl ((addLeN.1 m).symm.trans
      ((R.mulEqDiagonal_2 s t).1 y (zModIff R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.rtImpl w o, fun s t i j m q => by_contra fun z => o (valueEqZero_261 R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem filterInProof_5.aevalEqSupport (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.smImpl.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [mulVecDotProductEq, ((R.mulEqDiagonal_2 _ (h.ez.1 s t)).2 k).1, mulVecDotProductEq (R.z k), ((R.mulEqDiagonal_2 s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.continuousLinearMapProj k).1 this
omit [CharZero K] in
theorem filterInProof_5.coeffEqF (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := aEqB_2 fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact mvPolynomialIsHomogeneous_2 R h.ez (LinearMap.ker (ad L K s).mulVecLin) (R.mulEqDiagonal_2 s t).1
    (fun k w => ((R.mulEqDiagonal_2 s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem filterInProof_5.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.valuationSubringInProof_2 β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [evalInProof, ((R.mulEqDiagonal_2 s t).2 k).1, ((R.mulEqDiagonal_2 s t).2 β).1, matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.mulEqDiagonal_2 s t).1 _
      (zModIff R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.mulEqDiagonal_2 s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((primrecEqAdd R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.rtImpl (colIdentity h.smImpl w w') z⟩
theorem filterInProof_5.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.valuationSubringInProof_2 β := fun q => by rw [q, (subringInProof_2 β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.continuousLinearMapProj k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.mulEqDiagonal_2 _ (gam_2 R β)).2 k).1, isAdicCompleteIdeal_2, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.valuationSubringInProof_2 β)) *ᵥ R.z k = -R.z k := by rw [evalInProof, o, mulVec_zero, add_zero, ← c, MemLineSpanInclData.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.valuationSubringInProof_2 β w).1 d fun q => by rw [q, valuationSubringEqK, (R.co β).2.1] at a; omega)
  rw [evalInProof, b, ← MemLineSpanInclData.c, evalInProof, c, ((R.mulEqDiagonal_2 _ (gam_2 R β)).2 _).1, ((R.mulEqDiagonal_2 _ (gam_2 R β)).2 _).2, starIdentity, matrixMapSmulEq, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.valuationSubringInProof_2 β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem filterInProof_5.ratFuncEqTop (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.valuationSubringInProof_2 k, fun s t => by rw [((R.mulEqDiagonal_2 s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.valuationSubringInProof_2 k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.valuationSubringInProof_2 β)
  · exact ⟨β, fun s t => by rw [((R.mulEqDiagonal_2 s t).2 β).2, (subringInProof_2 β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.valuationSubringInProof_2 β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.valuationSubringInProof_2 β w).1 (by rw [(subringInProof_2 β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.mulEqDiagonal_2 s t).2 β).2]; push_cast; ring, q.2⟩
theorem filterInProof_5.centerInvariant (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.ratFuncEqTop w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← isAdicCompleteIdeal_2, a j _ (gam_2 R β), isAdicCompleteIdeal_2, starIdentity]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => logInProof_21.2 (b j (logInProof_21.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem filterInProof_5.mulEqPosDef (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, mulVecDotProductEq y, neg_eq_zero]
  obtain v | v := h.smImpl.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, colIdentity h.smImpl (by rw [mulVec_mulVec, h.smImpl.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.smImpl.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [evalInProof, z β p, valueEqZero, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [mulVecDotProductEq, mulVecDotProductEq _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine mvPolynomialIsHomogeneous_2 R h.ez (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [mulVecDotProductEq _ s, ((R.mulEqDiagonal_2 s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.continuousLinearMapProj k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [mulVecDotProductEq, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, colIdentity h.smImpl w' (h.valuationSubringInProof_2 β w').1⟩).2 β ⟨w', o⟩
    rw [((R.mulEqDiagonal_2 _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((starIdentity R β).symm.trans z)) (R.continuousLinearMapProj β).1
theorem filterInProof_5.cardIdentity_2 (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.mulEqPosDef (β := β) (fun j => j = k ∨ j = R.valuationSubringInProof_2 k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← valuationSubringEqK R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, valuationSubringEqK]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (isMaximalIffAlgebraMap h.smImpl
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.smImpl.1]) (h.coeffEqF t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.mulEqDiagonal_2 x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem filterInProof_5.top {μ a : MatrixMvPolynomialCondition n K} (t : μ ∈ T) (z : Zd L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (cardIdentityEqZero R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (isMaximalIffAlgebraMap h.smImpl (by rw [mulVec_mulVec, h.smImpl.1]) (h.coeffEqF (h.ez.1 μ t) fun k p => by
        rw [h.aevalEqSupport p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (gam_2 R β)), by
    rw [mulVec_sub, mulVec_smul, MemLineSpanInclData.c, colIdentity h.smImpl w (h.valuationSubringInProof_2 β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.ratFuncEqTop w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, isAdicCompleteIdeal_2, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.centerInvariant w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (powPos_9 w).1)
  nlinarith
theorem filterInProof_5.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    Zd L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (powPos_9 (logInProof_21.1 m)).1 (powPos_9 (logInProof_21.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (gam_2 R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, isAdicCompleteIdeal_2, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, MemLineSpanInclData.c, colIdentity h.smImpl (logInProof_21.1 m) (h.valuationSubringInProof_2 β (logInProof_21.1 m)).1], (cardIdentityEqZero R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (powPos_9 p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact cardLeN_7
  · rw [← h.centerInvariant p g a, mul_assoc, ← h.centerInvariant p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.centerInvariant (logInProof_21.1 m) (gam_2 R k) (isAdicCompleteIdeal_2 R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem mvPolynomialEqAdjoin (idealSpan_3 : ContinuousFderivCondition) : IsAlgClosedDenCondition := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d smImpl sl t z o ta a0 singleIdentity matrixInProof_62 => by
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
