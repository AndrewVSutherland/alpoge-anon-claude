import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul
import P.InvariantKernelsAndNorms.FundamentalDomains.DiagonalEigenvectorUnitary

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset
variable {n : ℕ} {L : LieLattice n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def matrixInProof_17 (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(isKillingDistinct L ℝ * matrixInProof_21 L y)
variable (L) in
def PpImpl (y H : Fin n → ℝ) : Prop := matrixInProof_21 L y *ᵥ H = -H
theorem addIdentity_325 (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [arithmeticEqMvPolynomial, a, c, matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]
theorem mulMemOfReal {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem iffMatrixAddMulVec : PpImpl L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [PpImpl, matrixInProof_21, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ pts L)
include h
theorem matrixPosDef : (matrixInProof_17 L y).PosDef := h.2
theorem sumIffAeval (v : Fin n → ℝ) : matrixInProof_21 L y *ᵥ matrixInProof_21 L y *ᵥ v = v := by rw [mulVec_mulVec, matrixEqOne_6 h.1, one_mulVec]
theorem matrixIdentity_114 : (matrixInProof_21 L y)ᵀ * isKillingDistinct L ℝ = isKillingDistinct L ℝ * matrixInProof_21 L y := by
  linear_combination (norm := noncomm_ring) (matrixInProof_71 h.1).isKillingDistinct (matrixEqOne_6 h.1) * matrixInProof_21 L y - (matrixInProof_21 L y)ᵀ * isKillingDistinct L ℝ * matrixEqOne_6 h.1
theorem valueEqZero_359 (e : matrixInProof_21 L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := mulMemOfReal (by rw [← neg_mulVec, ← matrixIdentity_511 h.1, ← mulVec_mulVec, e])
theorem mulVecMulVecNegMulVec (w : Fin n → ℝ) : PpImpl L y (ad L ℝ y *ᵥ w) := by rw [PpImpl, mulVec_mulVec, matrixIdentity_213 h.1, neg_mulVec]
theorem PpImpl.normLeSingle (p : PpImpl L y H) : matrixInProof_21 L y * ad L ℝ H = -(ad L ℝ H * matrixInProof_21 L y) := by rw [matrixInProof_71 h.1, p, matrixMapNegEq, neg_mul]
theorem PpImpl.sym (p : PpImpl L y H) : (ad L ℝ H)ᵀ * matrixInProof_17 L y = matrixInProof_17 L y * ad L ℝ H := by
  rw [matrixInProof_17]
  linear_combination (norm := noncomm_ring) isKillingDistinct L ℝ * p.normLeSingle h - mulIdentity_13 (L := L) H * matrixInProof_21 L y
theorem PpImpl.mulEqDiagonal_2 (p : PpImpl L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ matrixInProof_21 L y *ᵥ v = -m • matrixInProof_21 L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.normLeSingle h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem PpImpl.le (p : PpImpl L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ matrixInProof_14 L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', b1Impl, b2Impl⟩, rfl⟩
      exact ⟨_, add_le_add a1 b1Impl, addIdentity_325 a2 b2Impl⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.valueEqZero_187 a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.vIdentity_9 (p.mulEqDiagonal_2 h e)
  nth_rw 1 [matrixInProof_21] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.valueEqZero_187 e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← sumIffAeval h v, ← r, mulVec_zero])

omit h
variable (L) in
def fderivEqZero (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ matrixInProof_21 L y *ᵥ e
variable (L) in
structure MatrixDecData (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  mvPolynomialNeAeval : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ matrixInProof_21 L y *ᵥ e j = 0)
  sumMemSubmodule_2 : ∀ i, ad L ℝ (y - ∑ j, (e j + matrixInProof_21 L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ matrixInProof_21 L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem mulVecSmulColIdentity (e : Fin n → ℝ) : PpImpl L y (fderivEqZero L y e) := by
  rw [PpImpl, fderivEqZero, mulVec_smul, (matrixInProof_71 h.1).colIdentity, sumIffAeval h, mulVecDotProductEq, smul_neg]

theorem spec (p : PpImpl L y H) (c : subalgebraValuationSubring (matrixInProof_17 L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    MatrixDecData L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • fderivEqZero L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, hJImpl⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [hJImpl]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => hJImpl a ▸ c.mulVecMulVecSmulMulVecEq a y
  have f2 : ∀ a, matrixInProof_21 L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.mapDomainEqDegree c (φ := Neg.neg) (fun _ _ _ e => p.mulEqDiagonal_2 h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, matrixEqY, Function.comp_def, neg_inj] at this
    rw [← hJImpl, ← hJImpl]; exact this.symm
  have f4 : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.mapDomainEqDegree c (φ := (β + ·)) (fun _ _ _ e' => addIdentity_325 e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← hJImpl]; exact this
  have pairIdentity : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← hJImpl, c.valueEqZero_366 m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (valueEqZero_359 h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [mulVecDotProductEq y, addIdentity_2, add_mulVec, mulVec_neg, mulVec_add, f4 _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, mulVecDotProductEq (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, pairIdentity _ m, valueEqZero, zero_mulVec]
  have pairIdentity_2 : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.sumEqV y, mulVec_sum]
    simp only [hJImpl]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [pairIdentity _ m, mulVec_zero]
  have valueEqZero_24 : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = fderivEqZero L y (J a) := fun a => by
    rw [fderivEqZero, f2, mulVec_sub, mulVecDotProductEq y, mulVecDotProductEq y, pairIdentity_2, pairIdentity_2, neg_neg a, mulVecDotProductEq (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.sumEqV y), mulVec_sum]
    · simp only [hJImpl, c.eNNRealIdentity (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (pairIdentity a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (pairIdentity _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have psImpl : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (psImpl i) (psImpl j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (psImpl i).ne')
  · have k := f4 (fderivEqZero L y (J i)) 0 i (by rw [fderivEqZero, f2, mulVec_smul, addIdentity_325 (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [mulVecDotProductEq, ← valueEqZero_24, iffMatrixAddMulVec.1 (show PpImpl L y (J i - J (-i)) by rw [PpImpl, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.vIdentity_9 (f1 _), c.valueEqZero_187 (f1 _) (by linarith [psImpl i] : -i.1 < i.1).ne, sub_zero, sub_zero, valueEqZero_24, fderivEqZero, matrixMapSmulEq, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, mulVecDotProductEq H, mulVec_neg, iffMatrixAddMulVec.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, valueEqZero_24] at this
    exact this

end PureShimura.L
