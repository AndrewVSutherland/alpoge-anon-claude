import P.PureShimuraVarieties.HermitianSymmetricDomains.MulVecSumNil

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : LieLattice n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def fromBlocksIdentity (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | PpImpl L y b ∧ (matrixInProof_17 L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def primrecGtUnpair_2 (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem continuousInProof_11 {R : Type} [RCLike R] : Continuous (ad L R) := (matrixInProof_14 L R).continuous_of_finiteDimensional
theorem isUnitDet_10 (m : b ∈ fromBlocksIdentity L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem evalIff_5 (m : b ∈ fromBlocksIdentity L y) : y' = primrecGtUnpair_2 L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, primrecGtUnpair_2, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (isUnitDet_10 m)],
    fun e => by rw [primrecGtUnpair_2, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (isUnitDet_10 m), one_mulVec]⟩
theorem continuousAtInProof_3 (m : b ∈ fromBlocksIdentity L y) : ContinuousAt (primrecGtUnpair_2 L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (isUnitDet_10 m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem convexInProof : Convex ℝ (fromBlocksIdentity L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [PpImpl, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ pts L)
include h
theorem matrixEqZero_24 : 0 ∈ fromBlocksIdentity L y ∧ y = primrecGtUnpair_2 L y 0 := by
  have : 0 ∈ fromBlocksIdentity L y := ⟨by simp [PpImpl], by simpa [valueEqZero] using matrixPosDef h⟩
  exact ⟨this, (evalIff_5 this).2 (by simp [valueEqZero])⟩
theorem finitePlaceLeOne {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (matrixInProof_17 L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((matrixPosDef h).dotProduct_mulVec_pos d))
theorem expIdentity_169 (p : PpImpl L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (matrixInProof_17 L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ fromBlocksIdentity L y ∧ ∃ Y, PpImpl L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = HsImpl L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (finitePlaceLeOne h s (c.mulVecMulVecSmulMulVecEq a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (mulMemOfReal (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ fromBlocksIdentity L y := ⟨p, o.matrixPosDef_10 h _ lt⟩
  exact ⟨m, _, mulVecSumSumNegDistrib h _, ((evalIff_5 m).2 e).trans ((evalIff_5 m).2 (o.centerInvariant h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.prodMemF h _ _⟩
theorem expIdentity_27 (m : b ∈ fromBlocksIdentity L y) : ∃ Y, PpImpl L y Y ∧ primrecGtUnpair_2 L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (expIdentity_169 h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((evalIff_5 m).1 rfl)).2
theorem expIdentity_236 (p : PpImpl L y Y) : ∃ b ∈ fromBlocksIdentity L y, exp (ad L ℝ Y) *ᵥ y = primrecGtUnpair_2 L y b := by
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = HsImpl L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ fromBlocksIdentity L y := ⟨mulVecSumSumNegDistrib h _, o.matrixPosDef_10 h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (evalIff_5 m).2 (o.centerInvariant h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem isCompactLeMul : IsCompact {b | PpImpl L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (matrixInProof_17 L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine existsValuationSubringAlgebraMap (matrixPosDef h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (matrixInProof_17 L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.mulEqDiagonal_2 a m
    have := finitePlaceLeOne h s k d
    have := finitePlaceLeOne h s (p.mulEqDiagonal_2 h k) fun q => d (by rw [← sumIffAeval h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [matrixInProof_17, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, traceIdentity]
variable (L) in
def submoduleInProof_26 (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (PpImpl L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (matrixInProof_17 L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem isClosedSubmodule_2 {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (submoduleInProof_26 L y W) := by
  have := isCompact_iff_compactSpace.1 ((isCompactLeMul h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | PpImpl L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (matrixInProof_17 L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem submoduleIdentity_235 : submoduleInProof_26 L y {y} = primrecGtUnpair_2 L y '' fromBlocksIdentity L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (expIdentity_169 h p.1 p.2 e).1, ((evalIff_5 (expIdentity_169 h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (evalIff_5 m).1 e.symm⟩⟩
theorem statement_eq_proof_type (k : z ∈ pts L) (t : matrixInProof_21 L z = matrixInProof_21 L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := mulIdentity_3 (L := L) y z
  rw [valueEqZero_359 h (t ▸ matrixEqY), valueEqZero] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (matrixPosDef h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [matrixInProof_17, neg_mulVec, ← mulVec_mulVec, mulVec_sub (matrixInProof_21 L y), matrixEqY, ← t, matrixEqY, dotProduct_neg, star_trivial, traceIdentity, subIdentity,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem isClosedIdentity : hermitianDomain L y = primrecGtUnpair_2 L y '' fromBlocksIdentity L y ∧ IsClosed (hermitianDomain L y) := by
  suffices hermitianDomain L y = primrecGtUnpair_2 L y '' fromBlocksIdentity L y from ⟨this, this ▸ submoduleIdentity_235 h ▸ isClosedSubmodule_2 h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((convexInProof.isPreconnected.image _ fun b m => (continuousAtInProof_3 m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (matrixEqZero_24 h).1, (matrixEqZero_24 h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := expIdentity_27 h m
      exact e ▸ p.expMemPts h))
  let W := {z | matrixInProof_21 L z = matrixInProof_21 L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := existsValuationSubringAlgebraMap (matrixPosDef h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold matrixInProof_21; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [matrixInProof_17, neg_mulVec, ← mulVec_mulVec, ← show matrixInProof_21 L z = matrixInProof_21 L y from m.1, matrixEqY, dotProduct_neg, traceIdentity, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have disjointCen : ∀ x ∈ primrecGtUnpair_2 L y '' fromBlocksIdentity L y, x ∉ submoduleInProof_26 L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : matrixInProof_21 L z = matrixInProof_21 L y := t
    obtain ⟨Y, q, r, -⟩ := expIdentity_27 h m
    obtain ⟨-, Y', q', r', -⟩ := expIdentity_169 (y := z) ⟨c, show (matrixInProof_17 L z).PosDef by rw [matrixInProof_17, t]; exact h.2⟩ (by rw [PpImpl, t]; exact p.1)
      (by rw [matrixInProof_17, t]; exact p.2) e
    obtain rfl := zEqY h q (by rw [PpImpl, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (submoduleIdentity_235 h ▸ isClosedSubmodule_2 h isCompact_singleton) (isClosedSubmodule_2 h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      disjointCen x m.2.1 m.2.2)).resolve_right fun s => disjointCen y ⟨0, (matrixEqZero_24 h).1, (matrixEqZero_24 h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := aevalIff_3 h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := expIdentity_236 k (Y := Y) (by rw [PpImpl, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [PpImpl, ← t]; exact q.1, by rw [matrixInProof_17, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (evalIff_5 q).1 e⟩
  · obtain rfl := statement_eq_proof_type h k t d
    exact .inl ⟨b, q, e.symm⟩

end PureShimura.L
