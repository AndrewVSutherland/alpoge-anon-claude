import P.SpecialClosureComplexity.AdicRootDecompositions.OnePointReplace2
import P.SpecialClosureComplexity.AdicRootDecompositions.ArithmeticAction
import P.SpecialClosureComplexity.AdicRootDecompositions.ToFunMapOne

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds.SumMulVecZpowLeZpowRightTheory
open Matrix Finset PureShimura.L WeilRestrictionEmbeddings IndexIInfLeIndexIInfNeZeroTheory
section
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : MatrixMvPolynomialCondition n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
theorem yEqZero_2 (d : Zd L c x) (m : y ∈ wt L x k) (o : c < |k|) : y = 0 :=
  Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep (ad L K x).mulVecLin k) y m (d.ge.trans (iSup₂_le fun j a =>
    le_iSup₂_of_le (j : K) (fun e => o.not_ge ((Int.cast_injective (α := K) e : j = k) ▸ abs_le.2 a)) le_rfl) trivial)
theorem isNilpotentInProof_4 (d : Zd L c x) (m : y ∈ wt L x k) (o : k ≠ 0) : IsNilpotent (ad L K y) := ⟨2 * c + 1, mulEqSubring d fun i a z p => by
  have : ∀ j : ℕ, ad L K y ^ j *ᵥ z ∈ wt L x (j * k + i) := fun j => by
    induction j with
    | zero => simpa using p
    | succ j q => rw [pow_succ', ← mulVec_mulVec, show ((j + 1 : ℕ) : ℤ) * k + i = k + (j * k + i) by push_cast; ring]; exact submoduleMembership_16 m q
  rw [zero_mulVec]
  refine yEqZero_2 d (this _) ?_
  push_cast
  rcases o.lt_or_gt with o | o
  · exact lt_abs.2 (Or.inr (by nlinarith [a.2]))
  · exact lt_abs.2 (Or.inl (by nlinarith [a.1]))⟩
theorem addMemW (e : matrixInProof_7 L y g) (W : Submodule K (MatrixMvPolynomialCondition n K)) (s : ∀ w ∈ W, ad L K y *ᵥ w ∈ W) (p : ad L K y *ᵥ ad L K y *ᵥ z ∈ W) :
    g.1 *ᵥ z - (z + ad L K y *ᵥ z) ∈ W := by
  obtain ⟨j, hj⟩ := e.1
  rw [e.2, IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right j 2) hj), sum_range_succ', sum_range_succ']
  simp only [add_mulVec, sum_mulVec, smul_mulVec, zero_add, pow_one, pow_zero, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, one_mulVec, add_assoc, add_comm z, add_sub_cancel_right]
  refine sum_mem fun i m => W.smul_of_tower_mem _ ?_
  clear m
  rw [pow_add, ← mulVec_mulVec]
  induction i with
  | zero => rwa [pow_zero, one_mulVec, pow_succ, pow_one, ← mulVec_mulVec]
  | succ i q => rw [pow_succ' _ i, ← mulVec_mulVec]; exact s _ q
theorem addIdentity_162 (e : matrixInProof_7 L y g) (p : ad L K y *ᵥ ad L K y *ᵥ z = 0) : g.1 *ᵥ z = z + ad L K y *ᵥ z :=
  sub_eq_zero.1 (addMemW e ⊥ (fun w m => by rw [m]; exact mulVec_zero _) p)
theorem gMemRangeIdentity_2 (e : matrixInProof_7 L y g) (p : ad L K y *ᵥ z = 0) : g ∈ rangeIdentity_2 z := aIdentity_7.2 (by rw [addIdentity_162 e (by rw [p, mulVec_zero]), p, add_zero])
theorem expIdentity_7 (e : matrixInProof_7 L y g) (e' : matrixInProof_7 L y g') : g = g' := Units.ext (e.2.trans e'.2.symm)
theorem addEqMul (e : matrixInProof_7 L y g) (e' : matrixInProof_7 L y' g') (p : ad L K y *ᵥ y' = 0) : matrixInProof_7 L (y + y') (g * g') := by
  have : Commute (ad L K y) (ad L K y') := sub_eq_zero.1 (by rw [← mulIdentity_3, p, valueEqZero])
  rw [matrixInProof_7, addIdentity_2, Units.val_mul, e.2, e'.2]
  exact ⟨this.isNilpotent_add e.1 e'.1, (IsNilpotent.exp_add_of_commute this e.1 e'.1).symm⟩
theorem xEqN : matrixInProof_7 L (0 : MatrixMvPolynomialCondition n K) 1 := by rw [matrixInProof_7, valueEqZero]; exact ⟨.zero, IsNilpotent.exp_zero.symm⟩
theorem subalgebraMembership_3 (e : matrixInProof_7 L y g) : g ∈ G L K := gMembership_15 e.1 e.2
theorem evalIffAeval (p : IsNilpotent (ad L K y)) : ∃ X : K → GL (Fin n) K, ∀ s, matrixInProof_7 L (s • y) (X s) ∧ ∀ s', (X s')⁻¹ * X s = X (s - s') := by
  have k : ∀ s : K, ∃ g, matrixInProof_7 L (s • y) g := fun s => have : IsNilpotent (ad L K (s • y)) := matrixMapSmulEq (L := L) s y ▸ p.smul s
    ⟨isNilpotentExp_2 this, this, rfl⟩
  choose X hX using k
  refine ⟨X, fun s => ⟨hX s, fun s' => inv_mul_eq_of_eq_mul (expIdentity_7 (hX s) ?_)⟩⟩
  have := addEqMul (hX s') (hX (s - s')) (by rw [matrixMapSmulEq, smul_mulVec, mulVec_smul, valueEqZero_5, smul_zero, smul_zero])
  rwa [← add_smul, add_sub_cancel] at this
omit [CharZero K]
theorem mulIdentity_218 (a : g ∈ G L K) (f : g ∈ rangeIdentity_2 h) : g.1 * ad L K h = ad L K h * g.1 := by rw [(iffSubmoduleMemIInf.1 a).1, aIdentity_7.1 f]
theorem gMembership_7 (p : 0 ≤ r) (a : g ∈ mvPolynomialInProof_23 L v r) (f : g ∈ rangeIdentity_2 h) : g ∈ intermediateFieldAlgebraicClosure L v h r' := by
  have k : ∀ g ∈ mvPolynomialInProof_23 L v r, g ∈ rangeIdentity_2 h → matrixInProof_25 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧
      subringInProof v (|r'| * s) (g.1 *ᵥ x - y) := fun g a f => have := ((mvPolynomialIffMatrix_2 p).1 a).2.1.1
    ⟨this, fun i x m s q u => ⟨_, mulVecAddAddMemMem (mulIdentity_218 a.1 f) m, one_mul s ▸ this.inlIdentity u one_pos.le q, fun j => by simp; positivity⟩⟩
  exact ⟨k g a f, k _ (inv_mem a) (inv_mem f)⟩
theorem gMembership_13 (p : 0 ≤ r) (a : g ∈ mvPolynomialInProof_23 L v r) : g ∈ intermediateFieldAlgebraicClosure L v h r := by
  have k : ∀ g ∈ mvPolynomialInProof_23 L v r, matrixInProof_25 v 1 g.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧
      subringInProof v (|r| * s) (g.1 *ᵥ x - y) := fun g a => ⟨a.2.1.1, fun i x m s q u => ⟨x, m, u, by
    simpa only [sub_mulVec, one_mulVec] using matrixInProof_25.inlIdentity (A := g.1 - 1) a.2.1.2 u (abs_nonneg r) q⟩⟩
  exact ⟨k g a, k _ (inv_mem a)⟩
theorem subringInProof_119 {ι : Type} {x : ι → K} {s : K} (a : v.ν s ≤ r) (p : subringInProof v r' x) : subringInProof v (r * r') (s • x) := fun j =>
  (map_mul _ _ _).trans_le (mul_le_mul a (p j) (v.ν.nonneg _) ((v.ν.nonneg _).trans a))
theorem subringInProof_129 {ι : Type} {x : ι → K} (p : subringInProof v r x) (l : r ≤ r') : subringInProof v r' x := fun j => (p j).trans l
theorem subringInProof_108 {ι : Type} {x : ι → K} (p : subringInProof v r x) : subringInProof v r (-x) := fun j => (v.ν.map_neg _).trans_le (p j)
theorem subringIdentity_11 (v : Val K) (d : y ≠ 0) : ∃ (s : K) (j : Fin n), (s • y) j = 1 ∧ subringInProof v 1 (s • y) := by
  obtain ⟨j₀, h₀⟩ := Function.ne_iff.1 d
  obtain ⟨j, -, hj⟩ := exists_max_image univ (fun j => v.ν (y j)) ⟨j₀, mem_univ _⟩
  have p := (v.ν.pos h₀).trans_le (hj j₀ (mem_univ _))
  exact ⟨(y j)⁻¹, j, inv_mul_cancel₀ (v.ν.pos_iff.1 p), fun i => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ p, mul_one]; exact hj i (mem_univ _)⟩
theorem detNeZero_40 (o : SubringLamCondition L v c b) : (isKillingDistinct L K).det ≠ 0 := fun e => by simpa [e, not_le.2 one_pos] using o.2
end
theorem jIdentity {l : ℕ} [Fact l.Prime] {a u p j j' : ℕ} (h : j < l ^ (a - u)) (h' : j' < l ^ (a - u)) (pu : p ≤ u)
    (d : ‖(j : ℚ_[l]) - j'‖ * l ^ a ≤ l ^ p) : j = j' := by
  have l1 : (1 : ℝ) < l := Nat.one_lt_cast.2 (Fact.out : l.Prime).one_lt
  rcases le_total a u with o | o
  · rw [Nat.sub_eq_zero_of_le o, pow_zero] at h h'; omega
  have := (Padic.norm_int_le_pow_iff_dvd (p := l) (j - j') (a - u)).1 (by
    rw [Nat.cast_sub o, neg_sub, zpow_sub₀ (one_pos.trans l1).ne', zpow_natCast, zpow_natCast, le_div_iff₀ (by positivity)]
    push_cast
    exact d.trans (pow_le_pow_right₀ l1.le pu))
  have := Int.eq_zero_of_abs_lt_dvd this (by rw [← Nat.cast_pow, abs_lt]; omega)
  omega
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : SubsemiringDepSubringCondition n l} (d : subInProof_13 L l c a β B δ w t)
  {y : MatrixMvPolynomialCondition n ℚ_[l]}
theorem mvPolynomialPolynomial (k : ℕ) : (1 : ℝ) ≤ l ^ k := one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos)
theorem powBoundInProof_181 {j k : ℕ} (h : j ≤ k) : (l : ℝ) ^ j ≤ l ^ k := pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : l.Prime).pos) h
theorem powBoundInProof_394 {j k : ℕ} (h : j ≤ k) : ((l : ℝ) ^ k)⁻¹ ≤ ((l : ℝ) ^ j)⁻¹ := inv_anti₀ (one_pos.trans_le (mvPolynomialPolynomial j)) (powBoundInProof_181 h)
theorem nlImpl (k : ℤ) : (subIffIdeal l).ν ((l : ℚ_[l]) ^ k) = (l : ℝ) ^ (-k) := Padic.norm_p_zpow k
include d in
theorem toNNRealSubmodule {k : ℕ} (h : k ≤ 3) (j : ℕ) (m : j ∣ k.factorial) : ((l : ℝ) ^ β)⁻¹ ≤ ‖(j : ℚ_[l])‖ := by
  obtain ⟨i, e⟩ := m
  have := (oneLeFactorial_3 _ L d.ok.1).2 k (by have := d.ok.1.1; omega)
  rw [e, Nat.cast_mul, map_mul] at this
  exact (inv_le_iff_one_le_mul₀' (one_pos.trans_le (mvPolynomialPolynomial β))).2 (this.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right ((subIffIdeal l).ν.nonneg _) (oneBound_73 _ i)) (by positivity)))
include d in
theorem k3 {k : ℕ} (h : β ≤ k) : mvPolynomialInProof_23 L (subIffIdeal l) (l ^ k)⁻¹ ≤ subgroupInProof_7 L l := mvPolynomialBound_7 (by positivity) ((powBoundInProof_394 h).trans (toNNRealSubmodule d le_rfl 3 ⟨2, rfl⟩))
theorem existsIsNoetherianNoetherian (e : matrixInProof_7 L y g) (m : d.e *ᵥ y = y) : g ∈ comapIffValuation_2 {d.e, w.1} ∧ g ∈ rangeIdentity_2 (d.x - d.e *ᵥ d.x) ∧ g ∈ rangeIdentity_2 d.h' ∧
    (y ∈ wt L d.h 0 → g ∈ rangeIdentity_2 d.h ∧ g ∈ comapIffValuation_2 {δ.1, w.1}) := by
  have k : ad L _ y * (1 - d.e₁) = 0 := by
    rw [mul_sub, ← d.cut.1, ← depIdentity_8 d.cut.1, ← m, mulVec_mulVec, d.cut.2.2.1, mul_one, sub_self]
  have padicIntDistinct : w.1 * g.1 = g.1 * w.1 := e.2 ▸ commuteIsNilpotent e.1 (mulIdentity_218 d.ww.1 (aIdentity_7.2 (by rw [← m, mulVec_mulVec, d.ww.2.1])))
  refine ⟨mulIff_2.2 (by rintro _ (rfl | rfl); exacts [e.2 ▸ commuteIsNilpotent e.1 (d.ty.1.powMemIdeal.2.2 y m).1.symm, padicIntDistinct]), gMemRangeIdentity_2 e (by
    rw [mulVecDotProductEq, ← m, mulVec_mulVec, d.ty.1.mem.2.2.2.1, zero_mulVec, neg_zero]), gMemRangeIdentity_2 e (by
      simpa only [← mulVec_mulVec, sub_mulVec, one_mulVec, d.cut.2.2.2.2, sub_zero, zero_mulVec] using congrArg (· *ᵥ d.h') k),
    fun p => ?_⟩
  have f := gMemRangeIdentity_2 e (z := d.h) (by rw [mulVecDotProductEq, iffEndMemEigenspaceIff.1 p, Int.cast_zero, zero_smul, neg_zero])
  exact ⟨f, mulIff_2.2 (by
    rintro _ (rfl | rfl)
    exacts [mulIff_3.1 ((d.ww.2.2 g (subalgebraMembership_3 e)).1 (aEqB_2 fun z => (mulVec_mulVec _ _ _).symm.trans
      (aIdentity_7.1 (gMemRangeIdentity_2 e (by rw [mulVec_mulVec, k, zero_mulVec])))) f), padicIntDistinct])⟩
theorem gMemRangeIdentity (a : g ∈ G L ℚ_[l]) (m : g ∈ comapIffValuation_2 {δ.1, w.1}) : g ∈ rangeIdentity_2 d.h ⊓ rangeIdentity_2 d.h' :=
  (d.ww.2.2 g a).2.1 (mulIff_3.2 (mulIff_2.1 m _ (Or.inl rfl)))
theorem powIdentity_86 {i : ℤ} (m : y ∈ wt L d.x i) : d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-(a * i)) • y := by
  rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)), ← mulVec_smul,
    ← d.tt.2.2 i y m, mulVec_mulVec, Units.inv_mul, one_mulVec]
theorem rangeMeasure : d.e * ad L _ d.x = ad L _ d.x * d.e := by
  have k := d.ty.1.mem.2.2.2.1
  have : d.e * ad L _ (d.x - d.e *ᵥ d.x) = 0 := (isUnit_iff_isUnit_det _ |>.2 (detNeZero_40 d.ok.1).isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← d.ty.1.powMemIdeal.2.1, mul_assoc, ← neg_eq_zero, ← mul_neg, ← mulIdentity_13, ← mul_assoc, ← transpose_mul, k,
      transpose_zero, zero_mul])
  rw [subIdentity, mul_sub, sub_eq_zero] at this
  rw [subIdentity, sub_mul, sub_eq_zero] at k
  rw [this, k, (d.ty.1.powMemIdeal.2.2 _ (by rw [mulVec_mulVec, d.ty.1.powMemIdeal.1])).1]
theorem existsPrimeIcc (matrixMembership : FinrankValuationConditionCondition) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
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
theorem gMemPow (xIdentity_6 : MvPolynomialSubgroupCondition_2) (c : ℕ) : ∃ C : ℕ, ∀ {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {β : ℕ}, SubringLamCondition L (subIffIdeal l) c (l ^ β) →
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
