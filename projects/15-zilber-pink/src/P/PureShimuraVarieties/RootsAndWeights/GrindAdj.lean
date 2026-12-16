import P.PureShimuraVarieties.RootsAndWeights.GrindNotMemNil
import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix Finset PureShimura.Lie CartanMatrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {f : ℕ → ι} {o e k : ℕ}

theorem nullConditionAdjugate (h : TwoNegPosLieSubalgebraData M) {a b : ι} (d : a ≠ b) (z : M a b ≠ 0) : M a b ≤ -1 ∧ M b a ≤ -1 := by
  obtain ⟨w, p, q⟩ := h.pos
  have s := q.1.apply a b
  simp only [mul_diagonal, star_trivial] at s
  have := h.neg a b d
  have := h.neg b a d.symm
  have : M b a ≠ 0 := fun y => mul_ne_zero z (p b).ne' (by rw [← s, y, zero_mul])
  omega
abbrev subringInProof_34 (o e i : ℕ) : Prop := (3 ≤ i ∧ i ≤ e) ∨ i < o
structure MatrixInjSubringGrindData (M : Matrix ι ι ℤ) (f : ℕ → ι) (o e : ℕ) : Prop where
  inj : ∀ i j, subringInProof_34 o e i → subringInProof_34 o e j → f i = f j → i = j
  adj : ∀ i, 3 ≤ i → i < e → M (f i) (f (i + 1)) ≠ 0
theorem sumPos_5 (h : TwoNegPosLieSubalgebraData M) (S : Finset ℕ) (inj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b) (x : ℕ → ℤ) (s : ∀ i ∈ S, 0 < x i)
    {j : ℕ} (n : j ∈ S) : ∃ i ∈ S, 0 < ∑ a ∈ S, x a * M (f a) (f i) := by
  obtain ⟨w, p, q⟩ := h.pos
  have := (q.submatrix (e := fun i : S => f i) fun a b y => Subtype.ext (inj _ a.2 _ b.2 y)).dotProduct_mulVec_pos
    (x := fun i => x i) fun y => (s j n).ne' (congrFun y ⟨j, n⟩)
  rw [dotProduct_mulVec, dotProduct] at this
  obtain ⟨⟨i, m⟩, -, t⟩ := exists_lt_of_sum_lt (sum_const_zero.trans_lt this)
  simp only [vecMul, dotProduct, submatrix_apply, mul_diagonal, star_trivial, ← mul_assoc, ← sum_mul] at t
  refine ⟨i, m, ?_⟩
  rw [← sum_coe_sort]
  exact (mul_pos_iff_of_pos_right (p _)).1 ((mul_pos_iff_of_pos_right (s i m)).1 t)
theorem MatrixInjSubringGrindData.prodGt (h : TwoNegPosLieSubalgebraData M) (g : MatrixInjSubringGrindData M f o e) (z : o ≤ 2) : subringMvPolynomial_2 (fun i j => M (f i) (f j)) o e := by
  have ad := fun i a b => nullConditionAdjugate h (fun q => by have := g.inj i (i + 1) (by omega) (by omega) q; omega) (g.adj i a b)
  refine ⟨z, fun i a b => ?_, fun i a b => (ad i a b).2, fun x s j n => ?_⟩
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact (ad i (by omega) (by omega)).1
  obtain ⟨S, idealMvPowerSeries_4⟩ : ∃ S : Finset ℕ, ∀ i, i ∈ S ↔ x i ≠ 0 := ⟨(range (e + 3)).filter (x · ≠ 0), fun i =>
    mem_filter.trans (and_iff_right_of_imp fun a => mem_range.2 (by have := (s i).2 a; omega))⟩
  have vS : ∀ i ∈ S, subringInProof_34 o e i := fun i a => (s i).2 ((idealMvPowerSeries_4 i).1 a)
  have xiImpl : ∀ i ∈ S, 0 < x i := fun i m => (s i).1.lt_of_ne' ((idealMvPowerSeries_4 i).1 m)
  obtain ⟨i, m, t⟩ := sumPos_5 h S (fun a u b v => g.inj _ _ (vS a u) (vS b v)) x xiImpl ((idealMvPowerSeries_4 j).2 n)
  have valuationSubringInProof_2 : ∀ a, a ≠ i → x a * M (f a) (f i) ≤ 0 := fun a d => by
    by_cases y : x a = 0
    · simp [y]
    · exact mul_nonpos_of_nonneg_of_nonpos (s a).1 (h.neg _ _ fun q => d (g.inj _ _ ((s a).2 y) (vS i m) q))
  have valuationLePow : ∀ a (u : ℤ), a ≠ i → M (f a) (f i) ≤ -u ∨ x a = 0 ∨ u = 0 → x a * M (f a) (f i) ≤ -(u * x a) := by
    rintro a u d (y | y | rfl)
    exacts [by nlinarith [(s a).1], by simp [y], by simpa using valuationSubringInProof_2 a d]
  refine ⟨i, xiImpl i m, fun a b c d p q u v y a1 a2 a3 a4Impl => ?_⟩
  have := (sum_subset (subset_union_left (s₂ := {i, a, b, c, d})) fun j _ n =>
    mul_eq_zero_of_left (by_contra fun y => n ((idealMvPowerSeries_4 j).2 y)) (M (f j) (f i))).trans_le
    (sum_le_sum_of_subset_of_nonpos' subset_union_right fun j _ n => valuationSubringInProof_2 j fun y => n (y ▸ mem_insert_self _ _))
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair (by omega), h.two] at this
  linarith [valuationLePow a p y.1 (a1.imp_right .inl), valuationLePow b q y.2.1 (a2.imp_right .inl), valuationLePow c u y.2.2.1 (a3.imp_right .inr),
    valuationLePow d v y.2.2.2.1 (a4Impl.imp_right .inr)]
theorem MatrixInjSubringGrindData.existsEncArr (g : MatrixInjSubringGrindData M f o e) (σ : ℕ → ℕ) (a : ∀ i, subringInProof_34 0 (e + 1) i → subringInProof_34 o e (σ i))
    (b : ∀ i j, subringInProof_34 0 (e + 1) i → subringInProof_34 0 (e + 1) j → σ i = σ j → i = j)
    (c : ∀ i, 3 ≤ i → i < e + 1 → (3 ≤ σ i ∧ σ i < e ∧ σ (i + 1) = σ i + 1) ∨ M (f (σ i)) (f (σ (i + 1))) ≠ 0) :
    MatrixInjSubringGrindData M (f ∘ σ) 0 (e + 1) := ⟨fun i j u v y => b i j u v (g.inj _ _ (a i u) (a j v) y), fun i u v => (c i u v).elim
  (fun ⟨p, q, y⟩ => by rw [Function.comp, Function.comp, y]; exact g.adj _ p q) id⟩
theorem MatrixInjSubringGrindData.add (g : MatrixInjSubringGrindData M f o e) (z : o < 2) {w : ι} (n : ¬ ∃ i, subringInProof_34 o e i ∧ f i = w) :
    ∃ f', MatrixInjSubringGrindData M f' (o + 1) e ∧ f' o = w ∧ ∀ i, i ≠ o → f' i = f i := by
  refine ⟨Function.update f o w, ⟨fun i j u v y => ?_, fun i u v => ?_⟩, by simp, fun i d => by simp [d]⟩
  · by_cases p : i = o <;> by_cases q : j = o <;> simp only [p, q, Function.update_apply, if_true, if_false] at y ⊢
    exacts [(n ⟨j, by omega, y.symm⟩).elim, (n ⟨i, by omega, y⟩).elim, g.inj i j (by omega) (by omega) y]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact g.adj i u v
theorem subringBound_15 (h : TwoNegPosLieSubalgebraData M) (z : 3 ≤ e) (n : ¬ ∀ w, ∃ i, subringInProof_34 o e i ∧ f i = w) :
    ∃ w, (¬ ∃ i, subringInProof_34 o e i ∧ f i = w) ∧ ∃ k, subringInProof_34 o e k ∧ M (f k) w ≤ -1 ∧ M w (f k) ≤ -1 := by
  by_contra y
  refine n (Set.eq_univ_iff_forall.1 (h.con {w | ∃ i, subringInProof_34 o e i ∧ f i = w} ⟨_, 3, by omega, rfl⟩ ?_))
  rintro _ ⟨k, a, rfl⟩ w d
  exact by_contra fun q => y ⟨w, q, k, a, nullConditionAdjugate h (fun u => q ⟨k, a, u⟩) d⟩
theorem valuationBound_6 (g : MatrixInjSubringGrindData M f o e) (valuationBound : ∀ f', ¬ MatrixInjSubringGrindData M f' 0 (e + 1)) {y : ℕ} (z : y < o) (z' : o ≤ 2) (a : 3 ≤ k) (b : k ≤ e)
    (c : M (f k) (f y) ≤ -1 ∧ M (f y) (f k) ≤ -1) : 3 < k ∧ k < e := by
  refine ⟨a.lt_of_ne ?_, b.lt_of_ne ?_⟩ <;> rintro rfl
  · refine valuationBound _ (g.existsEncArr (fun i => if i = 3 then y else i - 1) (fun i => by grind) (fun i j => by grind) fun i u v => ?_)
    by_cases q : i = 3
    · subst q; exact .inr (c.2.trans_lt (by omega)).ne
    · left; grind
  · refine valuationBound _ (g.existsEncArr (fun i => if i = k + 1 then y else i) (fun i => by grind) (fun i j => by grind) fun i u v => ?_)
    by_cases q : i = k
    · subst q; right; simpa using (c.1.trans_lt (by omega)).ne
    · left; grind
def Y (k t : ℕ) (a b : ℤ) (i j : ℕ) : ℤ := if i = j then 2 else if i = t ∧ j = t + 1 then a else if j = t ∧ i = t + 1 then b else
  if (3 ≤ i ∧ i + 1 = j) ∨ (3 ≤ j ∧ j + 1 = i) ∨ (i = 0 ∧ j = k) ∨ (j = 0 ∧ i = k) then -1 else 0
theorem val (h : TwoNegPosLieSubalgebraData M) (g : MatrixInjSubringGrindData M f o e) (z : o ≤ 1) {t : ℕ} (z' : 2 ≤ t)
    (c : 0 < o → 3 ≤ k ∧ k ≤ e ∧ M (f k) (f 0) = -1 ∧ M (f 0) (f k) = -1)
    (d : ∀ i, 3 ≤ i → i < e → i ≠ t → -2 < M (f i) (f (i + 1)) ∧ -2 < M (f (i + 1)) (f i)) (i j : ℕ) (u : subringInProof_34 o e i) (v : subringInProof_34 o e j) :
    M (f i) (f j) = Y k t (M (f t) (f (t + 1))) (M (f (t + 1)) (f t)) i j := by
  have cf := g.prodGt h (by omega)
  have ad := fun i a b => nullConditionAdjugate h (fun q => by have := g.inj i (i + 1) (by omega) (by omega) q; omega) (g.adj i a b)
  unfold Y
  split_ifs with q1Impl q2Impl q3Impl q4Impl
  · exact q1Impl ▸ h.two _
  · rw [q2Impl.1, q2Impl.2]
  · rw [q3Impl.1, q3Impl.2]
  · rcases q4Impl with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [by have := d i; have := ad i; omega, by have := d j; have := ad j; omega, by omega, by omega]
  by_contra n
  have a := nullConditionAdjugate h (fun q => q1Impl (g.inj i j u v q)) n
  clear n d ad
  wlog w : i < j generalizing i j
  · exact this j i v u (by omega) (by omega) (by omega) (by omega) a.symm (by omega)
  by_cases q : i = 0
  · subst q
    have c := c (by omega)
    rcases lt_or_gt_of_ne (show j ≠ k by omega) with l | l
    exacts [cf.valuationDistinct_2 (by omega) (by omega) l c.2.1 a.symm ⟨c.2.2.1.le, c.2.2.2.le⟩,
      cf.valuationDistinct_2 (by omega) c.1 l (by omega) ⟨c.2.2.1.le, c.2.2.2.le⟩ a.symm]
  exact cf.xRepIdentity_2 (s := i) (t := j) (by omega) (by omega) (by omega) a.1 a.2
theorem cardEqS {y : ℕ → ℕ → ℤ} (g : MatrixInjSubringGrindData M f o e) (a : ∀ w, ∃ i, subringInProof_34 o e i ∧ f i = w) (v : ∀ i j, subringInProof_34 o e i → subringInProof_34 o e j → M (f i) (f j) = y i j)
    {s : ℕ} (B : Matrix (Fin s) (Fin s) ℤ) (σ : ℕ → ℕ) (b : ∀ i < s, subringInProof_34 o e (σ i) ∧ ∀ j < s, σ i = σ j → i = j)
    (c : ∀ i < e + 3, subringInProof_34 o e i → ∃ j < s, σ j = i) (z : o ≤ 1) (d : (of fun i j : Fin s => y (σ i) (σ j)) = B) :
    Is M B ∧ Fintype.card ι = s := by
  have u : Function.Bijective fun i : Fin s => f (σ i) := ⟨fun i j q => Fin.ext ((b i i.2).2 j j.2
    (g.inj _ _ (b i i.2).1 (b j j.2).1 q)), fun w => by
      obtain ⟨i, p, rfl⟩ := a w
      obtain ⟨j, q, rfl⟩ := c i (by omega) p
      exact ⟨⟨j, q⟩, rfl⟩⟩
  exact ⟨⟨(Equiv.ofBijective _ u).symm, Matrix.ext fun i j => (v _ _ (b i i.2).1 (b j j.2).1).trans (congrFun₂ d i j)⟩,
    (Fintype.card_of_bijective u).symm.trans (Fintype.card_fin s)⟩

end PureShimura.LT
