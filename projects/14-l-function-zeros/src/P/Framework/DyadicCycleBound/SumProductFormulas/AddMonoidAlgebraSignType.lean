module
public import P.Framework.DyadicCycleBound.SumProductFormulas.TacticSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section
variable {D i j lo hi lo' hi' : ℕ} {H : ℕ → ℕ} {P : matrixInProof_7 → Prop} {a b w : submoduleInProof_3} {ι : Type}

private lemma addIdentity_612 (e e' : matrixInProof_7) : supportLeUniv (e + e') = supportLeUniv e + supportLeUniv e' := by
  unfold supportLeUniv; exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
private lemma finsuppEqK_2 (i : ℕ) (k : ℤ) : supportLeUniv (Finsupp.single i k) = k := by
  unfold supportLeUniv; exact Finsupp.sum_single_index rfl
private lemma rangeIdentity_120 {e : matrixInProof_7} (h : ∀ j ∈ e.support, j < i) : supportLeUniv e = ∑ k ∈ range i, e k := by
  unfold supportLeUniv; exact Finsupp.sum_of_support_subset e (fun j hj => mem_range.2 (h j hj)) _ (fun _ _ => rfl)
private lemma natAbsIdentity_26 {e : matrixInProof_7} {s : Finset ℕ} (h : e.support ⊆ s) : lengthInProof e = ∑ k ∈ s, (e k).natAbs := by
  unfold lengthInProof; exact Finsupp.sum_of_support_subset e h _ (fun _ _ => rfl)
private lemma addBound_438 (e e' : matrixInProof_7) : lengthInProof (e + e') ≤ lengthInProof e + lengthInProof e' := by
  rw [natAbsIdentity_26 Finsupp.support_add, natAbsIdentity_26 (subset_union_left : e.support ⊆ e.support ∪ e'.support),
    natAbsIdentity_26 (subset_union_right : e'.support ⊆ e.support ∪ e'.support), ← sum_add_distrib]
  exact sum_le_sum fun k _ => by simp only [Finsupp.add_apply]; exact Int.natAbs_add_le _ _
private lemma finsuppEqNatAbs (i : ℕ) (k : ℤ) : lengthInProof (Finsupp.single i k) = k.natAbs := by
  unfold lengthInProof; exact Finsupp.sum_single_index rfl
private lemma natAbsBound_7 (e : matrixInProof_7) (k : ℕ) : (e k).natAbs ≤ lengthInProof e := by
  rw [natAbsIdentity_26 (subset_insert k e.support)]
  exact single_le_sum (f := fun j => (e j).natAbs) (fun _ _ => Nat.zero_le _) (mem_insert_self k _)

private lemma submoduleEqAddMonoidAlgebra (z : ℤ) : (z : submoduleInProof_3) = AddMonoidAlgebra.single 0 z := by rfl

private def wt (D : ℕ) (e : matrixInProof_7) : ℝ := 2 ^ ((lengthInProof e : ℝ) / D)
private lemma oneBound_78 (D : ℕ) (e : matrixInProof_7) : 1 ≤ wt D e := Real.one_le_rpow one_le_two (by positivity)
private lemma withTopLeAdd (D : ℕ) (e e' : matrixInProof_7) : wt D (e + e') ≤ wt D e * wt D e' := by
  unfold wt
  rw [← Real.rpow_add two_pos, ← add_div]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast addBound_438 e e'
private lemma coeffIdentity_197 {s : Finset matrixInProof_7} (h : w.coeff.support ⊆ s) :
    idealEqLog D w = ∑ e ∈ s, |(w.coeff e : ℝ)| * wt D e := by
  unfold idealEqLog; exact Finsupp.sum_of_support_subset _ h _ (fun _ _ => by simp)
private lemma addMonoidAlgebraEqMul (e : matrixInProof_7) (z : ℤ) : idealEqLog D (AddMonoidAlgebra.single e z) = |(z : ℝ)| * wt D e := by
  unfold idealEqLog; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]; rfl
private lemma coeffBound_20 (e : matrixInProof_7) : |(w.coeff e : ℝ)| * wt D e ≤ idealEqLog D w := by
  rw [coeffIdentity_197 (subset_insert e _)]
  exact single_le_sum (f := fun e => |(w.coeff e : ℝ)| * wt D e)
    (fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (oneBound_78 D e))) (mem_insert_self e _)
private lemma coeffBound_16 : ∑ e ∈ w.coeff.support, |(w.coeff e : ℝ)| ≤ idealEqLog D w := by
  rw [coeffIdentity_197 subset_rfl]
  exact sum_le_sum fun e _ => le_mul_of_one_le_right (abs_nonneg _) (oneBound_78 D e)

lemma valueNonneg (D w) : 0 ≤ idealEqLog D w := by
  rw [coeffIdentity_197 subset_rfl]; exact sum_nonneg fun e _ => mul_nonneg (abs_nonneg _) (zero_le_one.trans (oneBound_78 D e))
@[simp] lemma valueEqZero_8 : idealEqLog D 0 = 0 := by simp [idealEqLog]
@[simp] lemma oneIdentity_84 : idealEqLog D 1 = 1 := by rw [AddMonoidAlgebra.one_def, addMonoidAlgebraEqMul]; simp [wt, lengthInProof]
@[simp] lemma coeffIdentityCoeffEq : idealEqLog D (-w) = idealEqLog D w := by
  unfold idealEqLog; rw [AddMonoidAlgebra.coeff_neg, Finsupp.sum_neg_index (by simp)]; simp
lemma supportLeAdd_2 : idealEqLog D (a + b) ≤ idealEqLog D a + idealEqLog D b := by
  rw [coeffIdentity_197 (w := a + b) (s := a.coeff.support ∪ b.coeff.support) Finsupp.support_add,
    coeffIdentity_197 (w := a) (s := a.coeff.support ∪ b.coeff.support) subset_union_left,
    coeffIdentity_197 (w := b) (s := a.coeff.support ∪ b.coeff.support) subset_union_right, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (zero_le_one.trans (oneBound_78 D e))
lemma sumBound_2 (s : Finset ι) (f : ι → submoduleInProof_3) : idealEqLog D (∑ i ∈ s, f i) ≤ ∑ i ∈ s, idealEqLog D (f i) := by
  exact Finset.le_sum_of_subadditive (idealEqLog D) valueEqZero_8.le (fun _ _ => supportLeAdd_2) s f
lemma mulLeCard : idealEqLog D (a * b) ≤ idealEqLog D a * idealEqLog D b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, Finsupp.sum, sum_mul_sum]
  refine (sumBound_2 _ _).trans ?_
  rw [coeffIdentity_197 (w := a) subset_rfl, coeffIdentity_197 (w := b) subset_rfl, sum_mul_sum]
  refine sum_le_sum fun e _ => (sumBound_2 _ _).trans (sum_le_sum fun e' _ => ?_)
  rw [AddMonoidAlgebra.single_mul_single, addMonoidAlgebraEqMul, Int.cast_mul, abs_mul]
  calc |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * wt D (e + e')
      ≤ |(a.coeff e : ℝ)| * |(b.coeff e' : ℝ)| * (wt D e * wt D e') :=
        mul_le_mul_of_nonneg_left (withTopLeAdd D e e') (by positivity)
    _ = _ := by ring
lemma prodBound (s : Finset ι) (f : ι → submoduleInProof_3) : idealEqLog D (∏ i ∈ s, f i) ≤ ∏ i ∈ s, idealEqLog D (f i) := by
  refine Finset.prod_hom_rel (r := fun x y => idealEqLog D x ≤ y) oneIdentity_84.le (fun k x y h => ?_)
  exact mulLeCard.trans (mul_le_mul_of_nonneg_left h (valueNonneg _ _))
lemma SignTypeExactsCondition.filterLeB (h : SignTypeExactsCondition w) : idealEqLog D w ≤ 1 := by obtain ⟨s, rfl⟩ := h; cases s <;> simp
lemma oneBound_3 (p : Prop) : idealEqLog D (adjoinEqTop p) ≤ 1 := (SignTypeExactsCondition.adjoinEqTop p).filterLeB
lemma monoBound {p : SignType × ℤ} (h : |p.2| ≤ D) : idealEqLog D (mono i p) ≤ 2 := by
  unfold mono
  rw [addMonoidAlgebraEqMul]
  have h1 : |((p.1 : ℤ) : ℝ)| ≤ 1 := by cases p.1 <;> simp
  have h3 : (p.2.natAbs : ℝ) ≤ D := by
    have : (p.2.natAbs : ℤ) ≤ D := by rw [Int.natCast_natAbs]; exact h
    exact_mod_cast this
  have h2 : wt D (Finsupp.single i p.2) ≤ 2 := by
    unfold wt; rw [finsuppEqNatAbs]
    calc (2 : ℝ) ^ ((p.2.natAbs : ℝ) / D) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ h3 (Nat.cast_nonneg _))
      _ = 2 := Real.rpow_one 2
  calc _ ≤ 1 * 2 := mul_le_mul h1 h2 (zero_le_one.trans (oneBound_78 _ _)) zero_le_one
    _ = 2 := one_mul 2
lemma powIdentity_119 (e : matrixInProof_7) : idealEqLog D (normEqCastGt e) = 2 ^ ((lengthInProof e : ℝ) / D) := by unfold normEqCastGt; rw [addMonoidAlgebraEqMul]; simp [wt]
lemma aevalIdentityLeMax {c : ℕ} (h : idealEqLog D w ≤ 2 ^ c) (e : matrixInProof_7) : |w.coeff e| ≤ 2 ^ c := by
  have h2 : |(w.coeff e : ℝ)| ≤ 2 ^ c :=
    (le_mul_of_one_le_right (abs_nonneg _) (oneBound_78 D e)).trans ((coeffBound_20 e).trans h)
  exact_mod_cast h2
lemma finBound {c : ℕ} (hD : 0 < D) (h : idealEqLog D w ≤ 2 ^ c) {e : matrixInProof_7} (he : e ∈ w.coeff.support) : lengthInProof e ≤ D * c := by
  have h1 : (1 : ℝ) ≤ |(w.coeff e : ℝ)| := by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.1 he)
  have h2 : wt D e ≤ 2 ^ c :=
    (le_mul_of_one_le_left (zero_le_one.trans (oneBound_78 D e)) h1).trans ((coeffBound_20 e).trans h)
  unfold wt at h2
  rw [← Real.rpow_natCast, Real.rpow_le_rpow_left_iff one_lt_two, div_le_iff₀ (by exact_mod_cast hD)] at h2
  exact_mod_cast (show (lengthInProof e : ℝ) ≤ (D : ℝ) * c by linarith)

private lemma addMonoidAlgebraSingle_4 {e : matrixInProof_7} (z : ℤ) (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) :
    CoeffSupportCondition lo hi (AddMonoidAlgebra.single e z) := by
  intro e' heImpl
  rw [AddMonoidAlgebra.coeff_single] at heImpl
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset heImpl)]
  exact h
lemma CoeffSupportCondition.mono (h : CoeffSupportCondition lo hi w) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : CoeffSupportCondition lo' hi' w := by
  exact fun e he j hj => ⟨h1.trans (h e he j hj).1, (h e he j hj).2.trans_le h2⟩
lemma CoeffSupportCondition.aevalIff : CoeffSupportCondition lo hi 0 := by intro e he; simp at he
lemma CoeffSupportCondition.natAbsMvPolynomial (z : ℤ) : CoeffSupportCondition lo hi (z : submoduleInProof_3) := by rw [submoduleEqAddMonoidAlgebra]; exact addMonoidAlgebraSingle_4 z (by simp)
lemma SignTypeExactsCondition.epImpl (h : SignTypeExactsCondition w) : CoeffSupportCondition lo hi w := by obtain ⟨s, rfl⟩ := h; rw [← SignType.intCast_cast]; exact CoeffSupportCondition.natAbsMvPolynomial _
lemma CoeffSupportCondition.add (h : CoeffSupportCondition lo hi a) (h' : CoeffSupportCondition lo hi b) : CoeffSupportCondition lo hi (a + b) := by
  intro e he
  rcases Finset.mem_union.1 (Finsupp.support_add he) with h1 | h1
  exacts [h e h1, h' e h1]
lemma CoeffSupportCondition.mul (h : CoeffSupportCondition lo hi a) (h' : CoeffSupportCondition lo hi b) : CoeffSupportCondition lo hi (a * b) := by
  intro e he j hj
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset a b he)
  rcases Finset.mem_union.1 (Finsupp.support_add hj) with h1 | h1
  exacts [h x hx j h1, h' y hy j h1]
lemma CoeffSupportCondition.mprInProof {s : Finset ι} {f : ι → submoduleInProof_3} (h : ∀ i ∈ s, CoeffSupportCondition lo hi (f i)) : CoeffSupportCondition lo hi (∑ i ∈ s, f i) := by
  exact Finset.sum_induction f (CoeffSupportCondition lo hi) (fun _ _ => CoeffSupportCondition.add) CoeffSupportCondition.aevalIff h
lemma CoeffSupportCondition.inlMemInr {s : Finset ι} {f : ι → submoduleInProof_3} (h : ∀ i ∈ s, CoeffSupportCondition lo hi (f i)) : CoeffSupportCondition lo hi (∏ i ∈ s, f i) := by
  exact Finset.prod_induction f (CoeffSupportCondition lo hi) (fun _ _ => CoeffSupportCondition.mul) (by simpa using CoeffSupportCondition.natAbsMvPolynomial (lo := lo) (hi := hi) 1) h
lemma monoInProof_3 (p : SignType × ℤ) (h1 : lo ≤ i) (h2 : i < hi) : CoeffSupportCondition lo hi (mono i p) := by
  unfold mono; exact addMonoidAlgebraSingle_4 _ fun j hj => by rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hj)]; exact ⟨h1, h2⟩
lemma addMonoidAlgebra_3 {e : matrixInProof_7} (h : ∀ j ∈ e.support, lo ≤ j ∧ j < hi) : CoeffSupportCondition lo hi (normEqCastGt e) := addMonoidAlgebraSingle_4 1 h

private lemma coeffSumEqCoeff :
    coeffSum P w = ∑ e ∈ w.coeff.support, if P e then w.coeff e * (2 : ℚ) ^ (-supportLeUniv e) else 0 := rfl
lemma coeffSumIdentity_2 : coeffSum P (a + b) = coeffSum P a + coeffSum P b := by
  unfold coeffSum; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun e x y => by split_ifs <;> push_cast <;> ring)
lemma coeffSumIdentity (s : Finset ι) (f : ι → submoduleInProof_3) : coeffSum P (∑ i ∈ s, f i) = ∑ i ∈ s, coeffSum P (f i) := by
  exact map_sum (AddMonoidHom.mk' (coeffSum P) fun _ _ => coeffSumIdentity_2) f s
lemma coeffSumIdentity_6 (z : ℤ) : coeffSum P ((z : submoduleInProof_3) * w) = z * coeffSum P w := by
  have := map_zsmul (AddMonoidHom.mk' (coeffSum P) fun _ _ => coeffSumIdentity_2) z w
  simpa [zsmul_eq_mul] using this
lemma coeffSumEqPow (e : matrixInProof_7) (z : ℤ) :
    coeffSum P (AddMonoidAlgebra.single e z) = if P e then z * (2 : ℚ) ^ (-supportLeUniv e) else 0 := by
  unfold coeffSum; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
private lemma coeffSumIdentity_4 (hP : ∀ e, ∀ e' ∈ b.coeff.support, (P (e + e') ↔ P e)) :
    coeffSum P (a * b) = coeffSum P a * ev b := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single a, ← AddMonoidAlgebra.sum_coeff_single b]
  simp only [Finsupp.sum, sum_mul_sum, AddMonoidAlgebra.single_mul_single, coeffSumIdentity, coeffSumEqPow, ev, ↓reduceIte]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' heImpl => ?_
  rw [hP e e' heImpl, addIdentity_612, neg_add, zpow_add₀ two_ne_zero]
  split_ifs <;> push_cast <;> ring
lemma searchProcedureMvPolynomial : ev (a * b) = ev a * ev b := coeffSumIdentity_4 (P := fun _ => True) fun _ _ _ => Iff.rfl
lemma depMemFinsupp_2 (p : SignType × ℤ) : ev (mono i p) = (p.1 : ℤ) * (2 : ℚ) ^ (-p.2) := by
  unfold ev mono; rw [coeffSumEqPow, finsuppEqK_2, ite_eq_left trivial]
lemma submoduleEqZ_3 (z : ℤ) : ev (z : submoduleInProof_3) = z := by rw [submoduleEqAddMonoidAlgebra]; unfold ev; rw [coeffSumEqPow]; simp [supportLeUniv]
lemma coeffSumIdentity_3 (hP : ∀ e h, P (e + Finsupp.single i h) ↔ P e) (hb : CoeffSupportCondition i (i + 1) b) :
    coeffSum P (a * b) = coeffSum P a * ev b := by
  refine coeffSumIdentity_4 fun e e' heImpl => ?_
  have hs : e'.support ⊆ {i} := fun j hj => by
    have := hb e' heImpl j hj; rw [Finset.mem_singleton]; omega
  rw [Finsupp.support_subset_singleton.1 hs]
  exact hP e _
lemma finsuppIff_2 (h : j ≤ i) (e : matrixInProof_7) (k : ℤ) : RangeSubmoduleCondition H j (e + Finsupp.single i k) ↔ RangeSubmoduleCondition H j e := by
  have key : ∀ j' < j, ∑ m ∈ range (j' + 1), (e + Finsupp.single i k) m = ∑ m ∈ range (j' + 1), e m := by
    intro j' hj'
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (by omega), add_zero]
  unfold RangeSubmoduleCondition
  exact forall₂_congr fun j' hj' => by rw [key j' hj']
private lemma addIff_27 (h : CoeffSupportCondition 0 (i + 1) w) {e : matrixInProof_7} (he : e ∈ w.coeff.support) :
    RangeSubmoduleCondition H (i + 1) e ↔ RangeSubmoduleCondition H i e ∧ 0 < supportLeUniv e ∧ supportLeUniv e ≤ H i := by
  have ht := rangeIdentity_120 (i := i + 1) fun j hj => (h e he j hj).2
  unfold RangeSubmoduleCondition
  rw [Nat.forall_lt_succ_right, ht]
private lemma subPos_2 (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) {e : matrixInProof_7} (he : e ∈ w.coeff.support)
    (hw : RangeSubmoduleCondition H i e) : 0 < supportLeUniv e ∧ supportLeUniv e ≤ H (i - 1) := by
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  simpa using ((addIff_27 (H := H) h he).1 hw).2

private lemma coeffSumIdentity_7 {Q : matrixInProof_7 → Prop} (h : ∀ e ∈ w.coeff.support, (P e ↔ Q e)) : coeffSum P w = coeffSum Q w := by
  rw [coeffSumEqCoeff, coeffSumEqCoeff]
  exact sum_congr rfl fun e he => by simp only [h e he]
private lemma coeffSumIdentity_5 (Q : matrixInProof_7 → Prop) :
    coeffSum P w = coeffSum (fun e => P e ∧ Q e) w + coeffSum (fun e => P e ∧ ¬ Q e) w := by
  simp only [coeffSumEqCoeff, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases hp : P e <;> by_cases hq : Q e <;> simp [hp, hq]
private lemma coeffSum_2 {k : ℤ} (h : ∀ e ∈ w.coeff.support, P e → supportLeUniv e ≤ k) : AddMonoidAlgebraCondition_2 (-k) (coeffSum P w) := by
  refine ⟨∑ e ∈ w.coeff.support, if P e then w.coeff e * 2 ^ (k - supportLeUniv e).toNat else 0, ?_⟩
  rw [coeffSumEqCoeff, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun e he => ?_
  split_ifs with hp
  · have h1 := h e he hp
    push_cast
    rw [show ((2 : ℚ) ^ (k - supportLeUniv e).toNat) = (2 : ℚ) ^ (k - supportLeUniv e) by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]]
    rw [mul_left_comm, ← zpow_add₀ two_ne_zero, show -k + (k - supportLeUniv e) = -supportLeUniv e by ring]
  · simp
private lemma coeffSumLePow {k : ℕ} (h : ∀ e ∈ w.coeff.support, P e → (k : ℤ) ≤ supportLeUniv e) :
    (|coeffSum P w| : ℝ) ≤ idealEqLog D w / 2 ^ k := by
  have h1 : |coeffSum P w| ≤ (∑ e ∈ w.coeff.support, |(w.coeff e : ℚ)|) / 2 ^ k := by
    rw [coeffSumEqCoeff, sum_div]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
    split_ifs with hp
    · rw [abs_mul, abs_of_pos (zpow_pos two_pos (-supportLeUniv e) : (0 : ℚ) < 2 ^ (-supportLeUniv e)), div_eq_mul_inv, ← zpow_natCast, ← zpow_neg]
      refine mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ?_) (abs_nonneg _)
      have := h e he hp; omega
    · rw [abs_zero]; positivity
  have h2 := (Rat.cast_le (K := ℝ)).2 h1
  push_cast at h2 ⊢
  exact h2.trans (div_le_div_of_nonneg_right coeffBound_16 (by positivity))

lemma subPosCoeffSumLe (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) : (|comapBoundZeroLeOneLe H i w| : ℝ) ≤ idealEqLog D w := by
  have := coeffSumLePow (D := D) (P := RangeSubmoduleCondition H i) (w := w) (k := 0) fun e he hw => (subPos_2 hi h he hw).1.le
  unfold comapBoundZeroLeOneLe
  simpa using this
lemma coeffSumSubPos (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) : AddMonoidAlgebraCondition_2 (-(H (i - 1) : ℤ)) (comapBoundZeroLeOneLe H i w) := by
  exact coeffSum_2 fun e he hw => (subPos_2 hi h he hw).2
lemma addIdentity_139 (hi : 1 ≤ i) (h : CoeffSupportCondition 0 i w) (hH : H (i - 1) ≤ H i) : comapBoundZeroLeOneLe H (i + 1) w = comapBoundZeroLeOneLe H i w := by
  unfold comapBoundZeroLeOneLe
  refine coeffSumIdentity_7 fun e he => ?_
  rw [addIff_27 (h.mono le_rfl (Nat.le_succ i)) he]
  constructor
  · exact fun h' => h'.1
  · intro hw
    have := subPos_2 hi h he hw
    exact ⟨hw, this.1, this.2.trans (by exact_mod_cast hH)⟩
lemma finsuppEqPow_4 (h : 0 < H 0) (z : ℤ) :
    comapBoundZeroLeOneLe H 1 (normEqCastGt (Finsupp.single 0 (H 0)) * (z : submoduleInProof_3)) = z / 2 ^ H 0 := by
  unfold comapBoundZeroLeOneLe normEqCastGt
  rw [mul_comm, coeffSumIdentity_6, coeffSumEqPow, finsuppEqK_2, ite_eq_left ?_]
  · simp [zpow_neg, div_eq_mul_inv]
  · intro j hj
    obtain rfl : j = 0 := by omega
    simp [h]

lemma CoreCondition.reflImpl {ε : ℚ} (h : 0 ≤ ε) (a : ℚ) : CoreCondition ε a a := ⟨0, by simpa using h⟩
lemma CoreCondition.trans {ε ε' a b c : ℚ} (h : CoreCondition ε a b) (h' : CoreCondition ε' b c) : CoreCondition (ε + ε') a c := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z + z', ?_⟩
  have := abs_add_le (a - b - z) (b - c - z')
  push_cast
  rw [show a - c - ((z : ℚ) + z') = (a - b - z) + (b - c - z') by ring]
  linarith
lemma CoreCondition.mono {ε ε' a b : ℚ} (h : CoreCondition ε a b) (h' : ε ≤ ε') : CoreCondition ε' a b := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, hz.trans h'⟩
lemma CoreCondition.elimSumSumType {ε a b : ℚ} (h : CoreCondition ε a b) (c : ℚ) : CoreCondition ε (a + c) (b + c) := by
  obtain ⟨z, hz⟩ := h; exact ⟨z, by rwa [show a + c - (b + c) - (z : ℚ) = a - b - z by ring]⟩

theorem trunc {c s : ℕ} (h : CoeffSupportCondition 0 (i + 1) w) (hn : idealEqLog D w ≤ 2 ^ c) (hH : c + s ≤ H i) :
    CoreCondition (1 / 2 ^ s) (comapBoundZeroLeOneLe H i w) (comapBoundZeroLeOneLe H (i + 1) w) := by
  have e1 := coeffSumIdentity_5 (P := RangeSubmoduleCondition H i) (w := w) (fun e => supportLeUniv e ≤ 0)
  have e2 := coeffSumIdentity_5 (P := fun e => RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) (w := w) (fun e => supportLeUniv e ≤ H i)
  have e3Impl : coeffSum (fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ supportLeUniv e ≤ H i) w = comapBoundZeroLeOneLe H (i + 1) w := by
    unfold comapBoundZeroLeOneLe
    refine coeffSumIdentity_7 fun e he => ?_
    rw [addIff_27 h he, not_le]
    tauto
  obtain ⟨z, hz⟩ := coeffSum_2 (P := fun e => RangeSubmoduleCondition H i e ∧ supportLeUniv e ≤ 0) (w := w) (k := 0) fun e _ he => he.2
  rw [neg_zero, zpow_zero, one_mul] at hz
  have hr := coeffSumLePow (D := D) (P := fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ ¬ supportLeUniv e ≤ H i) (w := w)
    (k := c + s) fun e _ he => by have := he.2; push_cast; omega
  refine ⟨z, ?_⟩
  have key : comapBoundZeroLeOneLe H i w - comapBoundZeroLeOneLe H (i + 1) w - z =
      coeffSum (fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ ¬ supportLeUniv e ≤ H i) w := by
    rw [show comapBoundZeroLeOneLe H i w = coeffSum (RangeSubmoduleCondition H i) w from rfl, e1, e2, e3Impl, hz]; ring
  rw [key]
  have h3 : (|coeffSum (fun e => (RangeSubmoduleCondition H i e ∧ ¬ supportLeUniv e ≤ 0) ∧ ¬ supportLeUniv e ≤ H i) w| : ℝ) ≤ ((1 / 2 ^ s : ℚ) : ℝ) := by
    refine hr.trans ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    calc idealEqLog D w ≤ 2 ^ c := hn
      _ = 1 / 2 ^ s * 2 ^ (c + s) := by rw [pow_add]; field_simp
  exact_mod_cast h3

lemma MatrixFinsuppCondition.reflImpl (w : submoduleInProof_3) : MatrixFinsuppCondition i w w := fun _ _ _ => rfl
lemma MatrixFinsuppCondition.mul {a' b' : submoduleInProof_3} (h : MatrixFinsuppCondition i a' a) (h' : MatrixFinsuppCondition i b' b) : MatrixFinsuppCondition i (a' * b') (a * b) := by
  intro P hP L
  calc coeffSum P (L * (a' * b')) = coeffSum P ((L * b') * a') := by congr 1; ring
    _ = coeffSum P ((L * b') * a) := h P hP _
    _ = coeffSum P ((L * a) * b') := by congr 1; ring
    _ = coeffSum P ((L * a) * b) := h' P hP _
    _ = coeffSum P (L * (a * b)) := by congr 1; ring
lemma MatrixFinsuppCondition.mprInProof {s : Finset ι} {f f' : ι → submoduleInProof_3} (h : ∀ k ∈ s, MatrixFinsuppCondition i (f' k) (f k)) :
    MatrixFinsuppCondition i (∑ k ∈ s, f' k) (∑ k ∈ s, f k) := by
  intro P hP L
  rw [mul_sum, mul_sum, coeffSumIdentity, coeffSumIdentity]
  exact sum_congr rfl fun k hk => h k hk P hP L
lemma MatrixFinsuppCondition.inlMemInr {s : Finset ι} {f f' : ι → submoduleInProof_3} (h : ∀ k ∈ s, MatrixFinsuppCondition i (f' k) (f k)) :
    MatrixFinsuppCondition i (∏ k ∈ s, f' k) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact MatrixFinsuppCondition.reflImpl 1
  | @insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk]
    exact (h k (mem_insert_self k s)).mul (ih fun k' hk' => h k' (mem_insert_of_mem hk'))
lemma MatrixFinsuppCondition.comapBoundZeroLeOneLe {a' : submoduleInProof_3} (h : MatrixFinsuppCondition i a' a) (L : submoduleInProof_3) : comapBoundZeroLeOneLe H i (L * a') = comapBoundZeroLeOneLe H i (L * a) := by
  exact h (RangeSubmoduleCondition H i) (fun e k => finsuppIff_2 le_rfl e k) L
private lemma signTypeEqSum : ∀ {c n : ℕ}, n < 2 ^ c → ∃ b : Fin c → SignType, (n : ℤ) = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  intro c
  induction c with
  | zero => intro n hn; exact ⟨Fin.elim0, by simp at hn; simp [hn]⟩
  | succ c ih =>
    intro n hn
    obtain ⟨b, hb⟩ := ih (n := n / 2) (by rw [pow_succ] at hn; omega)
    refine ⟨Fin.cons (α := fun _ => SignType) (if n % 2 = 1 then 1 else 0) b, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
    have : ∑ k : Fin c, (b k : ℤ) * (2 ^ k.1 * 2) = 2 * ∑ k : Fin c, (b k : ℤ) * 2 ^ k.1 := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    rw [this, ← hb]
    split_ifs with h2 <;> simp only [SignType.coe_one, SignType.coe_zero] <;> omega
lemma expBound_5 {c : ℕ} {z : ℤ} (h : |z| ≤ 2 ^ c) :
    ∃ b : Fin (c + 1) → SignType, z = ∑ k, (b k : ℤ) * 2 ^ k.1 := by
  obtain ⟨b, hb⟩ := signTypeEqSum (c := c + 1) (n := z.natAbs) (by
    have h1 : (z.natAbs : ℤ) ≤ 2 ^ c := by rw [Int.natCast_natAbs]; exact h
    have h2 : z.natAbs ≤ 2 ^ c := by exact_mod_cast h1
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self c)))
  rcases le_or_gt 0 z with hz | hz
  · exact ⟨b, by rw [← hb, Int.natCast_natAbs, abs_of_nonneg hz]⟩
  · refine ⟨fun k => -b k, ?_⟩
    simp only [SignType.coe_neg, neg_mul, sum_neg_distrib, ← hb]
    rw [Int.natCast_natAbs, abs_of_neg hz, neg_neg]
def matrixInProof_384 {R : Type} [Fintype R] (v : R → ℕ) (d : ℕ) (n : R → ℕ) : matrixInProof_7 := ∑ k, Finsupp.single (v k) ((n k : ℤ) - d)
section matrixInProof_384
variable {R : Type} [Fintype R] {v : R → ℕ} {d : ℕ}
private lemma matrixEqSub_5 (hvImpl : v.Injective) (n : R → ℕ) (r : R) : matrixInProof_384 v d n (v r) = (n r : ℤ) - d := by
  simp [matrixInProof_384, Finsupp.single_apply, hvImpl.eq_iff]
private lemma matrixEqZero_85 (n : R → ℕ) (hj : j ∉ Set.range v) : matrixInProof_384 v d n j = 0 := by
  simp only [Set.mem_range, not_exists] at hj
  simp [matrixInProof_384, hj]
private lemma matrixGt_64 (hvImpl : v.Injective) {N : ℕ} :
    Function.Injective fun n : R → Fin N => matrixInProof_384 v d fun r => n r := by
  intro n n' hnn
  funext r
  have := congrArg (fun e : matrixInProof_7 => e (v r)) hnn
  simp only [matrixEqSub_5 hvImpl] at this
  exact Fin.ext (by omega)
private lemma matrixEqE (hvImpl : v.Injective) {e : matrixInProof_7} (hl : lengthInProof e ≤ d) (he : ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ n : R → Fin (2 * d + 1), (matrixInProof_384 v d fun r => n r) = e := by
  refine ⟨fun r => ⟨(e (v r) + d).toNat, ?_⟩, ?_⟩
  · have := natAbsBound_7 e (v r); omega
  · ext j
    by_cases hj : j ∈ Set.range v
    · obtain ⟨r, rfl⟩ := hj
      rw [matrixEqSub_5 hvImpl]
      have := natAbsBound_7 e (v r)
      dsimp only
      omega
    · rw [matrixEqZero_85 _ hj]
      by_contra hNeInProof
      exact hj (he j (Finsupp.mem_support_iff.2 (Ne.symm hNeInProof)))
end matrixInProof_384

private lemma monoSubmodule (s : SignType) (k : ℕ) : MatrixFinsuppCondition i (mono i (s, -(k : ℤ))) (((s : ℤ) * 2 ^ k : ℤ) : submoduleInProof_3) := by
  intro P hP L
  rw [coeffSumIdentity_3 hP (monoInProof_3 _ le_rfl (Nat.lt_succ_self i)), coeffSumIdentity_3 hP (CoeffSupportCondition.natAbsMvPolynomial _), depMemFinsupp_2,
    submoduleEqZ_3]
  push_cast [neg_neg, zpow_natCast]
  ring

theorem indicatorIdentity_2 {R : Type} [Fintype R] {v : R → ℕ} (hvImpl : v.Injective) {c : ℕ} (hD : 0 < D) (h : idealEqLog D w ≤ 2 ^ c)
    (hw : ∀ e ∈ w.coeff.support, ∀ j ∈ e.support, j ∈ Set.range v) :
    ∃ b : (R → Fin (2 * (D * c) + 1)) → Fin (c + 1) → SignType,
      MatrixFinsuppCondition i (∑ n, ∑ k, normEqCastGt (matrixInProof_384 v (D * c) fun r => n r) * mono i (b n k, -(k.1 : ℤ))) w := by
  have hb : ∀ n : R → Fin (2 * (D * c) + 1), ∃ b : Fin (c + 1) → SignType,
      w.coeff (matrixInProof_384 v (D * c) fun r => n r) = ∑ k, (b k : ℤ) * 2 ^ k.1 := fun n => expBound_5 (aevalIdentityLeMax h _)
  choose b hb using hb
  refine ⟨b, ?_⟩
  have hsub : w.coeff.support ⊆
      Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (matrixInProof_384 v (D * c) fun r => n r)) := by
    intro e he
    obtain ⟨n, hn⟩ := matrixEqE hvImpl (d := D * c) (finBound hD h he) (hw e he)
    exact mem_image.2 ⟨n, mem_univ _, hn⟩
  have h1 : ∀ n : R → Fin (2 * (D * c) + 1), ∑ k, normEqCastGt (matrixInProof_384 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : submoduleInProof_3)
      = AddMonoidAlgebra.single (matrixInProof_384 v (D * c) fun r => n r) (w.coeff (matrixInProof_384 v (D * c) fun r => n r)) := by
    intro n
    rw [← mul_sum, ← Int.cast_sum, ← hb n, submoduleEqAddMonoidAlgebra, normEqCastGt, AddMonoidAlgebra.single_mul_single, add_zero, one_mul]
  have hw' : w = ∑ n : R → Fin (2 * (D * c) + 1), ∑ k, normEqCastGt (matrixInProof_384 v (D * c) fun r => n r) * (((b n k : ℤ) * 2 ^ k.1 : ℤ) : submoduleInProof_3) := by
    simp only [h1]
    calc w = w.coeff.sum AddMonoidAlgebra.single := (AddMonoidAlgebra.sum_coeff_single w).symm
      _ = ∑ e ∈ Finset.univ.image (fun n : R → Fin (2 * (D * c) + 1) => (matrixInProof_384 v (D * c) fun r => n r)),
            AddMonoidAlgebra.single e (w.coeff e) :=
          Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)
      _ = _ := sum_image fun n _ n' _ hnn => matrixGt_64 hvImpl hnn
  conv_rhs => rw [hw']
  exact MatrixFinsuppCondition.mprInProof fun n _ => MatrixFinsuppCondition.mprInProof fun k _ => (MatrixFinsuppCondition.reflImpl _).mul (monoSubmodule _ _)

end
end ArithmeticProofFramework.DyadicCycleBound
