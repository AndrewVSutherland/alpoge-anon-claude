module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.IsBoundedRangeCons

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {D : NodePosSigmaData B}
  (t : SignTypeValCondition D Z W)

theorem sumEqLog_3 : ∑ b, t.sumSmallGt b = ∑ b, sinInProof (D.valuationIdentity_11 b) * Real.log (Fintype.card t.FrameCondition) +
    ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) := by
  simp only [SignTypeValCondition.sumSmallGt, sum_add_distrib, ← mul_sum, ← sum_mul, sum_fiberwise]
  ring

theorem inlGtIdentity :
    IsRationalTensorRestriction (tensorKroneckerProduct (inlGt (fun _ : B => t.FrameCondition) fun b => inrInProof_4 V fun q : Q D => q.isLeft ∧ mulEqZero D q = b)
      (inlGt (fun _ : D.J => t.TrdegOverCondition) fun j =>
        inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ q = .inr (.inr j)))
      (evalIdentity_2 t V ∅) := by
  rw [inlGt, inlGt, mulIdentity_84, evalIdentity_2]
  refine mulSumSumComm (Equiv.refl _) (fun _ => mul_one 1) fun p => ?_
  rcases p with v | a | j | j
  · exact Loc.locInProof_11 (fun _ => Classical.arbitrary (PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t)) fun h _ y => by
      simp [DistCondition_5, elimElimCondition]
  · exact Loc.locInProof_2 (locInProof_2 t _) (fun k => (k, Classical.arbitrary (PostCarrier t)))
      (fun y k => adjoinEqTop (y.1 (D.node a) = k.1)) (fun h _ k => iteEqRightEq t (notElimCondition _) _ _ _ _)
      fun h _ y => by simp [DistCondition_5, locInProof_2, mulEqZero]
  all_goals
    exact Loc.locInProof_2 (locInProof_2 t _) (fun k => (k, Classical.arbitrary (PostCarrier t)))
      (fun y k => adjoinEqTop (y.2 j = k.2)) (fun h _ k => iteEqRightEq t (notElimCondition _) _ _ _ _)
      fun h _ y => by simp [DistCondition_5, locInProof_2, mulEqZero]

theorem evalIdentityNeZero_2 : evalIdentity_2 t V ∅ ≠ 0 :=
  (inlGtIdentity t).lamNeZero (valueNeZero_9 (inlGtNeZero _ _) (inlGtNeZero _ _))

theorem sumLePolynomial (F : Flat) (y : V → EuclideanPlane) :
    ∑ b, t.sumSmallGt b ≤ F.val (labelledTensor (evalIdentity_2 t V ∅) (D.elimPos_2 y)) := by
  refine Eq.trans_le ?_ (F.finrankBound (inlGtIdentity t) _)
  rw [F.mul _ _ _ (inlGtNeZero _ _) (inlGtNeZero _ _), polynomialEqLog, polynomialEqLog, sumEqLog_3]
  simp only [inrEqXIdentity, xIdentityIdentity, xIdentityIdentity_2]

def DifferentiableOnIccCondition (H : Finset D.C) : Q D → Prop
  | .inr (.inr j) => D.hMap_45 j ∈ H
  | q => ¬ElimCondition_4 H q

def inlInr_76 (H : Finset D.C) : V ⊕ Q D → ContinuousDifferentiableCondition t × PostCarrier t → PriorityBleLeOfBleEqTrueBleClass t × PostCarrier t → ℚ
  | .inl _, _, _ => 1
  | .inr (.inl a), h, x => evalEqUniv t (ElimCondition_4 H (.inl a)) (.inl a) (locInProof_2 t (.inl a) h.1) x.1 x.2
  | .inr (.inr (.inl j)), h, x =>
    adjoinEqTop (x.2 j = h.2 j) * if D.hMap_45 j ∈ H then 1 else adjoinEqTop (x.1 = locInProof_2 t (.inr (.inl j)) h.1)
  | .inr (.inr (.inr j)), h, x => adjoinEqTop (x.1 = locInProof_2 t (.inr (.inr j)) h.1) *
    if D.hMap_45 j ∈ H then t.η j (h.1.1 (D.nodeDist j)) (h.2 j) (h.1.2 j) else 1

omit [Fintype B] [DecidableEq B] in
theorem elimConditionIff {H : Finset D.C} {j : D.J} : ElimCondition_4 H (.inr (.inl j)) ↔ D.hMap_45 j ∈ H := by
  simp [ElimCondition_4, elimInProof_24]

omit [Fintype B] [DecidableEq B] in
theorem notElimConditionInr {H : Finset D.C} {j : D.J} : ¬ElimCondition_4 H (.inr (.inr j)) := by
  simp [ElimCondition_4, elimInProof_24]

omit [DecidableEq V] in
theorem matrixEqAdd_12 (H : Finset D.C) : evalIdentity_2 t V H = mvPowerSeriesDvdDiagonal (fun _ => 1) (inlInr_76 t H) := by
  funext x
  simp only [evalIdentity_2, mvPowerSeriesDvdDiagonal, Fintype.sum_prod_type, one_mul]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_eq_single fun j => (x (.inr (.inr (.inl j)))).2 j]
  · simp only [Fintype.prod_sum_type, ← prod_mul_distrib]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (prod_congr rfl fun j _ => ?_))
    dsimp only [elimElimCondition, inlInr_76, Sum.elim_inr]
    by_cases hj : D.hMap_45 j ∈ H
    · rw [postIdentity t (elimConditionIff.2 hj), iteEqRightEq t notElimConditionInr, if_pos hj, if_pos hj]
      simp [post, locInProof_2, mul_comm]
    · rw [iteEqRightEq t (mt elimConditionIff.1 hj), iteEqRightEq t notElimConditionInr, if_neg hj, if_neg hj]
      simp
  · intro o ho
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ho
    exact prod_eq_zero (mem_univ (.inr (.inr (.inl j))))
      (mul_eq_zero_of_left (valueEqZero_9 (Ne.symm hj)) _)

theorem evalIdentityEqInr (H : Finset D.C) :
    IsRationalTensorRestriction (evalIdentity_2 t V H) (tensorKroneckerProduct (tensorKroneckerProduct (inlGt (fun _ : B => t.FrameCondition) fun b =>
            inrInProof_4 V fun q : Q D => DifferentiableOnIccCondition H q ∧ mulEqZero D q = b)
      (inlGt (fun _ : D.J => t.TrdegOverCondition) fun j => inrInProof_4 V fun q : Q D =>
        q = .inr (.inr j) ∨ (D.hMap_45 j ∉ H ∧ q = .inr (.inl j))))
      (inlGt t.Dc fun j =>
        inrInProof_4 V fun q : Q D => q = .inr (.inl j) ∨ (D.hMap_45 j ∈ H ∧ q = .inr (.inr j)))) := by
  rw [matrixEqAdd_12, inlGt, inlGt, inlGt, mulIdentity_84, mulIdentity_84]
  refine mulSumSumComm (Equiv.refl _) (fun _ => by simp) fun p => Loc.locInProof_19
    (equivalenceGt (equivalenceGt (equivalenceDistCondition _ p) (equivalenceDistCondition _ p))
      (equivalenceDistCondition _ p)) id (inlInr_76 t H p) ?_ (fun h _ y => by rw [submoduleEqMul, submoduleEqMul] <;> rfl)
    fun _ _ _ => rfl
  rintro a b ⟨⟨h1, h2⟩, h3⟩
  funext x
  rcases p with v | c | j | j
  · rfl
  · by_cases hA : ElimCondition_4 H (.inl c)
    · simp only [inlInr_76, postIdentity t hA]; rfl
    · simp only [inlInr_76, locInProof_2, h1 (D.node c) (inrIff.2 ⟨hA, rfl⟩)]
  · have e3Impl := h3 j (inrIff.2 (Or.inl rfl))
    by_cases hj : D.hMap_45 j ∈ H
    · simp only [inlInr_76, if_pos hj, e3Impl]
    · simp only [inlInr_76, if_neg hj, locInProof_2, e3Impl,
        h1 (D.nodeDist j) (inrIff.2 ⟨mt elimConditionIff.1 hj, rfl⟩),
        h2 j (inrIff.2 (Or.inr ⟨hj, rfl⟩))]
  · have e2 := h2 j (inrIff.2 (Or.inl rfl))
    by_cases hj : D.hMap_45 j ∈ H
    · simp only [inlInr_76, if_pos hj, locInProof_2, e2, h1 (D.nodeDist j) (inrIff.2 ⟨hj, rfl⟩),
        h3 j (inrIff.2 (Or.inr ⟨hj, rfl⟩))]
    · simp only [inlInr_76, if_neg hj, locInProof_2, e2]

theorem polynomialLeLog_8 (F : Flat) (y : V → EuclideanPlane) (H : Finset D.C) :
    F.val (labelledTensor (evalIdentity_2 t V H) (D.elimPos_2 y)) ≤
      ∑ b, sinInProof (xIdentity_24 D '' {q | DifferentiableOnIccCondition H q ∧ mulEqZero D q = b}) * Real.log (Fintype.card t.FrameCondition) +
        ∑ j, D.lengthInProof j * Real.log (Fintype.card t.TrdegOverCondition) - ∑ j with D.hMap_45 j ∈ H,
          D.lengthInProof j * (Real.log (Fintype.card t.TrdegOverCondition) - Real.log (Fintype.card (t.Dc j))) := by
  refine (F.finrankBound (evalIdentityEqInr t H) _).trans_eq ?_
  rw [F.mul _ _ _ (valueNeZero_9 (inlGtNeZero _ _) (inlGtNeZero _ _)) (inlGtNeZero _ _),
    F.mul _ _ _ (inlGtNeZero _ _) (inlGtNeZero _ _), polynomialEqLog, polynomialEqLog, polynomialEqLog, sum_filter,
    add_assoc, add_sub_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [inrEqXIdentity]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : D.hMap_45 j ∈ H <;>
    simp only [hj, not_true_eq_false, not_false_eq_true, true_and, false_and, or_false, false_or,
      or_comm, xIdentityEqZero, xIdentityIdentity_2, ↓reduceIte] <;> ring

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

theorem polynomialLeSum (F : Flat) (y : V → EuclideanPlane) :
    F.val (labelledTensor (evalIdentity_2 t V ∅) (D.elimPos_2 y)) ≤ ∑ b, t.sumSmallGt b := by
  refine (polynomialLeLog_8 t F y ∅).trans ?_
  simp only [sumEqLog_3, notMem_empty, filter_false, sum_empty, sub_zero, add_le_add_iff_right]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (xIdentityBound hD fun q h => h.2)
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype B] in
theorem subBound_44 (i : D.C) :
    sinInProof (xIdentity_24 D '' {q | DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = D.hMap_27 i}) ≤
      sinInProof (D.valuationIdentity_11 (D.hMap_27 i)) - D.filterAffineMap i := by
  have hR : (D.sumMemSubmodule_2 i).Finite := (Set.toFinite _).union (Set.toFinite _)
  refine (eqEmptyOrNonemptyValueNonnegLe ?_ hR.isBounded).trans (hD.rem i)
  rintro _ ⟨a | j | j, ⟨hk, hn⟩, rfl⟩
  · exact Or.inl ⟨a, ⟨hn, fun h => hk ⟨i, mem_singleton_self i, h⟩⟩, rfl⟩
  · exact Or.inl ⟨D.submatrixEqMul j,
      ⟨hn, fun h => hk ⟨i, mem_singleton_self i, (hD.hOptionIdentity j).symm.trans h⟩⟩, rfl⟩
  · exact Or.inr ⟨j, mem_singleton.1 hk, rfl⟩

theorem polynomialLeSum_2 (F : Flat) (y : V → EuclideanPlane) (i : D.C) :
    F.val (labelledTensor (evalIdentity_2 t V {i}) (D.elimPos_2 y)) ≤ ∑ b, t.sumSmallGt b - t.evalNeTop i := by
  have hL : 0 ≤ Real.log (Fintype.card t.FrameCondition) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  refine (polynomialLeLog_8 t F y {i}).trans ?_
  rw [sumEqLog_3, SignTypeValCondition.evalNeTop, ← add_sum_erase _ _ (mem_univ (D.hMap_27 i)),
    ← add_sum_erase _ _ (mem_univ (D.hMap_27 i))]
  simp only [mem_singleton]
  linarith [mul_le_mul_of_nonneg_right (subBound_44 hD i) hL,
    sum_le_sum fun b (_ : b ∈ univ.erase (D.hMap_27 i)) => mul_le_mul_of_nonneg_right
      (xIdentityBound hD (r := fun q => DifferentiableOnIccCondition {i} q ∧ mulEqZero D q = b) fun q h => h.2) hL]

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
