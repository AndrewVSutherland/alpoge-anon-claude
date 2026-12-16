module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.InlInr

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀]
  [DecidableEq Z₀] [Fintype W₀] {D : NodePosSigmaData B} (t : SignTypeValCondition D Z W) (T : FamImpl B Z W V X)
  (T₀ : FamImpl B Z₀ W₀ V X₀) (s : B → Finset Z₀) (H : Finset D.C) (i : D.C)

def distGt (ι : Z₀) :
    ∀ p, PostCarrier_2 Z₀ W₀ X X₀ t → setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p → ℚ :=
  submoduleInProof_167 t (ValuationConditionConjCondition (insert i H)) (ElimCondition_4 (insert i H)) fun q z => if elimInProof_24 D q = some i then ι else z
    (mulEqZero D q)

def rangeConditionImage : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (fun h : PostCarrier_2 Z₀ W₀ X X₀ t × Z₀ => wt t T T₀ s h.1) fun p h => distGt t H i h.2 p h.1

def drop (b : B) (ι : Z₀) : B → Finset Z₀ := Function.update s b ((s b).erase ι)

def only (b : B) (ι : Z₀) (b' : B) : Option Z₀ := if b' = b then some ι else none

def submoduleInProof_360 (ι : Z₀) : (∀ p, setoidMembership (fun v => X v × X₀ v) (fun _ : Q D => submoduleInProof Z₀ W₀ t) p) → ℚ :=
  mvPowerSeriesDvdDiagonal (wt t T T₀ (drop s (D.hMap_27 i) ι)) (distGt t H i ι)

omit [Fintype V][DecidableEq V][∀ v, Fintype (X v)][∀ v, Fintype (X₀ v)][Fintype Z₀][Fintype W₀] in
theorem dropEqMul (b : B) (ι : Z₀) (h : PostCarrier_2 Z₀ W₀ X X₀ t) :
    wt t T T₀ (drop s b ι) h = adjoinEqTop (h.1.2.1 b ≠ ι) * wt t T T₀ s h := by
  simp only [wt, ← mul_assoc, ← submoduleEqMul]
  congr 2
  refine propextExactsEq ?_
  rw [drop, Function.forall_update_iff s fun b' S => h.1.2.1 b' ∈ S, mem_erase]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun b' => if e : b' = b then e ▸ h2 else h3 b' e⟩,
    fun ⟨h1, h2⟩ => ⟨⟨h1, h2 b⟩, fun b' _ => h2 b'⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem insertIffElim {H : Finset D.C} {i : D.C} {q : Q D} :
    ValuationConditionConjCondition (insert i H) q ↔ elimInProof_24 D q = some i ∨ ValuationConditionConjCondition H q := by
  rw [ValuationConditionConjCondition, ValuationConditionConjCondition, elimConditionIffElim_2, or_assoc]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem distGtEqSubmodule (ι : Z₀) {q : Q D} (hq : elimInProof_24 D q ≠ some i) (h : PostCarrier_2 Z₀ W₀ X X₀ t)
    (x : submoduleInProof Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x =
      submoduleInProof_167 t (ValuationConditionConjCondition H) (ElimCondition_4 H) (fun q z => z (mulEqZero D q)) (.inr q) h x := by
  simp [distGt, submoduleInProof_167, insertIffElim, elimConditionIffElim_2, hq]

omit [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem locIdentity_26 (ι : Z₀) {q : Q D} (hq : elimInProof_24 D q = some i) (h : PostCarrier_2 Z₀ W₀ X X₀ t)
    (x : submoduleInProof Z₀ W₀ t) :
    distGt t H i ι (.inr q) h x = adjoinEqTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q)) * adjoinEqTop (x.1.1 = ι) *
      (post t q (locInProof_2 t q (h.2 ι)) x.2.2 *
        adjoinEqTop (∀ ι', ι' ≠ ι → x.2.1 ι' = locInProof_2 t q (h.2 ι'))) := by
  simp [distGt, submoduleInProof_167, gen, cardLeN, postIdentity t (elimConditionIffElim_2.2 (.inl hq)), hq, insertIffElim]

variable {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include hD

theorem submoduleIdentity_103 : rangeConditionImage t T T₀ s H i = submoduleInProof_149 t T T₀ s (insert i H) + ∑ ι, submoduleInProof_360 t T T₀ s H i ι := by
  funext x
  simp only [rangeConditionImage, submoduleInProof_149, submoduleInProof_360, mvPowerSeriesDvdDiagonal, Pi.add_apply, Finset.sum_apply, dropEqMul,
    Fintype.sum_prod_type (α₁ := PostCarrier_2 Z₀ W₀ X X₀ t)]
  conv_rhs => rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  have hn : ∏ p, distGt t H i (h.1.2.1 (D.hMap_27 i)) p h (x p) =
      ∏ p, submoduleInProof_167 t (ValuationConditionConjCondition (insert i H)) (ElimCondition_4 (insert i H)) (fun q z => z (mulEqZero D q)) p h (x p) := by
    refine prod_congr rfl fun p _ => ?_
    rcases p with v | q
    · rfl
    simp only [distGt, submoduleInProof_167]
    split_ifs with hq <;> simp [elimInProof_59 hD, hq]
  rw
    [← hn, ← sumIdentity_97 (h.1.2.1 (D.hMap_27 i)) fun ι => wt t T T₀ s h * ∏ p, distGt t H i ι p h (x
      p),
    ← sum_add_distrib]
  refine sum_congr rfl fun ι _ => ?_
  by_cases e : h.1.2.1 (D.hMap_27 i) = ι <;> simp [e]

variable {H i} (hi : i ∉ H)
include hi

omit [Fintype B] [Fintype Z] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀] [Fintype W₀] in
theorem locIdentity_22 {q : Q D} (hq : elimInProof_24 D q = some i) (h : PostCarrier_2 Z₀ W₀ X X₀ t) (x : submoduleInProof Z₀ W₀ t) :
    submoduleInProof_167 t (ValuationConditionConjCondition H) (ElimCondition_4 H) (fun q z => z (mulEqZero D q)) (.inr q) h x =
      adjoinEqTop (q.isLeft → x.1.2 = h.1.2.2 (mulEqZero D q)) * adjoinEqTop (x.2.1 = fun ι => locInProof_2 t q (h.2 ι)) := by
  simp only [submoduleInProof_167, gen]
  rw [exactsEq t (notElimCondition_2 hi hq),
    oneIdentity_2 fun h' => absurd h' (notElimFalseNeTrue hD hi hq), mul_one]

theorem submoduleIdentity_191 [Nonempty Z₀] :
    IsRationalTensorRestriction (rangeConditionImage t T T₀ s H i)
      (tensorKroneckerProduct (submoduleInProof_149 t T T₀ s H) (famBox_2 Z₀ (inrInProof_4 V fun q => elimInProof_24 D q = some i))) := by
  rw [rangeConditionImage, submoduleInProof_149, famBox_2, mulIdentity_84]
  refine mulSumSumComm (Equiv.refl _) (fun _ => (mul_one _).symm) fun p => ?_
  rcases p with v | q
  · exact Loc.locInProof_11 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by simp [distGt, submoduleInProof_167]
  by_cases hq : elimInProof_24 D q = some i
  · refine Loc.mprInProof (fun y (k : PriorityBleLeOfBleEqTrueBleClass t) => post t q k y.2.2)
      (fun y k => ((y.1, Function.update y.2.1 y.1.1 k, y.2.2), y.1.1)) fun h _ y => ?_
    simp only [Equiv.refl_apply, locIdentity_26 t H i _ hq, locIdentity_22 t hD hi hq, inrIff, hq,
      true_implies, updateInProof_3]
    by_cases hy : y.1.1 = h.2
    · rw [Fintype.sum_eq_single (locInProof_2 t q (h.1.2 y.1.1))]
      · simp [hy]
        ring
      · intro k hk
        simp [valueEqZero_9 hk]
    · simp [valueEqZero_9 hy]
  · exact Loc.locInProof_11 (fun y => (y, Classical.arbitrary Z₀)) fun h _ y => by
      simp [distGtEqSubmodule t H i h.2 hq, hq]

theorem submoduleEvalIdentity_2 (ι : Z₀) : IsRationalTensorRestriction (tensorKroneckerProduct (submoduleInProof_360 t T T₀ s H i ι) (evalIdentity_2 t V ∅))
    (tensorKroneckerProduct (evalIdentity_2 t V {i}) (submoduleInProof_149 t T T₀ (drop s (D.hMap_27 i) ι) H)) := by
  rw [submoduleInProof_360, evalIdentity_2, evalIdentity_2, submoduleInProof_149, mulIdentity_84, mulIdentity_84]
  refine mulSumSumComm (toFunInvFun_5 t fun _ => only (D.hMap_27 i) ι) (fun h => ?_) fun p => ?_
  · simp only [toFunInvFun_5, Equiv.coe_fn_mk, mul_one, one_mul, dropEqMul]
    by_cases hz : h.1.1.2.1 (D.hMap_27 i) = ι
    · simp [hz]
    have hl : ∀ b, only (D.hMap_27 i) ι b ≠ some (h.1.1.2.1 b) := fun b => by
      unfold only; split_ifs with hb
      exacts [fun e => hz (by subst hb; exact (Option.some.inj e).symm), nofun]
    simp [wt, finsuppDomLCongr, hl]
  rcases p with v | q
  · exact Loc.locInProof_11 (fun x => (x.2, x.1)) fun h _ x => by simp [distGt, submoduleInProof_167, elimElimCondition, toFunInvFun_5]
  by_cases hn : mulEqZero D q = D.hMap_27 i
  · have hc : only (D.hMap_27 i) ι (mulEqZero D q) = some ι := by simp [only, hn]
    refine Loc.subst (fun x => adjoinEqTop (elimInProof_24 D q = some i → x.1.1.1 = ι))
      (fun x => ((x.1.2.1 ι, x.1.2.2), (x.1.1, Function.update   x.1.2.1 ι x.2.1, x.1.2.2)))
      fun h hS x => ?_
    by_cases hq : elimInProof_24 D q = some i
    · simp [locIdentity_26 t H i ι hq, elimElimCondition, toFunInvFun_5, hq, locIdentity_22    t hD hi hq, locEqElim, hc,
        locEqUpdate t _ _ q hc, updateInProof_7, iteEqRightEq                     t (notElimCondition q),
        postIdentity t (elimConditionIffElim.2 hq)]
      ring
    have hNeInProof : h.1.1.2.1 (mulEqZero D q) ≠ ι := by
      rw [hn]; exact equivalenceInProof (left_ne_zero_of_mul (by            rwa [mul_one, dropEqMul] at hS))
    have key := updateEqMul t (ElimCondition_4 H q) q hNeInProof (fun ι' =>     locInProof_2 t q (h.1.2 ι')) x.1.2.1 x.2.1
      (locInProof_2 t q h.2) x.1.2.2
    beta_reduce at key
    simp [distGtEqSubmodule t H i ι hq, elimElimCondition, toFunInvFun_5, submoduleInProof_167, gen,    hq, locEqElim, hc,
      locEqUpdate t _ _ q hc, iteEqRightEq t (notElimCondition                     q), iteEqRightEq t
        (hq ∘ elimConditionIffElim.1)]
    linear_combination (-(adjoinEqTop (q.isLeft → x.1.1.2 = h.1.1.2.2 (mulEqZero D q)) *
      adjoinEqTop (ValuationConditionConjCondition H q → x.1.1.1 = h.1.1.2.1 (mulEqZero D q)))) * key
  · have hq : elimInProof_24 D q ≠ some i := fun e => hn (elimInProof_59 hD e)
    have hc : only (D.hMap_27 i) ι (mulEqZero D q) = none := by simp [only, hn]
    exact Loc.locInProof_11 (fun x => (x.2, x.1)) fun h _ x => by
      simp [distGtEqSubmodule t H i ι hq, elimElimCondition, toFunInvFun_5, submoduleInProof_167, locEqElim, hc,
        locIdentity_16 t _ _ q hc, iteEqRightEq t (notElimCondition q), iteEqRightEq t
          (hq ∘ elimConditionIffElim.1)]
      ring

variable (F : Flat) (y : V → EuclideanPlane) {U : ℝ}
  (hU : ∀ s, submoduleInProof_149 t T T₀ s H ≠ 0 → F.val (labelledTensor (submoduleInProof_149 t T T₀ s H) (D.elimPos_2 y)) ≤ U)
include hU

theorem polynomialLePos_2 [Nonempty Z₀] (h0 : rangeConditionImage t T T₀ s H i ≠ 0) :
    F.val (labelledTensor (rangeConditionImage t T T₀ s H i) (D.elimPos_2 y)) ≤
      U + sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) := by
  have hr := submoduleIdentity_191 t T T₀ s hD hi
  have hn : submoduleInProof_149 t T T₀ s H ≠ 0 := fun e => hr.lamNeZero h0 (by rw [e]; funext; simp [tensorKroneckerProduct])
  refine (F.finrankBound hr _).trans ((F.mulLeMax _ _ _).trans (add_le_add (hU s hn) ?_))
  rw [polynomialEqLog_3, inrEqXIdentity]
  exact mul_le_mul_of_nonneg_right (xIdentityLePos hD i) (Real.log_natCast_nonneg _)

theorem polynomialLeSub (ι : Z₀) (h0 : submoduleInProof_360 t T T₀ s H i ι ≠ 0) :
    F.val (labelledTensor (submoduleInProof_360 t T T₀ s H i ι) (D.elimPos_2 y)) ≤ U - t.evalNeTop i := by
  have hr := submoduleEvalIdentity_2 t T T₀ s hD hi ι
  have he := evalIdentityNeZero_2 (V := V) t
  have h1 := (F.finrankBound hr (D.elimPos_2 y)).trans (F.mulLeMax _ _ _)
  rw [F.mul _ _ _ h0 he] at h1
  linarith [polynomialLeSum_2 t hD F y i, sumLePolynomial t F y,
    hU _ fun e => hr.lamNeZero (valueNeZero_9 h0 he) (by rw [e]; funext; simp [tensorKroneckerProduct])]

theorem polynomialLePos [Nonempty V] [Nonempty Z₀] {G : ℝ} (hG : Flat.Vleft (D.elimPos_2 y) ≤ G)
    (hs : G * Real.log (Fintype.card Z₀) ≤ t.evalNeTop i) (h0 : submoduleInProof_149 t T T₀ s (insert i H) ≠ 0) :
    F.val (labelledTensor (submoduleInProof_149 t T T₀ s (insert i H)) (D.elimPos_2 y)) ≤
      U + sinInProof (D.pos '' {a | D.optionInProof a = some i}) * Real.log (Fintype.card Z₀) + G * Real.log 2 := by
  have hDerivativeIdentity_2 : F.g (D.elimPos_2 y) ≤ G := (F.vleftBound_3 _).trans hG
  have h2 := Real.log_nonneg one_le_two
  have hL := Real.log_natCast_nonneg (Fintype.card Z₀)
  have hV := mul_nonneg (valueNonneg_37 (Set.toFinite (D.pos '' {a | D.optionInProof a = some i})).isBounded) hL
  have hG2Impl := mul_nonneg ((F.valueNonneg_17 _).trans hDerivativeIdentity_2) h2
  have hI := polynomialLePos_2 t T T₀ s hD hi F y hU
  have hR : ∑ ι, submoduleInProof_360 t T T₀ s H i ι ≠ 0 →
      F.val (labelledTensor (-∑ ι, submoduleInProof_360 t T T₀ s H i ι) (D.elimPos_2 y)) ≤ U := fun hw => by
    rw [← neg_one_smul ℚ, F.smul (by norm_num)]
    refine (F.infinitePlaceLeLogHeight _ _ (polynomialLeSub t T T₀ s hD hi F y hU) hw).trans ?_
    linarith [mul_le_mul_of_nonneg_right hDerivativeIdentity_2 hL]
  rw [← add_neg_cancel_right (submoduleInProof_149 t T T₀ s (insert i H)) (∑ ι, submoduleInProof_360 t T T₀ s H i ι),
    ← submoduleIdentity_103 t T T₀ s H i hD] at h0 ⊢
  by_cases hi0Impl : rangeConditionImage t T T₀ s H i = 0
  · rw [hi0Impl, zero_add] at h0 ⊢
    linarith [hR fun e => h0 (by rw [e, neg_zero])]
  by_cases hw : ∑ ι, submoduleInProof_360 t T T₀ s H i ι = 0
  · rw [hw, neg_zero, add_zero]
    linarith [hI hi0Impl]
  exact (F.add _ _ _ hi0Impl (neg_ne_zero.2 hw) h0).trans (add_le_add (max_le (hI hi0Impl)
    ((hR hw).trans (by linarith))) ((div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne').symm.trans_le
    (mul_le_mul_of_nonneg_right hDerivativeIdentity_2 h2)))

end ArithmeticProofFramework.FlatRealization.IsLeftNodeTheory
