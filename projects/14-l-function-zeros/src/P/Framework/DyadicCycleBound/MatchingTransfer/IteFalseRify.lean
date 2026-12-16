module

public import P.Framework.DyadicCycleBound.MatchingTransfer.RangeRenamingAddSubgroupCondition

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.CompValTheory
open Finset hPowIdentity_7 Classical
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J submoduleSubmonoidEnd T : Type} [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype T]
  (A : matrixAddSubgroup x w) (IsOpenIsConnectedCondition : addSubgroupSubmodule J submoduleSubmonoidEnd T x w) (c : J → Bool ⊕ submoduleSubmonoidEnd → F)

abbrev cutOutInWeightElim (J submoduleSubmonoidEnd : Type) (x w : ℕ) := J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ addSubgroupInProof x w) ⊕ Bool × J × addSubgroupInProof x w
def CutOutInWeightElimCondition : Prop := ∀ h a m,
  CutOutInWeightImpl (Sum.elim (fun q : Bool × (addSubgroupInProof x w ⊕ submoduleInProof_7 x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
          == h)
          fun q : Bool × addSubgroupInProof x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def mvPolynomialInProof_4 (x w : ℕ) (α : J × inlInProof_16 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def RangeRenamingCutOutInWeightCondition (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ submoduleSubmonoidEnd) → F), rangeRenaming (fun j k => c (j, k))
    →
  ∀ α : J × inlInProof_16 (x + 1) → F, CutOutInWeightImpl (fun r : J × addSubgroupInProof κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + mvPolynomialInProof_4 x w α)
    fun z => ∑ y, adjoinEqTop (∀ j, y (j, .inl (.inl true)) = α j) * (IsOpenIsConnectedCondition κ (Sum.elim (Sum.elim c z) y) * PrImpl
        y)
def Core (m : J → intermediateFieldMatrix x → F) (α : intermediateFieldInProof_6 x → J × inlInProof_16 (x + 1) → F) (z : cutOutInWeightElim J submoduleSubmonoidEnd x w → F) : submoduleInProof_3 :=
  ∑ σ : J × submoduleInProof_7 x w → F, (∑ θ : J → dEqAdd x × Fin w → F, adjoinEqTop (∀ j, θ j = θ (fderivIdentityInl c j)) *
    polynomialInProof_2 A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
            Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, adjoinEqTop (∀ j, Y (j, .inl (.inl true)) = α κ j) * (algebraicIndependentEqZero IsOpenIsConnectedCondition c m (fun j q => σ (j, q)) κ Y *
        PrImpl Y)

lemma cutOutInWeightGt_5 {Λ : Type} (sd : Λ → Bool) (r : Bool × addSubgroupInProof x w → Λ) : CutOutInWeightImpl sd (x * w) fun z => submoduleInProof_94 fun q
    => z (r q) := by
  refine ((CutOutInWeightImpl.inlMemInr fun k : addSubgroupInProof x w => CutOutInWeightImpl.cutOutInWeightGt (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : addSubgroupInProof x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [submoduleInProof_94, prodIdentity]

def topBound_3 (h : Bool) : cutOutInWeightElim J submoduleSubmonoidEnd x w ⊕ J × submoduleInProof_7 x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def ncardCard (h : Bool) (m : intermediateFieldMatrix x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def submoduleInProof_408 (m : J → intermediateFieldMatrix x → F) (z : cutOutInWeightElim J submoduleSubmonoidEnd x w ⊕ J × submoduleInProof_7 x w → F) (j : J) (θ : dEqAdd x × Fin w → F) : submoduleInProof_3
    :=
  existsMatrixTrace A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A IsOpenIsConnectedCondition c} {π : J → J} {m : J → intermediateFieldMatrix x → F}
lemma cutOutInWeightGtSubmodule_5 (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeightImpl (topBound_3 c h) (ncardCard h (m j) w) fun y => ∑ θ, submoduleInProof_408 A c m y j θ := by
  refine (((CutOutInWeightImpl.inlMemInr fun q : submoduleInProof_7 x w => CutOutInWeightImpl.detLog (sd := topBound_3 c h) (T := fun y => adjoinEqTop (y (.inr (j,
      q)) = 0))
      (topBound_3 c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (cutOutInWeightGt_5 (topBound_3 c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [ncardCard, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [submoduleInProof_408, existsMatrixTrace, a, z, prodIdentity, funext_iff]
    · intro θ n
      simp only [submoduleInProof_408, existsMatrixTrace, if_neg a, z]
      rw [valueEqZero_9 fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma cutOutInWeightGtSubmodule (h0 : ElimActCondition A) (h2 : CutOutInWeightElimCondition A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeightImpl (topBound_3 c h) (ncardCard h (m j) w + ncardCard h (m j') w) fun y => ∑ θ, submoduleInProof_408 A c m y j θ * submoduleInProof_408 A
            c m y j' θ := by
  obtain ⟨k1Impl, k2Impl, k3, k4⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).supportEqAlgebraMap (flagInProof_2 := topBound_3 c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (cutOutInWeightGt_5 (topBound_3 c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [topBound_3, k2Impl, k4]
  · rw [← e]; simp only [ncardCard]; linarith
  · simp only [submoduleInProof_408, existsMatrixTrace, if_pos k1Impl, if_pos k2Impl, if_pos k3, if_neg k4, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma cutOutInWeightGtInl_3 (h3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition γ) (h : Bool) (κ : intermediateFieldInProof_6 x) (v : rangeRenaming fun j k => matrixInProof_23 c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × inlInProof_16 (x + 1) → F) : CutOutInWeightImpl (topBound_3 c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + mvPolynomialInProof_4 x w α else 0)
      fun y => ∑ Y, adjoinEqTop (∀ j, Y (j, .inl (.inl true)) = α j) * (algebraicIndependentEqZero IsOpenIsConnectedCondition c m (fun j q => y (.inr (j,
          q))) κ Y * PrImpl Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (matrixInProof_23 c fun j => m j (.inr κ)) v α).supportEqAlgebraMap (flagInProof_2 := topBound_3 c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [topBound_3, matrixInProof_23, hκ]
  · rw [if_neg hκ]
    exact CutOutInWeightImpl.detLog false fun y y' hy => by
      simp only [algebraicIndependentEqZero, fun p : J × addSubgroupInProof κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [topBound_3, hκ])]

lemma ncardCardLeCard (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, ncardCard h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (sumIdentity_79 fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [sumIdentity_41, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [ncardCard, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma cutOutInWeightEqCard (h0 : ElimActCondition A) (h2 : CutOutInWeightElimCondition A) (h3 : RangeRenamingCutOutInWeightCondition IsOpenIsConnectedCondition γ) (v : rangeRenaming c) (z : ∀ j, ActInrCondition (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (fderivIdentityInl c j)) (α : intermediateFieldInProof_6 x → J × inlInProof_16 (x + 1) → F) (h : Bool) :
    CutOutInWeightImpl (Sum.elim (fun _ => false) fun q : Bool × J × addSubgroupInProof x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, mvPolynomialInProof_4 x w (α (h, κ))) (Core A IsOpenIsConnectedCondition c m
          α) := by
  have hvImpl := fderivIdentity_4 c v
  have hP : ∀ j : {j // InlCondition c j}, CutOutInWeightImpl (topBound_3 c h)
      (ncardCard h (m j) w + if fderivIdentityInl c j.1 = j.1 then 0 else ncardCard h (m (fderivIdentityInl c j)) w)
      fun y => ∑ θ, submoduleInProof_408 A c m y j θ * if fderivIdentityInl c j.1 = j.1 then 1 else submoduleInProof_408 A c m y (fderivIdentityInl c j) θ
          :=
    fun j => if n : fderivIdentityInl c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using cutOutInWeightGtSubmodule_5 h (inlNeOne hvImpl n) ((z j).1 (inlNeOne
          hvImpl n))
    else by simpa only [if_neg n] using cutOutInWeightGtSubmodule h0 h2 h (inlIdentity_16 hvImpl n j.2) (e j)
  have ha := ncardCardLeCard (m := m) (w := w) h fun j => (z j).2.1 h
  refine (CutOutInWeightImpl.mprInProof (sd := Sum.elim (fun _ => false) fun q : Bool × J × addSubgroupInProof x w => q.1 == h)
    (fun q : J × submoduleInProof_7 x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((CutOutInWeightImpl.inlMemInr hP).mul
      (CutOutInWeightImpl.inlMemInr fun κ => cutOutInWeightGtInl_3 h3 h κ ((iffRangeRenamingMatrix_2 (L := Unit) (b := fun j => m j (.inr κ)) hvImpl fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (cardEqAlgebraMap (inlConditionIff hvImpl) fun j => submoduleInProof_408 A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (inlConditionIff hvImpl) fun j => ncardCard h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end ArithmeticProofFramework.DyadicCycleBound.CompValTheory
