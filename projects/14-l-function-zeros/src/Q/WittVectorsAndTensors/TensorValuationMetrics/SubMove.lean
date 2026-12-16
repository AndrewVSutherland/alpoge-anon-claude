module
public import Q.WittVectorsAndTensors.TensorValuationMetrics.SubIsClosedIInter
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace MulUnusedSectionVarsTheory
open Finset Filter
set_option linter.unusedSectionVars false

lemma aNonpos {x y C : ℝ} (e : ℕ) (hy : 0 < y)
    (h : ∀ n : ℕ, x ^ n ≤ C * ((n:ℝ) + 1) ^ e * y ^ n) : x ≤ y := by
  by_contra! hxy
  have hr := (one_lt_div hy).2 hxy
  have hr0 := zero_lt_one.trans hr
  refine absurd (ge_of_tendsto' (((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C * (x / y))) fun n => (?_ : (1:ℝ) ≤ _)) (by norm_num)
  have h' := (div_le_iff₀ (pow_pos hy n)).2 (h n)
  simp only [Function.comp]
  rw [mul_div_assoc', le_div_iff₀ (pow_pos hr0 _), one_mul, pow_succ', div_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h' hr0.le]

variable {K V X Y Z : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Inhabited V] {φ : DerivationConstLinOrdCases K V → ℝ}

noncomputable def aevalIdentity (K X : Type) [Field K] (u v w : V) (x : V → X) : K :=
  adjoinEqTop (x u = x v ∧ x u = x w)

noncomputable def g (φ : DerivationConstLinOrdCases K V → ℝ) (u v w : V) : ℝ :=
  Real.log (φ (matrixInProof_26 (aevalIdentity K Bool u v w))) / Real.log 2
noncomputable def d (φ : DerivationConstLinOrdCases K V → ℝ) (u v : V) : ℝ := g φ u v v

lemma submoduleAddSubmonoid.matrixBound_137 (h : submoduleAddSubmonoid φ) (hc : Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (matrixInProof_26 (aevalIdentity K X u v w)) ≤ φ (matrixInProof_26 (aevalIdentity K Y u v w)) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.intermediateFieldGt (fun _ => f) fun x => by simp [aevalIdentity]

lemma submoduleAddSubmonoid.matrixIdentity_852 (h : submoduleAddSubmonoid φ) (n u v w) :
    φ (matrixInProof_26 (aevalIdentity K (Fin n → X) u v w)) = φ (matrixInProof_26 (aevalIdentity K X u v w)) ^ n := by
  rw [← h.pow]
  congr
  funext z
  simp only [finrankEqSubmodule, aevalIdentity, prodIdentity, funext_iff, forall_and]

lemma submoduleAddSubmonoid.oneLeMatrix_3 (h : submoduleAddSubmonoid φ) [Nonempty X] (u v w) : 1 ≤ φ (matrixInProof_26 (aevalIdentity K X u v w)) :=
  h.logBound_2 _ (fun _ => Classical.arbitrary X) (by simp [aevalIdentity])

lemma submoduleAddSubmonoid.valueNonneg_17 (h : submoduleAddSubmonoid φ) (u v w) : 0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.oneLeMatrix_3 (X := Bool) u v w)) (by positivity)
lemma submoduleAddSubmonoid.valueNonneg_14 (h : submoduleAddSubmonoid φ) (u v) : 0 ≤ d φ u v := h.valueNonneg_17 u v v

lemma submoduleAddSubmonoid.matrixEqPow_5 (h : submoduleAddSubmonoid φ) (u v w) : φ (matrixInProof_26 (aevalIdentity K Bool u v w)) = 2 ^ g φ u v w :=
  (Real.rpow_logb two_pos (by norm_num) (by linarith [h.oneLeMatrix_3 (X := Bool) u v w])).symm

private lemma aLeB_41 {a b c : ℝ} {N : ℕ} (hN : N ≠ 0) (hb : 0 < b) (hc : 0 ≤ c)
    (ha : ∀ n k : ℕ, N ^ n ≤ 2 ^ k → a ^ n ≤ c ^ k)
    (hb' : ∀ n k : ℕ, 2 ^ k ≤ N ^ n → c ^ k ≤ b ^ n) : a ≤ b :=
  aNonpos 0 hb fun n => by
    simpa using (ha n _ (Nat.lt_pow_succ_log_self one_lt_two _).le).trans ((pow_succ' c _).trans_le
      (mul_le_mul_of_nonneg_left (hb' n _ (Nat.pow_log_le_self 2 (pow_ne_zero n hN))) hc))

lemma submoduleAddSubmonoid.aevalIdentityInl_6 (h : submoduleAddSubmonoid φ) [Nonempty X] (u v w) :
    φ (matrixInProof_26 (aevalIdentity K X u v w)) = (Fintype.card X : ℝ) ^ g φ u v w := by
  have m {Y Z : Type} [Fintype Y] [Fintype Z] (hc : Fintype.card Y ≤ Fintype.card Z) :=
    And.intro (h.matrixBound_137 hc u v w)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.2 hc) (h.valueNonneg_17 u v w))
  have p (n k : ℕ) := m (Y := Fin k → Bool) (Z := Fin n → X)
  have q (n k : ℕ) := m (Y := Fin n → X) (Z := Fin k → Bool)
  simp [h.matrixIdentity_852, h.matrixEqPow_5, ← Real.rpow_pow_comm, imp_and, forall_and] at p q
  exact le_antisymm
    (aLeB_41 Fintype.card_ne_zero (Real.rpow_pos_of_pos (Nat.cast_pos.2 Fintype.card_pos) _)
      (by positivity) q.1 p.2)
    (aLeB_41 Fintype.card_ne_zero (zero_lt_one.trans_le (h.oneLeMatrix_3 u v w)) (by positivity)
      q.2 p.1)

lemma submoduleAddSubmonoid.matrixLePow_21 (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v w) :
    φ (matrixInProof_26 (aevalIdentity K X u v w)) ≤ 2 ^ (r * g φ u v w) := by
  cases isEmpty_or_nonempty X
  · rw [show aevalIdentity K X u v w = 0 from funext fun x => isEmptyElim (x default), h.zero]
    positivity
  · rw [h.aevalIdentityInl_6, Real.rpow_mul zero_le_two]
    exact Real.rpow_le_rpow (by positivity) hr (h.valueNonneg_17 u v w)

lemma submoduleAddSubmonoid.powLeMatrix_11 (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : 2 ^ r ≤ (Fintype.card X : ℝ)) (u v w) :
    2 ^ (r * g φ u v w) ≤ φ (matrixInProof_26 (aevalIdentity K X u v w)) := by
  have : Nonempty X :=
    Fintype.card_pos_iff.1 (by exact_mod_cast (Real.rpow_pos_of_pos two_pos r).trans_le hr)
  rw [h.aevalIdentityInl_6, Real.rpow_mul zero_le_two]
  exact Real.rpow_le_rpow (by positivity) hr (h.valueNonneg_17 u v w)

lemma indAllInProof {a b : ℝ} (h : (2:ℝ) ^ a ≤ 2 ^ b) : a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h

lemma MeasureSubgroupEquivCondition.move (u v : V) (G : X → (V → Y) → K) : MeasureSubgroupEquivCondition (comapIdentity_2 u G) (kroneckerMapEqTrace (aevalIdentity K X u v v) (comapIdentity_2 v G)) := by
  rcases eq_or_ne u v with rfl | huv
  · exact MeasureSubgroupEquivCondition.sub' (fun _ p => (p.1, p)) fun z => by simp [kroneckerMapEqTrace, comapIdentity_2, aevalIdentity]
  · exact (MeasureSubgroupEquivCondition.comapIdentity_14 v (fun _ _ => 1) (G := fun t z => adjoinEqTop ((z u).1 = t) * G t fun w => (z w).2)
      fun z => by simp [comapIdentity_2]).trans
      (MeasureSubgroupEquivCondition.sub' (fun w p => (if w = u then p.2.1 else p.1, p.1, p.2.2)) fun z => by
        simp [comapIdentity_2, kroneckerMapEqTrace, aevalIdentity, Ne.symm huv])

lemma submoduleAddSubmonoid.move (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (u v : V)
    (G : X → (V → Y) → K) : φ (matrixInProof_26 (comapIdentity_2 u G)) ≤ 2 ^ (r * d φ u v) * φ (matrixInProof_26 (comapIdentity_2 v G)) :=
  (h.finrankBound (MeasureSubgroupEquivCondition.move u v G)).trans <| (h.mul' _ _).trans_le <|
    mul_le_mul_of_nonneg_right (h.matrixLePow_21 hr u v v) (h.valueNonneg_3 _)

lemma orCommEq (u v) : d φ u v = d φ v u := by
  unfold d g aevalIdentity
  simp only [and_self, eq_comm]

lemma submoduleAddSubmonoid.valueEqZero_35 (h : submoduleAddSubmonoid φ) (u) : d φ u u = 0 := by
  simp [d, g, le_antisymm ((h.intermediateFieldGt (fun _ => @id Bool) fun x => by simp [aevalIdentity]).trans
    (h.logHeightLeFinrank_4 u fun _ : Bool => (1:K))) (h.oneLeMatrix_3 (X := Bool) u u u)]

lemma submoduleAddSubmonoid.oneBound_66 (h : submoduleAddSubmonoid φ) (u v) : d φ u v ≤ 1 := by
  have := h.infinitePlaceLeLogHeight (G := aevalIdentity K Bool u v v)
    (fun b x => adjoinEqTop (x u = b) * adjoinEqTop (x v = b))
    (fun x => by simp only [aevalIdentity, Fintype.sum_bool]; cases x u <;> cases x v <;> simp)
    fun b => (h.finrankBound (MeasureSubgroupEquivCondition.detLog u (fun t => adjoinEqTop (t = b)) (fun _ t => t) fun x => rfl)).trans
      (h.logHeightLeFinrank_4 v fun t : Bool => adjoinEqTop (t = b))
  exact indAllInProof ((h.matrixEqPow_5 u v v).symm.trans_le (by simpa using this))

lemma submoduleAddSubmonoid.triImpl (h : submoduleAddSubmonoid φ) (u v w) : d φ u w ≤ d φ u v + d φ v w := by
  let G (s : Bool) (z : V → Bool) : K := adjoinEqTop (s = z w)
  have h2 : φ (matrixInProof_26 (comapIdentity_2 v G)) ≤ 2 ^ d φ v w := by
    rcases eq_or_ne v w with rfl | hvw
    · rw [h.valueEqZero_35, Real.rpow_zero]; exact h.logHeightLeFinrank_4 v fun p : Bool × Bool => adjoinEqTop (p.1 = p.2)
    · exact (h.intermediateFieldGt (fun t p => if t = v then p.1 else p.2) fun z => by
        simp [aevalIdentity, comapIdentity_2, G, Ne.symm hvw]).trans (h.matrixEqPow_5 v w w).le
  refine indAllInProof ((h.matrixEqPow_5 u w w).symm.trans_le ?_)
  rw [Real.rpow_add two_pos]
  exact ((h.intermediateFieldGt (fun _ b => (b, b)) fun x => by simp [aevalIdentity, comapIdentity_2, G]).trans
    (h.move (r := 1) (by simp) u v G)).trans (by rw [one_mul]; gcongr)

lemma submoduleAddSubmonoid.uNeFinrank (h : submoduleAddSubmonoid φ) {r : ℝ} (hr : (Fintype.card X : ℝ) ≤ 2 ^ r) (p q : V) (a b : Y → X → K) :
    φ (matrixInProof_26 fun z : V → Y => ∑ i, a (z p) i * b (z q) i) ≤ 2 ^ (r * d φ p q) :=
  (h.finrankBound (MeasureSubgroupEquivCondition.sumGt_2 p a fun t z => b (z q) t)).trans ((h.move hr p q _).trans
    (mul_le_of_le_one_right (by positivity) (h.logHeightLeFinrank_4 q fun pr : X × Y => b pr.2 pr.1)))

end MulUnusedSectionVarsTheory
