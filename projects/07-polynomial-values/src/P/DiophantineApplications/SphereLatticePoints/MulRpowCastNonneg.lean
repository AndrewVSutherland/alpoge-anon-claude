module
public import P.DiophantineApplications.SphereLatticePoints.NcardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3

private lemma valueNonneg_342 {d : ℕ} (x : Fin d → ℤ) : 0 ≤ arithmeticInProof_14 x := by
  unfold arithmeticInProof_14 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma addIdentity_1023 {d : ℕ} (p q : Fin d → ℤ) :
    arithmeticInProof_14 (p + q) + arithmeticInProof_14 (p - q) = 2 * arithmeticInProof_14 p + 2 * arithmeticInProof_14 q := by
  simp only [arithmeticInProof_14, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, dotProduct_comm q p]
  ring

private lemma addLeMul_18 {n : ℕ} {p q : Fin 4 → ℤ} (hp : p ∈ piFinsetIcc_2 4 n)
    (hq : q ∈ piFinsetIcc_2 4 n) :
    arithmeticInProof_14 (p + q) ≤ ((4 * n : ℕ) : ℤ) ∧ arithmeticInProof_14 (p - q) ≤ ((4 * n : ℕ) : ℤ) := by
  have hp' := (Finset.mem_filter.mp hp).2
  have hq' := (Finset.mem_filter.mp hq).2
  have h := addIdentity_1023 p q
  have h1 := valueNonneg_342 (p + q)
  have h2 := valueNonneg_342 (p - q)
  push_cast
  constructor <;> linarith

private lemma piFinsetIcc_10 (z : Fin 4 → ℤ) (S : Set (Fin 4 → ℤ)) (hS : ∀ y ∈ S, y ⬝ᵥ (z - y) = 0) :
    S.Finite := by
  refine (Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-arithmeticInProof_14 z) (arithmeticInProof_14 z)).finite_toSet.subset ?_
  intro y hy
  have h0 := hS y hy
  have hzy := valueNonneg_342 (z - y)
  have hle : arithmeticInProof_14 y ≤ arithmeticInProof_14 z := by
    simp only [arithmeticInProof_14, sub_dotProduct, dotProduct_sub, dotProduct_comm z y] at hzy h0 ⊢
    linarith
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, true_implies, Finset.coe_Icc, Set.mem_Icc]
  intro i
  have hi : y i * y i ≤ arithmeticInProof_14 y := by
    unfold arithmeticInProof_14 dotProduct
    exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j)) (Finset.mem_univ i)
  constructor <;> nlinarith

private lemma ncardLePow_7 {α : Type*} {C : ℝ → ℝ} (hP : NcardCondition C) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} {e z : Fin 4 → ℤ} (hB : 1 ≤ B) (he : univGcd e = 1) (heB : arithmeticInProof_14 e ≤ B) (hBBound_8 : arithmeticInProof_14 z ≤ B)
    {A : Set α} (f : α → Fin 4 → ℤ) (hf : Set.InjOn f A)
    (hmapImpl : ∀ u ∈ A, f u ≠ 0 ∧ z - f u ≠ 0 ∧ e ⬝ᵥ f u = 0 ∧ e ⬝ᵥ (z - f u) = 0 ∧ f u ⬝ᵥ (z - f u) = 0 ∧
      arithmeticInProof_14 (univGcd_2 (f u)) ≤ arithmeticInProof_14 e ∧ arithmeticInProof_14 (univGcd_2 (z - f u)) ≤ arithmeticInProof_14 e) :
    (A.ncard : ℝ) ≤ C ε * (B : ℝ) ^ ε := by
  refine le_trans (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn f hmapImpl hf ?_)) (hP ε hε B e z hB he heB hBBound_8)
  exact piFinsetIcc_10 z _ fun y hy => hy.2.2.2.2.1

private lemma powNonneg_13 {C : ℝ → ℝ} (hP : NcardCondition C) (hL : UnivGcdCondition_8) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : Fin 4 → ℤ} (hp : p ∈ piFinsetIcc_2 4 n) :
    0 ≤ C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
  have hp' : arithmeticInProof_14 p = n := (Finset.mem_filter.mp hp).2
  have hNeInProof : p ≠ 0 := by
    rintro rfl
    simp [arithmeticInProof_14] at hp'
    omega
  have h1 := (hL 4 p p).2.2.1 hNeInProof
  have h2 := (hL 4 p p).2.2.2.2.2.2
  refine le_trans (Nat.cast_nonneg _) (hP ε hε (4 * n) (univGcd_2 p) 0 (by omega) h1.2 ?_ ?_)
  · push_cast; linarith
  · simp [arithmeticInProof_14]

private lemma ncardEqZero {α : Type*} {A : Set α} (h : ∀ u ∈ A, False) : A.ncard = 0 := by
  rw [Set.eq_empty_of_forall_notMem h]
  exact Set.ncard_empty α

private lemma valueEqZero_1201 (hL : UnivGcdCondition_8) {x y : Fin 4 → ℤ} (hx : x ≠ 0) (h : x ⬝ᵥ y = 0) :
    univGcd_2 x ⬝ᵥ y = 0 :=
  ((hL 4 x y).2.2.2.2.2.1.mp h).resolve_right hx

private lemma addEqSub_16 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p + q - (p + r) = p - s := by
  funext i
  have := congrFun h i
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  linarith

private lemma subIdentity_187 {p q r s : Fin 4 → ℤ} (h : p + r = q + s) : p - q = s - r := by
  funext i
  have := congrFun h i
  simp only [Pi.sub_apply] at this ⊢
  simp only [Pi.add_apply] at this
  linarith

private lemma addEqSub_17 (p r s : Fin 4 → ℤ) : r + s - (p + r) = -(p - s) := by
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

theorem mulRpowCastNonneg (hS : MatrixCastAddCondition) (hO : ArithmeticCondition_115) (hL : UnivGcdCondition_8) (hQ : ArithmeticCondition_70) : NcardConditionCondition_2 := by
  intro C hP ε hε n a hn
  have hK : C ε * 4 ^ ε * (n : ℝ) ^ ε = C ε * ((4 * n : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    ring
  have hB : 1 ≤ 4 * n := by omega
  rw [hK]
  refine le_trans (le_of_eq (hQ 4 n (fun p q r s => p + r = q + s ∧ UnivGcdCondition_5 (p - q) (p + r) (p - s))
    (fun _ _ _ _ => True) a).2.2) ?_
  refine hS 4 n _ _ a ?_ ?_
  · intro p hp q hq
    by_cases hpq : p - q = 0
    · rw [ncardEqZero fun u hu => hu.2.2.2.1 hpq, Nat.cast_zero]
      exact powNonneg_13 hP hL hε hn hp
    have he := (hL 4 (p - q) 0).2.2.1 hpq
    have heB := le_trans (hL 4 (p - q) 0).2.2.2.2.2.2 (addLeMul_18 hp hq).2
    refine ncardLePow_7 hP hε hB he.2 heB (addLeMul_18 hp hq).1 (fun submoduleInProof_2 => p + submoduleInProof_2.1) ?_ ?_
    · rintro ⟨r, s⟩ h1 ⟨r', s'⟩ h2 heq
      have hr : r = r' := add_left_cancel heq
      subst hr
      have hs : s = s' := add_left_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hs]
    · rintro ⟨r, s⟩ ⟨hr, hs, hsum, -, hy, hw, hl1Impl, hl2Impl⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      rw [addEqSub_16 hsum]
      refine ⟨hy, hw, valueEqZero_1201 hL hpq (by rw [dotProduct_comm]; exact o.1),
        valueEqZero_1201 hL hpq o.2.2, o.2.1, hl1Impl, hl2Impl⟩
  · intro r hr s hs
    by_cases hsr : s - r = 0
    · rw [ncardEqZero fun u hu => hu.2.2.2.1 (by rw [subIdentity_187 hu.2.2.1]; exact hsr),
        Nat.cast_zero]
      exact powNonneg_13 hP hL hε hn hr
    have he := (hL 4 (s - r) 0).2.2.1 hsr
    have heB := le_trans (hL 4 (s - r) 0).2.2.2.2.2.2 (addLeMul_18 hs hr).2
    refine ncardLePow_7 hP hε hB he.2 heB (addLeMul_18 hr hs).1 (fun natDegreeEqEval => natDegreeEqEval.1 + r) ?_ ?_
    · rintro ⟨p, q⟩ h1 ⟨p', q'⟩ h2 heq
      have hp : p = p' := add_right_cancel heq
      subst hp
      have hq : q = q' := add_right_cancel (h1.2.2.1.symm.trans h2.2.2.1)
      rw [hq]
    · rintro ⟨p, q⟩ ⟨hp, hq, hsum, -, hy, hw, hl1Impl, hl2Impl⟩
      dsimp only
      have o := hO 4 n p r q s (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hr).2
        (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hs).2 hsum
      have hd := subIdentity_187 hsum
      rw [hd] at o hl1Impl hl2Impl
      rw [addEqSub_17, dotProduct_neg, dotProduct_neg, (hL 4 (p - s) 0).2.2.2.2.1]
      refine ⟨hy, neg_ne_zero.mpr hw, valueEqZero_1201 hL hsr (by rw [dotProduct_comm]; exact o.1),
        by rw [valueEqZero_1201 hL hsr o.2.2, neg_zero], by rw [o.2.1, neg_zero], hl1Impl, hl2Impl⟩

end Arithmetic.IntegerPointCounting.arithmeticAbelianHeights_3
