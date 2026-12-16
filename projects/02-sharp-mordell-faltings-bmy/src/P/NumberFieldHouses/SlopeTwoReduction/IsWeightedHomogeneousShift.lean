import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse

open scoped BigOperators
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial

namespace ModelAlgIccCondition

section isWeightedHomogeneous_55
variable {σ : Type}

def l1InProof (f : MvPolynomial σ ℤ) : ℤ := ∑ a ∈ f.support, |f.coeff a|

theorem valueNonneg_74 (f : MvPolynomial σ ℤ) : 0 ≤ l1InProof f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem coeffIdentity_7 (f : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)} (hs : f.support ⊆ s) :
    l1InProof f = ∑ a ∈ s, |f.coeff a| :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, abs_zero]

theorem coeffLeB (f : MvPolynomial σ ℤ) (a : σ →₀ ℕ) : |f.coeff a| ≤ l1InProof f := by
  by_cases h : a ∈ f.support
  · exact Finset.single_le_sum (f := fun a => |f.coeff a|) (fun _ _ => abs_nonneg _) h
  · rw [notMem_support_iff.mp h, abs_zero]
    exact valueNonneg_74 f

theorem mvPolynomialEqZero_34 : l1InProof (0 : MvPolynomial σ ℤ) = 0 := by
  simp [l1InProof]

theorem supportBound (f g : MvPolynomial σ ℤ) : l1InProof (f + g) ≤ l1InProof f + l1InProof g := by
  classical
  rw [coeffIdentity_7 (f + g) support_add, coeffIdentity_7 f Finset.subset_union_left,
    coeffIdentity_7 g Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [MvPolynomial.coeff_add]; exact abs_add_le _ _

theorem supportIdentity_4 (f : MvPolynomial σ ℤ) : l1InProof (-f) = l1InProof f := by
  simp [l1InProof, support_neg]

theorem supportBound_8 (f g : MvPolynomial σ ℤ) : l1InProof (f - g) ≤ l1InProof f + l1InProof g := by
  rw [sub_eq_add_neg, ← supportIdentity_4 g]
  exact supportBound f (-g)

theorem mvPolynomialBound_25 (s : σ →₀ ℕ) (c : ℤ) : l1InProof (monomial s c) ≤ |c| := by
  classical
  rw [coeffIdentity_7 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]

theorem mvPolynomialLeOne_12 : l1InProof (1 : MvPolynomial σ ℤ) ≤ 1 := by
  have h := mvPolynomialBound_25 (0 : σ →₀ ℕ) (1 : ℤ)
  rwa [← C_apply, map_one, abs_one] at h

theorem supportBound_2 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    l1InProof (∑ i ∈ s, g i) ≤ ∑ i ∈ s, l1InProof (g i) :=
  Finset.le_sum_of_subadditive l1InProof mvPolynomialEqZero_34.le supportBound s g

theorem mulBoundInProof_41 (f g : MvPolynomial σ ℤ) : l1InProof (f * g) ≤ l1InProof f * l1InProof g := by
  have h : f * g = ∑ x ∈ f.support, ∑ y ∈ g.support, monomial (x + y) (f.coeff x * g.coeff y) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => monomial_mul
  rw [h, l1InProof, l1InProof, Finset.sum_mul]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [show l1InProof g = ∑ y ∈ g.support, |g.coeff y| from rfl, Finset.mul_sum]
  refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  exact (mvPolynomialBound_25 _ _).trans (abs_mul _ _).le

theorem mulBoundInProof_149 {f g : MvPolynomial σ ℤ} {a b : ℤ} (hf : l1InProof f ≤ a) (hg : l1InProof g ≤ b) :
    l1InProof (f * g) ≤ a * b :=
  (mulBoundInProof_41 f g).trans (mul_le_mul hf hg (valueNonneg_74 g) ((valueNonneg_74 f).trans hf))

theorem powBoundInProof_294 (f : MvPolynomial σ ℤ) (n : ℕ) : l1InProof (f ^ n) ≤ l1InProof f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact mvPolynomialLeOne_12
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_41 _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_74 f))

theorem powBoundInProof_630 {f : MvPolynomial σ ℤ} {a : ℤ} (hf : l1InProof f ≤ a) (n : ℕ) :
    l1InProof (f ^ n) ≤ a ^ n :=
  (powBoundInProof_294 f n).trans (pow_le_pow_left₀ (valueNonneg_74 f) hf n)

theorem prodBound_4 {ι : Type} (s : Finset ι) (g : ι → MvPolynomial σ ℤ) :
    l1InProof (∏ i ∈ s, g i) ≤ ∏ i ∈ s, l1InProof (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact mvPolynomialLeOne_12
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mulBoundInProof_149 le_rfl ih

theorem totalDegreeLeAdd_11 {f g : MvPolynomial σ ℤ} {a b : ℕ} (hf : f.totalDegree ≤ a) (hg : g.totalDegree ≤ b) :
    (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add hf hg)

theorem totalDegreeLeMul_3 {f : MvPolynomial σ ℤ} {a : ℕ} (hf : f.totalDegree ≤ a) (n : ℕ) :
    (f ^ n).totalDegree ≤ n * a :=
  (totalDegree_pow f n).trans (Nat.mul_le_mul_left n hf)

theorem powBoundInProof_84 {n k : ℕ} (h : 2 * n ≤ k) : (3 : ℤ) ^ n ≤ 2 ^ k := by
  have h1 : (3 : ℤ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 : (4 : ℤ) ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
  have h3 : (2 : ℤ) ^ (2 * n) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
  linarith

theorem powBoundInProof_785 {n k : ℕ} (h : 2 * n + 2 ≤ k) : (3 : ℤ) ^ n + 1 ≤ 2 ^ k := by
  have h1 := powBoundInProof_84 (n := n + 1) (k := k) (by omega)
  have h2 : (3 : ℤ) ^ (n + 1) = 3 ^ n * 3 := pow_succ 3 n
  have h3 : (1 : ℤ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  linarith

end isWeightedHomogeneous_55

section RedData
variable {r : ℕ}

theorem mvPolynomialBound_28 (l : IhCases r) : (X l : MvPolynomial (IhCases r) ℤ).totalDegree ≤ 1 ∧
    l1InProof (X l : MvPolynomial (IhCases r) ℤ) ≤ 1 ∧
    (X l : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBound r) (expBound r l) := by
  refine ⟨(totalDegree_X l).le, ?_, isWeightedHomogeneous_X (R := ℤ) (expBound r) l⟩
  have h := mvPolynomialBound_25 (Finsupp.single l 1) (1 : ℤ)
  rw [abs_one] at h
  exact h

private theorem finCasesExacts_4 {α : Type} (Q : α → Prop) {a b c : α} (ha : Q a) (hb : Q b) (hc : Q c) (j : Fin 3) :
    Q (![a, b, c] j) := by
  fin_cases j
  exacts [ha, hb, hc]

theorem computableGtBound_11 (f : FrameTopSideSideData r) : f.computableGt.totalDegree ≤ 1 ∧ l1InProof f.computableGt ≤ 2 ∧
    f.computableGt.IsWeightedHomogeneous (expBound r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvPolynomialBound_28 (r := r) (.inl 0)
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := mvPolynomialBound_28 (r := r) (.inl 1)
  have hInlEqA3 : (X (.inl 0) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBound r) 1 := a3
  have hInlIdentity_14 : (X (.inl 1) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBound r) 1 := b3Impl
  exact finCasesExacts_4 (fun g => g.totalDegree ≤ 1 ∧ l1InProof g ≤ 2 ∧ g.IsWeightedHomogeneous (expBound r) 1)
    ⟨a1, by linarith, hInlEqA3⟩ ⟨b1Impl, by linarith, hInlIdentity_14⟩
    ⟨(totalDegree_add _ _).trans (max_le a1 b1Impl), (supportBound _ _).trans (by linarith), hInlEqA3.add hInlIdentity_14⟩ f.fieldIdentity

theorem totalDegreeLeIsWeightedHomogeneous_3 (f : FrameTopSideSideData r) : f.snd.totalDegree ≤ 1 ∧ l1InProof f.snd ≤ 1 ∧
    f.snd.IsWeightedHomogeneous (expBound r) 1 := by
  obtain ⟨a1, a2, a3⟩ := mvPolynomialBound_28 (r := r) (.inl 0)
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := mvPolynomialBound_28 (r := r) (.inl 1)
  have hInlEqA3 : (X (.inl 0) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBound r) 1 := a3
  have hInlIdentity_14 : (X (.inl 1) : MvPolynomial (IhCases r) ℤ).IsWeightedHomogeneous (expBound r) 1 := b3Impl
  exact finCasesExacts_4 (fun g => g.totalDegree ≤ 1 ∧ l1InProof g ≤ 1 ∧ g.IsWeightedHomogeneous (expBound r) 1)
    ⟨b1Impl, b2Impl, hInlIdentity_14⟩ ⟨a1, a2, hInlEqA3⟩ ⟨a1, a2, hInlEqA3⟩ f.fieldIdentity

theorem sizeZModBound (f : FrameTopSideSideData r) (i : Fin 5) : (f.sizeZMod i).totalDegree ≤ 1 ∧ l1InProof (f.sizeZMod i) ≤ 1 ∧
    (f.sizeZMod i).IsWeightedHomogeneous (expBound r) (f.expBound i) :=
  mvPolynomialBound_28 (.inr (f, i))

theorem expBoundIdentity_6 (f : FrameTopSideSideData r) : f.expBound 3 = 7 := by
  cases f <;> rfl

theorem expBoundIdentity_7 (f : FrameTopSideSideData r) : f.expBound 4 = 7 := by
  cases f <;> rfl

theorem totalDegreeLeIsWeightedHomogeneous (f : FrameTopSideSideData r) : f.mvPolynomialIdentity.totalDegree ≤ 1 ∧ l1InProof f.mvPolynomialIdentity ≤ 1 ∧
    f.mvPolynomialIdentity.IsWeightedHomogeneous (expBound r) (if f.shift then 7 else 0) := by
  unfold FrameTopSideSideData.mvPolynomialIdentity
  split_ifs
  · have h := sizeZModBound f 3
    rw [expBoundIdentity_6] at h
    exact h
  · exact ⟨by simp, mvPolynomialLeOne_12, isWeightedHomogeneous_one ℤ _⟩

theorem topBound_12 (f : FrameTopSideSideData r) : f.top.totalDegree ≤ 2 ∧ l1InProof f.top ≤ 3 ∧
    f.top.IsWeightedHomogeneous (expBound r) (if f.shift then 8 else 1) := by
  obtain ⟨a1, a2, a3⟩ := computableGtBound_11 f
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := totalDegreeLeIsWeightedHomogeneous_3 f
  unfold FrameTopSideSideData.top
  split_ifs
  · obtain ⟨c1, c2, c3Impl⟩ := sizeZModBound f 3
    obtain ⟨d1, d2, d3⟩ := sizeZModBound f 4
    rw [expBoundIdentity_6] at c3Impl
    rw [expBoundIdentity_7] at d3
    refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), ?_, (c3Impl.mul a3).sub (d3.mul b3Impl)⟩
    · exact totalDegreeLeAdd_11 c1 a1
    · exact totalDegreeLeAdd_11 d1 b1Impl
    · have h1 := mulBoundInProof_149 c2 a2
      have h2 := mulBoundInProof_149 d2 b2Impl
      exact (supportBound_8 _ _).trans (by linarith)
  · exact ⟨a1.trans (by norm_num), a2.trans (by norm_num), a3⟩

theorem totalDegreeLeIsWeightedHomogeneous_2 (f : FrameTopSideSideData r) (s : Fin 6) : (f.natDegreeIdentity s).totalDegree ≤ 2 ∧ l1InProof (f.natDegreeIdentity s) ≤ 3 ∧
    (f.natDegreeIdentity s).IsWeightedHomogeneous (expBound r) (f.inlInProof_13 s) := by
  have valuationSubringInProof_3 : ∀ {g : MvPolynomial (IhCases r) ℤ} {m a : ℕ} {b : ℤ}, a ≤ 2 → b ≤ 3 →
      g.totalDegree ≤ a ∧ l1InProof g ≤ b ∧ g.IsWeightedHomogeneous (expBound r) m →
      g.totalDegree ≤ 2 ∧ l1InProof g ≤ 3 ∧ g.IsWeightedHomogeneous (expBound r) m :=
    fun ha hb h => ⟨h.1.trans ha, h.2.1.trans hb, h.2.2⟩
  fin_cases s
  exacts [valuationSubringInProof_3 (by norm_num) (by norm_num) (computableGtBound_11 f), valuationSubringInProof_3 (by norm_num) (by norm_num) (totalDegreeLeIsWeightedHomogeneous_3 f),
    valuationSubringInProof_3 (by norm_num) (by norm_num) (topBound_12 f), valuationSubringInProof_3 (by norm_num) (by norm_num) (sizeZModBound f 0),
    valuationSubringInProof_3 (by norm_num) (by norm_num) (sizeZModBound f 1), valuationSubringInProof_3 (by norm_num) (by norm_num) (sizeZModBound f 2)]

theorem oneLePow_19 (f : FrameTopSideSideData r) : 1 ≤ f.e ∧ f.e ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, e', _⟩ | _
  · have := e'.isLt
    show 1 ≤ (e' : ℕ) + 1 ∧ (e' : ℕ) + 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show 1 ≤ 1 ∧ 1 ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem powBoundInProof_543 (f : FrameTopSideSideData r) : f.k ≤ (r + 1) ^ 3 := by
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with ⟨_, _, _, k'⟩ | _
  · have := k'.isLt
    show (k' : ℕ) ≤ (r + 1) ^ 3
    rw [hM]
    omega
  · show r ≤ (r + 1) ^ 3
    rw [hM]
    omega

theorem expBoundPos_2 (f : FrameTopSideSideData r) (i : Fin 5) : 0 < f.expBound i ∧ f.expBound i ≤ 41 * (r + 1) ^ 3 := by
  have he := oneLePow_19 f
  have hk := powBoundInProof_543 f
  have hM : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
  rcases f with x | x <;> fin_cases i <;> simp [FrameTopSideSideData.expBound] at he hk ⊢ <;> omega

theorem inlLePow (f : FrameTopSideSideData r) (s : Fin 6) : f.inlInProof_13 s ≤ 41 * (r + 1) ^ 3 := by
  have h0 := expBoundPos_2 f 0
  have h1 := expBoundPos_2 f 1
  have h2 := expBoundPos_2 f 2
  have hM : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos r)
  fin_cases s <;> simp [FrameTopSideSideData.inlInProof_13] <;> (try split_ifs) <;> omega

theorem expBoundIdentity_3 (f : FrameTopSideSideData r) :
    f.k * f.expBound 0 + f.e * (f.expBound 1 + ((if f.shift then 7 else 0) + 1)) =
      f.e * (f.expBound 2 + if f.shift then 8 else 1) := by
  rcases f with ⟨_, sh, _, _⟩ | _
  · cases sh <;> simp [FrameTopSideSideData.expBound, FrameTopSideSideData.e, FrameTopSideSideData.k, FrameTopSideSideData.shift] <;> ring
  · simp [FrameTopSideSideData.expBound, FrameTopSideSideData.e, FrameTopSideSideData.k, FrameTopSideSideData.shift]

theorem leadIsWeightedHomogeneous (f : FrameTopSideSideData r) : f.lead.IsWeightedHomogeneous (expBound r) f.shiftExpBound := by
  obtain ⟨_, _, wittVector⟩ := totalDegreeLeIsWeightedHomogeneous f
  obtain ⟨_, _, toNNRealSubmodule⟩ := sizeZModBound f 2
  obtain ⟨_, _, t3Impl⟩ := topBound_12 f
  have h := ((wittVector.pow 2).mul (toNNRealSubmodule.pow f.e)).mul (t3Impl.pow (f.e - 1))
  have hfw : f.inlInProof_13 2 = if f.shift then 8 else 1 := rfl
  have hw : 2 • (if f.shift then 7 else 0) + f.e • f.expBound 2 + (f.e - 1) • (if f.shift then 8 else 1) =
      f.shiftExpBound := by
    unfold FrameTopSideSideData.shiftExpBound
    rw [hfw]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  rw [hw] at h
  exact h

end RedData

end ModelAlgIccCondition

end Arithmetic.Flat.SlopeTwoReduction
