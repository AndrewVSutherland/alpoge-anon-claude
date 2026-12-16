module
public import Q.WittVectorsAndTensors.FilteredWittVectors.AddGeMul

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial Finset
open scoped Polynomial ENNReal
namespace ProdUnivEqProdRangeAddOneNeZeroTheory

theorem rangeBound_24 (m : ℕ) :
    (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2
      ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ _ (m + 1)]
    have key : (m + 1) * (2 * m + 4) ^ 2 ≤ (m + 2) * (2 * m + 3) ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_right ((2 * m + 4) ^ 2) ih,
      Nat.mul_le_mul_left (4 * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2) key]

theorem rangeBound_55 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range (m + 1), (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1) := by
  have h4 : (4 : ℕ) ^ h = (2 ^ h) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1
    ((rangeBound_24 m).trans ?_)
  calc 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2
      ≤ 4 * 4 ^ h * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = (2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by rw [h4]; ring

theorem rangeBound_43 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range m, (2 * j + 1) := by
  cases m with
  | zero => have := Nat.one_le_two_pow (n := h); simp; omega
  | succ k => exact rangeBound_55 (by omega)

theorem shiftEqAlgebraMap_2 (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 4) = (m + 1) * ∏ j ∈ range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, prod_range_succ, ih]; ring

theorem prodBound_12 {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ) (hB : ∀ j ∈ s, 0 < B j)
    (F F' : ι → ℝ≥0∞) (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) : ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h0 : ((∏ j ∈ s, B j : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j hj => (hB j hj).ne')
  rw [← ENNReal.mul_le_mul_iff_right h0 (ENNReal.natCast_ne_top _)]
  calc ((∏ j ∈ s, B j : ℕ) : ℝ≥0∞) * ∏ j ∈ s, F' j = ∏ j ∈ s, ((B j : ℝ≥0∞) * F' j) := by
        push_cast; rw [prod_mul_distrib]
    _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := prod_le_prod₀ (fun _ _ => zero_le) h
    _ = ((∏ j ∈ s, A j : ℕ) : ℝ≥0∞) * ∏ j ∈ s, F j := by push_cast; rw [prod_mul_distrib]
    _ ≤ ((c * ∏ j ∈ s, B j : ℕ) : ℝ≥0∞) * ∏ j ∈ s, F j := by gcongr
    _ = ((∏ j ∈ s, B j : ℕ) : ℝ≥0∞) * (c * ∏ j ∈ s, F j) := by push_cast; ring

theorem zLtOne {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc
  have h1 := one_le_pow₀ (not_lt.1 hc) (n := 2 * T)
  rw [hz] at h1
  exact absurd h1 (not_le.2 (ENNReal.inv_lt_one.2 (by norm_num)))

theorem matrixIdentity_3 {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ} (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have h := powBoundInProof_158 hx (Nat.mul_pos hc he) (Nat.mul_le_mul_right e hcd)
  have he0 : (e : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  rw [← ENNReal.mul_le_mul_iff_right he0 (ENNReal.natCast_ne_top _)]
  push_cast at h
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h

theorem depInProof_22 {n m : ℕ} (w : V n → ℕ) (a b : ProjectiveVarietiesCondition n m) :
    ProjectiveVarietiesCondition.wt w (a + b) = ProjectiveVarietiesCondition.wt w a + ProjectiveVarietiesCondition.wt w b := by
  simp only [ProjectiveVarietiesCondition.wt, Pi.add_apply, add_mul, sum_add_distrib]

theorem powLeProd_3 {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1) (w D : V n → ℕ) (K : ℕ) (A : ProjectiveVarietiesCondition n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ a.wt D) (hc : c * x ^ K ≤ 1) :
    c * eNNRealLeMetric (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  have h2 : ∑' a : ProjectiveVarietiesCondition n m, x ^ a.wt (fun v => 2 * w v - D v)
      = ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
    refine Eq.trans ?_ (prodIdentityIfTrue (m := m) x (fun v => 2 * w v - D v))
    unfold eNNRealLeMetric; simp
  rw [← h2, eNNRealLeMetric, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with ha
  · have hs : a.wt D + a.wt (fun v => 2 * w v - D v) = 2 * a.wt w := by
      simp only [ProjectiveVarietiesCondition.wt, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← mul_add, Nat.add_sub_cancel' (hD _)]; ring
    calc c * (x ^ 2) ^ a.wt w = c * x ^ a.wt D * x ^ a.wt (fun v => 2 * w v - D v) := by
          rw [← pow_mul, ← hs, pow_add, mul_assoc]
      _ ≤ c * x ^ K * x ^ a.wt (fun v => 2 * w v - D v) := by
          gcongr c * ?_ * _
          exact pow_le_pow_of_le_one zero_le hx (hA a ha)
      _ ≤ 1 * x ^ a.wt (fun v => 2 * w v - D v) := by gcongr
      _ = _ := one_mul _
  · simp

theorem powEqOne_26 {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem powMul {n m : ℕ} (z : ℝ≥0∞) (w : V n → ℕ) :
    eNNRealLeMetric (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [prodIdentityIfTrue]; simp only [← pow_mul]

private theorem prod_pair {n m : ℕ} (f : Fin n → ℕ → ℕ) :
    ∏ v : Fin n × Fin (m + 1), f v.1 v.2.val = ∏ i, ∏ j ∈ range (m + 1), f i j := by
  rw [Fintype.prod_prod_type]
  exact prod_congr rfl fun i _ => Fin.prod_univ_eq_prod_range (f i) (m + 1)

private theorem subEq (k q : ℕ) (hk : k ≠ 0) : 2 * (k * q) - q = (2 * k - 1) * q := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [show 2 * k'.succ - 1 = 2 * k' + 1 by omega]
  have : 2 * (k'.succ * q) = (2 * k' + 1) * q + q := by rw [Nat.succ_eq_add_one]; ring
  omega

end ProdUnivEqProdRangeAddOneNeZeroTheory

open ProdUnivEqProdRangeAddOneNeZeroTheory in
theorem matrixIdentity_88 {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_10 p) (fun a => 2 * u * T < a.wt (wittVector_8 p i)) ≤
      2 * 2 ^ h * eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) := by
  have hz1Impl := zLtOne hz
  have hD : ∀ v, wittVector_8 p i v ≤ 2 * wittVector_10 p v := by
    intro v; unfold wittVector_8 wittVector_10; split_ifs
    · have := Nat.le_mul_of_pos_left (p ^ v.2) (show 0 < v.2 + 1 by omega); omega
    · exact Nat.zero_le _
  refine (powLeProd_3 hz1Impl.le (wittVector_10 p) (wittVector_8 p i) (2 * u * T) _ hD (fun a ha => ha.le)
    (powEqOne_26 hz u).le).trans ?_
  rw [powMul]
  have key := prodBound_12 univ
    (fun v : Fin n × Fin (m + 1) => if v.1 = i then 2 * v.2.val + 2 else 1)
    (fun v => if v.1 = i then 2 * v.2.val + 1 else 1) (2 * 2 ^ h)
    (fun _ _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val) - wittVector_8 p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key ⊢; exact key
  · intro v _
    try dsimp only
    by_cases hvImpl : v.1 = i
    · rw [if_pos hvImpl, if_pos hvImpl]
      have hw : wittVector_8 p i (v.1, v.2.val) = p ^ v.2.val := by simp [wittVector_8, hvImpl]
      have e1 : 2 * wittVector_10 p (v.1, v.2.val) - wittVector_8 p i (v.1, v.2.val)
          = (2 * v.2.val + 1) * p ^ v.2.val := by
        rw [hw]; simp only [wittVector_10]
        have : 2 * ((v.2.val + 1) * p ^ v.2.val)
            = (2 * v.2.val + 1) * p ^ v.2.val + p ^ v.2.val := by ring
        omega
      have e2 : 2 * wittVector_10 p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by
        simp only [wittVector_10]; ring
      rw [e1, e2]
      exact matrixIdentity_3 hz1Impl (pow_pos hp _) (by omega) (by omega)
    · rw [if_neg hvImpl, if_neg hvImpl]
      have hw : wittVector_8 p i (v.1, v.2.val) = 0 := by simp [wittVector_8, hvImpl]
      rw [hw, Nat.sub_zero]
  · rw [prod_pair (fun a j => if a = i then 2 * j + 2 else 1),
      prod_pair (fun a j => if a = i then 2 * j + 1 else 1)]
    try dsimp only
    rw [prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simpa using rangeBound_55 hh

open ProdUnivEqProdRangeAddOneNeZeroTheory in
theorem wittVector_35 {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyImpl p i0)) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n
        * eNNRealLeMetric (n := n) (m := m) (z ^ 2) (wittVector_10 p) (fun _ => True) := by
  have hz1Impl := zLtOne hz
  obtain ⟨s, hs⟩ : ∃ s : ProjectiveVarietiesCondition n m, ∀ v, s v = if v.2.val = 0 then l * T else 0 :=
    ⟨_, fun _ => rfl⟩
  have hws : ProjectiveVarietiesCondition.wt (wittVector_18 p) s = n * (l * T) := by
    simp [ProjectiveVarietiesCondition.wt, hs, Fintype.sum_prod_type, Fin.sum_univ_succ, wittVector_18] <;> ring
  have hwy : ProjectiveVarietiesCondition.wt (wyImpl p i0) s = 0 := by
    refine sum_eq_zero fun v _ => ?_
    rw [hs]; split_ifs with h0
    · simp [wyImpl, h0]
    · simp
  have hshift : 2 ^ (l * n) * eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyImpl p i0))
      = eNNRealLeMetric (m := m) (z ^ 2) (wittVector_18 p) (fun a => 2 * u * T < a.wt (wyImpl p i0)) := by
    unfold eNNRealLeMetric
    rw [← ENNReal.tsum_mul_left]
    refine ((add_right_injective s).tsum_eq ?_).symm.trans (tsum_congr fun b => ?_)
    · intro a ha
      rw [Function.mem_support] at ha
      have hA : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (wyImpl p i0) := by
        by_contra hn; exact ha (by rw [if_neg hn, mul_zero])
      refine ⟨a - s, funext fun v => ?_⟩
      show s v + (a v - s v) = a v
      rw [hs]
      split_ifs with h0
      · have hvImpl : v = (v.1, 0) := Prod.ext rfl (Fin.ext h0)
        have := hA.1 v.1
        rw [← hvImpl] at this; omega
      · omega
    · have hA : ((∀ i, l * T ≤ (s + b) (i, 0)) ∧ 2 * u * T < (s + b).wt (wyImpl p i0))
          ↔ 2 * u * T < b.wt (wyImpl p i0) := by
        rw [depInProof_22, hwy, zero_add]; simp [hs]
      try dsimp only
      by_cases hb : 2 * u * T < b.wt (wyImpl p i0)
      · rw [if_pos (hA.2 hb), if_pos hb, depInProof_22, hws, pow_add, ← mul_assoc,
          ← pow_mul z 2 (n * (l * T)), show 2 * (n * (l * T)) = 2 * (l * n) * T by ring,
          powEqOne_26 hz, one_mul]
      · rw [if_neg (fun h => hb (hA.1 h)), if_neg hb, mul_zero]
  have hD : ∀ v, wyImpl p i0 v ≤ 2 * wittVector_18 p v := by
    intro v; unfold wyImpl wittVector_18; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have := Nat.le_mul_of_pos_left (p ^ v.2) (Nat.pos_of_ne_zero h1.2); omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  rw [mul_assoc, hshift]
  refine (powLeProd_3 hz1Impl.le (wittVector_18 p) (wyImpl p i0) (2 * u * T) _ hD (fun a ha => ha.le)
    (powEqOne_26 hz u).le).trans ?_
  rw [powMul]
  have key := prodBound_12 univ
    (fun v : Fin n × Fin (m + 1) => if v.2.val = 0 then 1 else 2 * v.2.val + 2)
    (fun v => if v.2.val = 0 then 1 else if v.1 = i0 then 2 * v.2.val - 1 else 2 * v.2.val)
    (2 * 2 ^ h * (m + 1) ^ n)
    (fun _ _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * wittVector_10 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * wittVector_18 p (v.1, v.2.val) - wyImpl p i0 (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key ⊢; exact key
  · intro v _
    try dsimp only
    have e2 : 2 * wittVector_10 p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by
      simp only [wittVector_10]; ring
    by_cases hk : v.2.val = 0
    · rw [if_pos hk, if_pos hk]
      have h1 : 2 * wittVector_18 p (v.1, v.2.val) - wyImpl p i0 (v.1, v.2.val) = 2 := by
        simp [wittVector_18, wyImpl, hk]
      rw [h1, e2, hk]; simp
    · rw [if_neg hk, if_neg hk]
      have h1 : wittVector_18 p (v.1, v.2.val) = v.2.val * p ^ v.2.val := by simp [wittVector_18, hk]
      by_cases hvImpl : v.1 = i0
      · rw [if_pos hvImpl]
        have h2 : wyImpl p i0 (v.1, v.2.val) = p ^ v.2.val := by simp [wyImpl, hvImpl, hk]
        rw [h1, h2, subEq _ _ hk, e2]
        exact matrixIdentity_3 hz1Impl (pow_pos hp _) (by omega) (by omega)
      · rw [if_neg hvImpl]
        have h2 : wyImpl p i0 (v.1, v.2.val) = 0 := by simp [wyImpl, hvImpl]
        rw [h1, h2, Nat.sub_zero, e2, ← mul_assoc]
        exact matrixIdentity_3 hz1Impl (pow_pos hp _) (by omega) (by omega)
  · rw [prod_pair (fun _ j => if j = 0 then 1 else 2 * j + 2),
      prod_pair (fun a j => if j = 0 then 1 else if a = i0 then 2 * j - 1 else 2 * j)]
    try dsimp only
    set P := ∏ j ∈ range m, (2 * j + 2)
    set Q := ∏ j ∈ range m, (2 * j + 1)
    have hA : ∏ j ∈ range (m + 1), (if j = 0 then 1 else 2 * j + 2) = (m + 1) * P := by
      rw [prod_range_succ', if_pos (rfl : (0 : ℕ) = 0), mul_one, ← shiftEqAlgebraMap_2]
      exact prod_congr rfl fun j _ => by rw [if_neg (by omega)]; ring
    have hB : ∀ a : Fin n, ∏ j ∈ range (m + 1),
        (if j = 0 then 1 else if a = i0 then 2 * j - 1 else 2 * j)
          = if a = i0 then Q else P := by
      intro a
      rw [prod_range_succ', if_pos (rfl : (0 : ℕ) = 0), mul_one]
      by_cases ha : a = i0
      · rw [if_pos ha]
        refine prod_congr rfl fun j _ => ?_
        simp only [Nat.add_one_ne_zero, if_false, if_pos ha]
        omega
      · rw [if_neg ha]
        refine prod_congr rfl fun j _ => ?_
        simp only [Nat.add_one_ne_zero, if_false, if_neg ha]
        ring
    rw [prod_congr rfl fun a _ => hA, prod_congr rfl fun a _ => hB a]
    have hC : ∏ a : Fin n, (if a = i0 then 2 * 2 ^ h else 1) = 2 * 2 ^ h := by simp
    calc ∏ _a : Fin n, (m + 1) * P
        ≤ ∏ a : Fin n, ((m + 1) * ((if a = i0 then 2 * 2 ^ h else 1)
            * if a = i0 then Q else P)) := by
          refine prod_le_prod fun a _ => Nat.mul_le_mul_left _ ?_
          split_ifs
          · exact rangeBound_43 hh
          · simp
      _ = 2 * 2 ^ h * (m + 1) ^ n * ∏ a : Fin n, (if a = i0 then Q else P) := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, hC]
          ring
end WittVectorDegrees
