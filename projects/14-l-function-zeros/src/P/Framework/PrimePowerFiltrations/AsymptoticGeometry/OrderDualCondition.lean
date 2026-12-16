module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
open RadialMetricAction IsCompleteCAT0
section Space
variable {X : Type} [MetricSpace X] [IsCompleteCAT0 X]
theorem projMemL {D L : Set X} (hC : IsClosedConvexNonempty (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  set q := proj (closure D) u
  have hq := projLeDist hC u
  rw [← hL.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hn : {z | dist u z ^ 2 < dist u q ^ 2 + ε ^ 2} ∈ 𝓝 q :=
    (isOpen_lt ((continuous_const.dist continuous_id).pow 2) continuous_const).mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2))
  obtain ⟨y, hy, hyDImpl⟩ := mem_closure_iff_nhds.1 hq.1 _ hn
  obtain ⟨y', hCastAdd_5, hLam_20, hle⟩ := h y hyDImpl
  refine ⟨y', hLam_20, lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  have hy2 : dist u y ^ 2 < dist u q ^ 2 + ε ^ 2 := hy
  linarith [hq.2 y' (subset_closure hCastAdd_5), pow_le_pow_left₀ dist_nonneg hle 2]
end Space
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]
theorem distEqProj {K : Set X} (h : IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = radius z ^ 2 - radius (proj K z) ^ 2 := by
  linarith [integrableOnEqIoi z (proj K z), (projIdentity_6 h hs z).1]
theorem foldrMemK {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a t ih => exact hb a (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))
private theorem foldrEqMatrix_2 {K : Set X} (h : SmulBoxMatrixInfixlData K) {z : X} (hz : z ∈ K) :
    ∀ {l : List X}, (∀ x ∈ l, x ∈ K) → conePairing z (l.foldr (· ⊞₂ ·) 0) = (l.map (conePairing z)).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ht : ∀ x ∈ t, x ∈ K := fun x hx => hl x (by simp [hx])
    rw [List.foldr_cons, h.add _ (hl a (by simp)) _ (foldrMemK h.zero h.box ht) _ hz,
      foldrEqMatrix_2 h hz ht, List.map_cons, List.sum_cons]
theorem foldrIdentity {K : Set X} (h : SmulBoxMatrixInfixlData K) {l l' : List X} (e : l.Perm l')
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  have hl' : ∀ x ∈ l', x ∈ K := fun x hx => hl x (e.mem_iff.2 hx)
  set a := l.foldr (· ⊞₂ ·) 0; set b := l'.foldr (· ⊞₂ ·) 0
  have hs : ∀ z ∈ K, conePairing z a = conePairing z b := fun z hz => by
    rw [foldrEqMatrix_2 h hz hl, foldrEqMatrix_2 h hz hl', (e.map _).sum_eq]
  have ha := hs a (foldrMemK h.zero h.box hl); have hb := hs b (foldrMemK h.zero h.box hl')
  simp only [conePairing, dist_self, dist_comm b a] at ha hb
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
def OrderDualCondition (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, IsClosedConvexNonempty K ∧
  (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧ (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p
variable {x : ℕ → X} {p : X} {r : ℝ}
theorem OrderDualCondition.filterLeDist (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, hp⟩ := h i i
  have h' := hp ▸ distEqProj hK hs (x i)
  nlinarith [hr i, sq_nonneg (radius p), dist_nonneg (x := x i) (y := p), valueNonneg (x i)]
theorem OrderDualCondition.eNNRealLeBall (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (n : ℕ) :
    dist (distLimUnder x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine distLePow_9 n (fun i _ => h.filterLeDist hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hmem, hp⟩ := h (i + 1) (i + 1)
  have h' := hp ▸ (projLeDist hK (x (i + 1))).2 _
    (kMembership_4 (n := i) hK.convex fun j hj => hmem j (by omega) (by omega))
  simp only [dist_comm] at h' ⊢
  linarith
variable [Nonempty X]
private abbrev rangeMatrixIdentity (N : ℕ) (y : ℕ → X) : X :=
  distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) y
private theorem OrderDualCondition.matrixIdentity_156 (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N)
    (finsuppStrictBound : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ))
    (w1Impl : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1) :
    conePairing (x i) (rangeMatrixIdentity N x) ≤ conePairing p (rangeMatrixIdentity N x) + r ^ 2 / (N + 1) := by
  obtain ⟨K, hK, hs, hmem, e⟩ := h N i
  have hy := kMembership_3 _ _ (Function.update x i p) finsuppStrictBound w1Impl hK fun j hj => by
    by_cases hji : j = i
    · subst hji; simpa [← e] using projMembership hK (x j)
    · simpa [hji] using hmem j (by simp at hj; omega) hji
  have hd := distBound_58 _ _ x finsuppStrictBound w1Impl (Function.update x i p)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp; omega),
    Function.update_self] at hd
  have hpi := e ▸ (projIdentity_6 hK hs (x i)).2 _ hy
  have hm := mul_le_mul (h.filterLeDist hr i) (hd.trans (mul_le_mul_of_nonneg_left (h.filterLeDist hr i)
    (by positivity))) dist_nonneg ((valueNonneg _).trans (hr 0))
  have : r * (1 / (N + 1) * r) = r ^ 2 / (N + 1) := by ring
  linarith [matrixLeDist_3 (x i) p (rangeMatrixIdentity N x) (rangeMatrixIdentity N (Function.update x i p))]
theorem OrderDualCondition.distLePow_31 (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) (N : ℕ) :
    dist (distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤
      2 * r ^ 2 / (N + 1) := by
  have finsuppStrictBound : ∀ j ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have w1Impl : ∑ _j ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  obtain ⟨lo, hb⟩ := sumEqPow _ _ x finsuppStrictBound w1Impl
  set β := distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have avg : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w1Impl, one_mul]
  have up : radius β ^ 2 ≤ conePairing p β + r ^ 2 / (N + 1) := hb ▸ avg (conePairing p β + _) ▸ Finset.sum_le_sum
    fun i hi => mul_le_mul_of_nonneg_left (h.matrixIdentity_156 hr N (by simp at hi; omega) finsuppStrictBound w1Impl) (finsuppStrictBound i hi)
  have down : radius p ^ 2 ≤ conePairing β p := le_trans (le_of_eq (avg (radius p ^ 2) ▸ Finset.sum_congr rfl
    fun i _ => by obtain ⟨K, hK, hs, -, e⟩ := h N i; rw [← e, (projIdentity_6 hK hs (x i)).1])) (lo p)
  have hr2Impl : 0 ≤ r ^ 2 / (N + 1) := by positivity
  rw [integrableOnEqIoi, matrixIdentity p β] at *
  linarith [show 2 * r ^ 2 / (N + 1) = 2 * (r ^ 2 / (N + 1)) by ring]
theorem OrderDualCondition.tendstoGtRange (h : OrderDualCondition x p) (hr : ∀ i, radius (x i) ≤ r) :
    Tendsto (fun N : ℕ => distBoundInter (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop
      (𝓝 p) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun N => Real.le_sqrt_of_sq_le (h.distLePow_31 hr N)) ?_)
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
  simpa [div_eq_mul_inv] using this
end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
