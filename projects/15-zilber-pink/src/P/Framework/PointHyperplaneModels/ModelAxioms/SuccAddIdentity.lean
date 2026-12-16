module

public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.Action

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X Y : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MetricSpace Y] [RadialMetricAction Y]
  [IsCompleteCAT0 Y]
def IsometryEquivCondition (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧
    ∀ n, f (x n) = x (Equiv.swap i j n)
def trdegEqCardinal (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (distLimUnder x)
def succAddIdentity (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => succAddIdentity x n ⊞₂ x n
theorem succAddIdentityEq (x : ℕ → X) (n : ℕ) : succAddIdentity x n = succBoxMem x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ⊞₂ x n) ih
theorem addIdentity_294 (x : ℕ → X) (n : ℕ) :
    succAddIdentity x (n + 1) = ((n : ℝ≥0) + 1) • distLimUnder x n := by
  rw [succAddIdentityEq, addIdentity_52, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem rangeLeMatrix_3 (x : ℕ → X) (n : ℕ) (ξ : X) :
    ∑ i ∈ Finset.range n, conePairing (x i) ξ ≤ conePairing (succAddIdentity x n) ξ := by
  simpa only [matrixIdentity ξ, succAddIdentityEq] using rangeLeMatrix ξ x n
variable {x : ℕ → X}

private structure DistEqDistVarVarData (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [IsCompleteCAT0 X] in
private theorem valueEqZero_691 {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) :
    f 0 = 0 := by
  simpa using hs 0 0
omit [IsCompleteCAT0 X] in
theorem IsometryEquivCondition.addMonoidAlgebraEqSupport (h : IsometryEquivCondition x) (i : ℕ) : radius (x i) = radius (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  simpa [radius, hx, valueEqZero_691 hs] using hf.dist_eq (x 0) 0
omit [RadialMetricAction X] [IsCompleteCAT0 X] in
private theorem distIdentity_115 {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  simpa [hy, hx] using (hf.dist_eq y (x i)).symm
private def grpOver (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; distBoundInter (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem rangeEqOne_3 (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
private theorem IsometryEquivCondition.distIdentity_129 (h : IsometryEquivCondition x) {n i : ℕ} (hi : i ≤ n) :
    dist (grpOver x n) (x i) = dist (grpOver x n) (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h i 0
  refine distIdentity_115 hf hx ?_
  haveI : Nonempty X := ⟨0⟩
  have w : ∀ k ∈ Finset.range (n + 1), (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [grpOver, kMembershipRangeGt _ _ _ w (rangeEqOne_3 n) hf]
  simp only [hx]
  exact sumEquivBIdentityGt _ _ x w (rangeEqOne_3 n) _ (Equiv.swap i 0) fun k => by
    simp only [Finset.mem_range, Equiv.swap_apply_def]; split_ifs <;> omega
private theorem IsometryEquivCondition.distLeRange_4 (h : IsometryEquivCondition x) (n : ℕ) (y : X) :
    dist y (grpOver x n) ^ 2 + dist (grpOver x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  haveI : Nonempty X := ⟨0⟩
  have hs : dist y (grpOver x n) ^ 2 +
      ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (grpOver x n) (x i) ^ 2 ≤ _ :=
    distBound_36 _ _ x (fun _ _ => by positivity) (rangeEqOne_3 n) y
  rw [Finset.sum_congr rfl fun i hi => congrArg (fun d => 1 / ((n : ℝ) + 1) * d ^ 2)
    (h.distIdentity_129 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), ← Finset.sum_mul, rangeEqOne_3,
    one_mul] at hs
  rwa [Finset.mul_sum]
private theorem IsometryEquivCondition.distLePow_49 (h : IsometryEquivCondition x) (n : ℕ) {y : X} {r : ℝ}
    (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (grpOver x n) ^ 2 + dist (grpOver x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have := h.distLeRange_4 n y
  rw [Finset.sum_congr rfl fun i hi =>
    congrArg (· ^ 2) (hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at this
  convert this using 1; push_cast; field_simp
private theorem IsometryEquivCondition.cauchySeqGrpOver (h : IsometryEquivCondition x) : CauchySeq (grpOver x) := by
  have key : ∀ n m, n ≤ m →
      dist (grpOver x m) (grpOver x n) ^ 2 + dist (grpOver x n) (x 0) ^ 2 ≤ dist (grpOver x m) (x 0) ^ 2 :=
    fun n m hnm => h.distLePow_49 n fun i hi => h.distIdentity_129 (hi.trans hnm)
  have hbdd : BddAbove (Set.range fun n => dist (grpOver x n) (x 0) ^ 2) :=
    ⟨radius (x 0) ^ 2, by
      rintro _ ⟨n, rfl⟩
      have := h.distLePow_49 n (y := 0) fun i _ => (dist_comm _ _).trans (h.addMonoidAlgebraEqSupport i)
      nlinarith [sq_nonneg (dist 0 (grpOver x n))]⟩
  have ht := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => by
    nlinarith [key n (n + 1) n.le_succ]) hbdd
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have := key N n hn
  have := le_ciSup hbdd n
  have h2 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h2
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
private theorem IsometryEquivCondition.aevalEqMvPolynomial (h : IsometryEquivCondition x) : ∃ p, DistEqDistVarVarData x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchySeqGrpOver
  refine ⟨p, fun i => tendsto_nhds_unique (hp.dist tendsto_const_nhds)
    ((hp.dist tendsto_const_nhds).congr' ?_), fun y r hy => ?_⟩
  · filter_upwards [eventually_ge_atTop i] with n hn using (h.distIdentity_129 hn).symm
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hu : Tendsto (fun i => if i < N then dist y (x i) ^ 2 else r ^ 2) atTop (𝓝 (r ^ 2)) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun i hi => by simp [not_lt.2 hi]⟩)
  refine le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
    (hu.cesaro.comp (tendsto_add_atTop_nat 1)) (.of_forall fun n => (h.distLeRange_4 n y).trans ?_)
  simp only [Function.comp_apply, Nat.cast_succ, one_div]
  gcongr with i
  split_ifs with hi
  · rfl
  · exact pow_le_pow_left₀ dist_nonneg (hN i (not_lt.1 hi)) 2
omit [RadialMetricAction X] [IsCompleteCAT0 X] in
private theorem DistEqDistVarVarData.yEqP {p y : X} (hp : DistEqDistVarVarData x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ y p])
omit [RadialMetricAction X] [IsCompleteCAT0 X] in
private theorem DistEqDistVarVarData.isLocalRingIdentity {p : X} (hp : DistEqDistVarVarData x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p :=
  hp.yEqP (hx.mono fun i hi => by rw [← hi, hf.dist_eq, hp.dist_eq])
private theorem DistEqDistVarVarData.distBound_148 {p : X} (hp : DistEqDistVarVarData x p) (h : IsometryEquivCondition x) (n : ℕ) :
    dist (distLimUnder x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine distLePow_9 n (fun i _ => by rw [dist_comm, hp.dist_eq]) fun i _ => ?_
  rw [hp.dist_eq]
  refine hp.var _ _ ((eventually_gt_atTop (i + 1)).mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j (i + 1)
  refine (distIdentity_115 hf hx ?_).le
  rw [succDistGt hf]
  exact dist_le_zero.1 (distLeR_3 (r := 0) i fun k hk => by
    simp [hx, Equiv.swap_apply_of_ne_of_ne (show k ≠ j by omega) (show k ≠ i + 1 by omega)])
private theorem DistEqDistVarVarData.tendstoGtAtTop_5 {p : X} (hp : DistEqDistVarVarData x p) (h : IsometryEquivCondition x) :
    Tendsto (distLimUnder x) atTop (𝓝 p) := by
  have := (squeeze_zero (fun n => sq_nonneg _) (fun n => (hp.distBound_148 h n).trans_eq
    (div_eq_mul_one_div _ _)) (by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2))).sqrt
  exact tendsto_iff_dist_tendsto_zero.2 (by simpa [Real.sqrt_sq dist_nonneg] using this)
private theorem IsometryEquivCondition.limUnderEq (h : IsometryEquivCondition x) : DistEqDistVarVarData x (trdegEqCardinal x) := by
  obtain ⟨p, hp⟩ := h.aevalEqMvPolynomial
  rwa [show trdegEqCardinal x = p from (hp.tendstoGtAtTop_5 h).limUnder_eq]
theorem IsometryEquivCondition.distBound_148 (h : IsometryEquivCondition x) (n : ℕ) :
    dist (distLimUnder x n) (trdegEqCardinal x) ^ 2 ≤ dist (x 0) (trdegEqCardinal x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]; exact h.limUnderEq.distBound_148 h n
theorem IsometryEquivCondition.tendstoGtAtTop_5 (h : IsometryEquivCondition x) : Tendsto (distLimUnder x) atTop (𝓝 (trdegEqCardinal x)) :=
  h.limUnderEq.tendstoGtAtTop_5 h
theorem IsometryEquivCondition.isometryEquivEq (h : IsometryEquivCondition x) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (trdegEqCardinal x) = trdegEqCardinal x :=
  h.limUnderEq.isLocalRingIdentity hf hx
theorem IsometryEquivCondition.monoMatrixEq (h : IsometryEquivCondition x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (trdegEqCardinal x) = trdegEqCardinal x :=
  h.isometryEquivEq hf ((eventually_gt_atTop (i + j)).mono fun n hn => by
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)])
theorem IsometryEquivCondition.matrixEqPow_11 (h : IsometryEquivCondition x) (i : ℕ) : conePairing (x i) (trdegEqCardinal x) = radius (trdegEqCardinal x) ^ 2 := by
  have key : ∀ a : ℝ≥0, dist (a • trdegEqCardinal x) (trdegEqCardinal x) ^ 2 + dist (trdegEqCardinal x) (x 0) ^ 2 ≤
      dist (a • trdegEqCardinal x) (x 0) ^ 2 := fun a =>
    h.limUnderEq.var _ _ (.of_forall fun k => by
      obtain ⟨f, hf, hs, hx⟩ := h 0 k
      exact (distIdentity_115 hf hx (by rw [hs, h.monoMatrixEq hf hx])).ge)
  have e : conePairing (x i) (trdegEqCardinal x) = conePairing (x 0) (trdegEqCardinal x) := by
    simp only [conePairing, h.addMonoidAlgebraEqSupport i, dist_comm (x i), h.limUnderEq.dist_eq i, dist_comm (x 0)]
  have mvPolynomialInProof := key 0
  have k2Impl := key 2
  simp only [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, matrixEqPow, RadialMetricAction.valueEqZero_3, valueEqZero_8,
    matrixEqZero_2] at mvPolynomialInProof k2Impl
  rw [e, matrixIdentity]
  push_cast at mvPolynomialInProof k2Impl
  ring_nf at mvPolynomialInProof k2Impl ⊢
  linarith
theorem IsometryEquivCondition.distEqPow_5 (h : IsometryEquivCondition x) (i : ℕ) :
    dist (x i) (trdegEqCardinal x) ^ 2 = radius (x 0) ^ 2 - radius (trdegEqCardinal x) ^ 2 := by
  rw [integrableOnEqIoi, h.matrixEqPow_11 i, h.addMonoidAlgebraEqSupport i]; ring
theorem IsometryEquivCondition.leOfSqLeSqSqNonnegLe (h : IsometryEquivCondition x) : radius (trdegEqCardinal x) ≤ radius (x 0) := by
  nlinarith [h.distEqPow_5 0, sq_nonneg (dist (x 0) (trdegEqCardinal x)), valueNonneg (trdegEqCardinal x), valueNonneg (x 0)]
theorem IsometryEquivCondition.cMembership_2 (h : IsometryEquivCondition x) {C : Set X} (hC : IsClosedConvexNonempty C) (hx : ∀ᶠ i in atTop, x i ∈ C) :
    trdegEqCardinal x ∈ C := by
  have hq := projLeDist hC (trdegEqCardinal x)
  rw [← h.limUnderEq.yEqP (y := proj C (trdegEqCardinal x)) (hx.mono fun i hi => by
    rw [← h.limUnderEq.dist_eq i]
    nlinarith [hq.2 _ hi, sq_nonneg (dist (trdegEqCardinal x) (proj C (trdegEqCardinal x))),
      @dist_nonneg _ _ (proj C (trdegEqCardinal x)) (x i), @dist_nonneg _ _ (trdegEqCardinal x) (x i)])]
  exact hq.1
theorem matrixBound_179 {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ conePairing z ξ) : IsClosedConvexNonempty {z | t ≤ conePairing z ξ} := by
  refine ⟨isClosed_le continuous_const (by unfold conePairing radius; fun_prop), fun u hu v hvImpl s hs => ?_, ne⟩
  have := matrixInProof_147 ξ u v s hs
  simp only [Set.mem_setOf_eq, matrixIdentity _ ξ] at hu hvImpl ⊢
  nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 hu), mul_nonneg hs.1 (sub_nonneg.2 hvImpl)]
theorem IsometryEquivCondition.tLeMatrix (h : IsometryEquivCondition x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ conePairing (x i) ξ) :
    t ≤ conePairing (trdegEqCardinal x) ξ :=
  h.cMembership_2 (matrixBound_179 (let ⟨i, hi⟩ := ht.exists; ⟨x i, hi⟩)) ht
theorem IsometryEquivCondition.impCompApplyEq (h : IsometryEquivCondition x) (ι : ℕ ↪ ℕ) : IsometryEquivCondition (x ∘ ι) ∧ trdegEqCardinal (x ∘ ι) = trdegEqCardinal x := by
  have h' : IsometryEquivCondition (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by simp [hx, ι.injective.map_swap]⟩
  refine ⟨h', ?_⟩
  have hι := ι.injective.nat_tendsto_atTop
  have v1 := h'.limUnderEq.var (trdegEqCardinal x) _ (.of_forall fun i => (h.limUnderEq.dist_eq (ι i)).le)
  have v2 := h.limUnderEq.var (trdegEqCardinal (x ∘ ι)) _ (.of_forall fun j => by
    obtain ⟨f, hf, hs, hx⟩ := h j (ι 0)
    refine (distIdentity_115 hf hx (h'.limUnderEq.isLocalRingIdentity hf ?_)).le
    filter_upwards [hι.eventually_gt_atTop j, hι.eventually_gt_atTop (ι 0)] with n h1 h2
    simp only [Function.comp_apply, hx, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne'])
  simp only [Function.comp_apply, dist_comm (trdegEqCardinal x)] at v1 v2
  exact dist_le_zero.1 (by nlinarith [@dist_nonneg _ _ (trdegEqCardinal (x ∘ ι)) (trdegEqCardinal x)])
theorem IsometryEquivCondition.limTendstoEq (h : IsometryEquivCondition x) {f : X → Y} (hf : Isometry f) : f (trdegEqCardinal x) = trdegEqCardinal (f ∘ x) :=
  (((hf.continuous.tendsto _).comp h.tendstoGtAtTop_5).congr fun n => succDistGt hf x n).limUnder_eq.symm
theorem tNonpos {ξ : X} {C t : ℝ} (h : ∀ n, radius (succAddIdentity x n) ^ 2 ≤ C * n)
    (ht : ∀ i, t ≤ conePairing (x i) ξ) :
    t ≤ 0 := by
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_gt (C * radius ξ ^ 2 / t ^ 2)
  have h2 : ∑ i ∈ Finset.range (n + 1), t ≤ _ := Finset.sum_le_sum fun i _ => ht i
  have h3 := abs_le.1 (matrixLeMul (succAddIdentity x (n + 1)) ξ)
  have h4 := h (n + 1)
  rw [div_lt_iff₀ (by positivity)] at hn
  simp at h2 h4
  nlinarith [mul_self_le_mul_self (by positivity) (h2.trans (rangeLeMatrix_3 x (n + 1) ξ)),
    sq_le_sq' h3.1 h3.2, mul_le_mul_of_nonneg_right h4 (sq_nonneg (radius ξ)),
    mul_lt_mul_of_pos_left hn (by positivity : (0 : ℝ) < n + 1)]

private theorem IsometryEquivCondition.addIdentity_445 (h : IsometryEquivCondition x) (r : ℝ≥0) {y : ℕ → X}
    (hyi : ∀ i, y i = r • trdegEqCardinal x ⊞₂ x i) : IsometryEquivCondition y ∧ trdegEqCardinal y = (r + 1) • trdegEqCardinal x := by
  have hy : IsometryEquivCondition y := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ => ⟨hf, hs, fun n => by
    rw [hyi, hyi, boxMidEq hf.lipschitz hs (hf.dist_eq _ _), hs, h.monoMatrixEq hf hx, hx]⟩
  refine ⟨hy, ?_⟩
  have two : ∀ z : X, (r + 1) • z = r • z ⊞₂ z := fun z => by rw [← addIdentity_5, one_smul]
  have ne : (r + 1 : ℝ≥0) ≠ 0 := by positivity
  have v := hy.limUnderEq.var ((r + 1) • trdegEqCardinal x) (dist (trdegEqCardinal x) (x 0)) (.of_forall fun k => by
    rw [two, hyi]
    exact (distBound _ _ _ _).trans_eq (by rw [dist_self, zero_add, h.limUnderEq.dist_eq]))
  have n0 : dist (trdegEqCardinal y) (y 0) ≤ dist (trdegEqCardinal x) (x 0) := by
    nlinarith [sq_nonneg (dist ((r + 1) • trdegEqCardinal x) (trdegEqCardinal y)), @dist_nonneg _ _ (trdegEqCardinal y) (y 0),
      @dist_nonneg _ _ (trdegEqCardinal x) (x 0)]
  have back : (r + 1)⁻¹ • trdegEqCardinal y = trdegEqCardinal x := h.limUnderEq.yEqP (.of_forall fun i => by
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (r + 1 : ℝ≥0))
    rw [← RadialMetricAction.distIdentity, smul_inv_smul₀ ne]
    have e2 := distBound (r • trdegEqCardinal x) (x i) (r • x i) (x i)
    rw [← two, dist_self, add_zero, RadialMetricAction.distIdentity, h.limUnderEq.dist_eq, ← hyi] at e2
    push_cast
    linarith [dist_triangle (trdegEqCardinal y) (y i) ((r + 1) • x i), hy.limUnderEq.dist_eq i])
  rw [← back, smul_inv_smul₀ ne]
private theorem matrixIdentity_121 (b y : X) (r : ℝ≥0) : conePairing b (r • b ⊞₂ y) = r * radius b ^ 2 + conePairing b y := by
  have l := matrixBound b (r • b) y
  have u1 := matrixBound (r • b ⊞₂ y) (r • b) y
  have primrecGtUnpair := matrixBound y (r • b) y
  rw [matrixEqPow, powEqMatrix, valuationIdentity_3, matrixIdentity_4, matrixIdentity_2, matrixIdentity (r • b ⊞₂ y) b,
    matrixIdentity (r • b ⊞₂ y) y] at u1
  rw [matrixIdentity_2, matrixEqPow, matrixIdentity y b] at primrecGtUnpair
  rw [matrixIdentity_2, matrixEqPow] at l
  rcases eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  · nlinarith [NNReal.coe_pos.2 hpos]
private theorem distEqMatrix_5 (b u : X) (r : ℝ≥0) :
    dist (r • b ⊞₂ u) ((r + 1) • b) ^ 2 = radius u ^ 2 + radius b ^ 2 - 2 * conePairing b u := by
  rw [integrableOnEqIoi, powEqMatrix, valuationIdentity_3, valuationIdentity_3, matrixIdentity_4, matrixIdentity_2,
    matrixIdentity (r • b ⊞₂ u), matrixIdentity_121]
  push_cast; ring
private theorem IsometryEquivCondition.matrixLeDist_8 (h : IsometryEquivCondition x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    radius (x n) ^ 2 + radius y ^ 2 - 2 * conePairing y (trdegEqCardinal x) ≤
      dist (r • trdegEqCardinal x ⊞₂ x n) (r • trdegEqCardinal x ⊞₂ y) ^ 2 := by
  obtain ⟨hY, hq⟩ := h.addIdentity_445 r (y := fun i => r • trdegEqCardinal x ⊞₂ x i) fun _ => rfl
  have v := (hq ▸ hY.limUnderEq).var (r • trdegEqCardinal x ⊞₂ y) _ (hy.mono fun j hj => by
    obtain ⟨f, hf, hs, hx⟩ := h j n
    simpa [boxMidEq hf.lipschitz hs (hf.dist_eq _ _), hs, h.monoMatrixEq hf hx, hj f hf hs hx, hx] using
      (hf.dist_eq (r • trdegEqCardinal x ⊞₂ y) (r • trdegEqCardinal x ⊞₂ x n)).le)
  beta_reduce at v
  rw [dist_comm ((r + 1) • trdegEqCardinal x), distEqMatrix_5, distEqMatrix_5] at v
  rw [dist_comm (r • trdegEqCardinal x ⊞₂ x n), h.addMonoidAlgebraEqSupport n, matrixIdentity y]
  linarith [matrixIdentity (x 0) (trdegEqCardinal x), h.matrixEqPow_11 0]
omit [RadialMetricAction X] [RadialMetricAction Y] in
private theorem distBound_232 {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hm : dist u (mid u v) = 1 / 2 * dist u v := distIdentity_13 u v ht
  have hm' : dist (mid u v) v = (1 - 1 / 2) * dist u v := distIdentity_16 u v ht
  have hu := hc.dist_le_mul (mid u v) u
  have hvImpl := hc.dist_le_mul (mid u v) v
  rw [dist_comm (mid u v) u, NNReal.coe_one, one_mul, hm] at hu
  rw [NNReal.coe_one, one_mul, hm'] at hvImpl
  nlinarith [distBound_20 (c u) (c v) (c (mid u v)), @dist_nonneg _ _ (c (mid u v)) (c u),
    @dist_nonneg _ _ (c (mid u v)) (c v), @dist_nonneg _ _ u v]
section IsAdmissibleWindow
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : IdealIndRenameBindData n n' y) (hz : IdealIndRenameBindData n n' z)
include o hy
private theorem boxSmul (a : ℝ≥0) : IdealIndRenameBindData n n' (y ⊞₂ a • n) :=
  IdealIndRenameBindData.box o hy ((matrixIdentitySmul o).smul a)
private theorem addIdentity_598 (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  rw [← (IdealIndRenameBindData.addIdentity_25 ((boxMidIdentityEq _ _).trans o) (boxSmul o hy a).symm a t).1,
    IdealIndRenameBindData.equivEqZero (valueEqZero_12 o a) (hy.stepCondition a)]
include hz
private theorem addIdentity_483 (a t : ℝ≥0) :
    (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← IdealIndRenameBindData.elimInProof (valueEqZero_12 o t) ((boxSmul o hy a).stepCondition t) (hz.stepCondition t),
    boxMidIdentityEq (y ⊞₂ a • n) z, ← IdealIndRenameBindData.elimInProof (valueEqZero_12 o a) (hz.stepCondition a) (hy.stepCondition a),
    boxMidIdentityEq z y, (IdealIndRenameBindData.addIdentity_25 o (IdealIndRenameBindData.box o hy hz) a t).1]
end IsAdmissibleWindow

private structure EqnCondition (c : X → Y) (b : X) (b' : Y) : Prop where
  evalBoundInProof : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  addMonoidAlgebraEqSupport : ∀ y, radius (c y) = radius y
  topInProof : c b ⊞₂ b' = 0
  par : ∀ y, IdealIndRenameBindData (c b) b' (c y)
  lowIdentity : ∀ y, conePairing (c y) (c b) = conePairing y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop
    (𝓝 (dist (c y) (c z)))

namespace EqnCondition
variable {c : X → Y} {b : X} {b' : Y}
private theorem valueEqZero_32 (hc : EqnCondition c b b') : b' ⊞₂ c b = 0 :=
  (boxMidIdentityEq _ _).trans hc.topInProof
private theorem evalBoundSmulEq (hc : EqnCondition c b b') (y : X) (r : ℝ≥0) :
    c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [boxMidEq hc.evalBoundInProof hc.smul ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [integrableOnEqIoi, integrableOnEqIoi, hc.addMonoidAlgebraEqSupport, hc.addMonoidAlgebraEqSupport, hc.smul, matrixIdentity_2, matrixIdentity_2,
      hc.lowIdentity])), hc.smul]
private theorem tendstoGeDist (hc : EqnCondition c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim := ((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)
  rw [sub_self] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => (le_abs_self _).trans (Real.abs_le_sqrt
    (y := dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2) ?_))
    (by simpa using lim.sqrt)
  have m := distBound_232 hc.evalBoundInProof (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.evalBoundSmulEq, hc.evalBoundSmulEq, IdealIndRenameBindData.distBound (valueEqZero_12 hc.topInProof r) ((hc.par y).stepCondition r)
    ((hc.par z).stepCondition r), ← hc.evalBoundSmulEq, ← hc.evalBoundSmulEq] at m
  rw [← addIdentity_483 hc.topInProof (hc.par y) (hc.par z), ← hc.evalBoundSmulEq, ← hc.evalBoundSmulEq,
    boxMidIdentityEq (r • b) y, boxMidIdentityEq (r • b) z]
  show dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, RadialMetricAction.distIdentity]
  push_cast
  nlinarith [m]
private theorem closureMembership_5 (hc : EqnCondition c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (hvImpl : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← isClosed_closure.closure_eq]
  refine map_mem_closure₂ continuousGt hu hvImpl ?_
  rintro _ ⟨y, hy, t, rfl⟩ _ ⟨z, hz, s, rfl⟩
  rw [addIdentity_483 hc.valueEqZero_32 (hc.par y).symm (hc.par z).symm]
  refine mem_closure_of_tendsto
    (f := fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (t + s)) • b')
    (b := atTop) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_)
      (hc.tendstoGeDist y z)))
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
  rw [← addIdentity_598 hc.topInProof (IdealIndRenameBindData.box hc.topInProof (hc.par y) (hc.par z)) (r + r) (t + s)]
  exact (distBound _ _ _ _).trans_eq (by rw [dist_self, add_zero])
end EqnCondition

private theorem IsometryEquivCondition.matrixNonpos_10 (h : IsometryEquivCondition x) {c : X → Y} {b' : Y}
    (hc : EqnCondition c (trdegEqCardinal x) b') (n : ℕ) :
    conePairing (succAddIdentity (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  obtain ⟨𝒦, mem⟩ : ∃ 𝒦 : Set X, ∀ y, y ∈ 𝒦 ↔ ∀ᶠ j in atTop, ∀ f : X → X, Isometry f →
      (∀ (a : ℝ≥0) y, f (a • y) = a • f y) → (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y :=
    ⟨setOf _, fun _ => Iff.rfl⟩
  have prodMulDistribHprod : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz =>
    (mem _).2 ((((mem y).1 hy).and ((mem z).1 hz)).mono fun j hj f hf hs hx => by
      rw [boxMidEq hf.lipschitz hs (hf.dist_eq _ _), hj.1 f hf hs hx, hj.2 f hf hs hx])
  refine closure_minimal (t := {w | conePairing w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (by unfold conePairing radius; fun_prop) continuous_const)
    ((fun m hm => ?_ : ∀ m ≤ n, succAddIdentity (fun i => c (x i) ⊞₂ b') m ∈
      closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) n le_rfl)
  · rintro _ ⟨y, hy, t, rfl⟩
    have lim := ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.matrixLeDist_8 ((mem y).1 hy))
    rw [integrableOnEqIoi, hc.addMonoidAlgebraEqSupport, hc.addMonoidAlgebraEqSupport] at lim
    show conePairing _ _ ≤ 0
    rw [IdealIndRenameBindData.matrixBound hc.valueEqZero_32 (hc.par (x n)).symm (boxSmul hc.valueEqZero_32 (hc.par y).symm t),
      matrixIdentity _ (c (x n)), IdealIndRenameBindData.matrixBound (valueEqZero_12 hc.valueEqZero_32 t) ((hc.par y).symm.stepCondition t)
        ((hc.par (x n)).symm.stepCondition t),
      matrixIdentity _ b', IdealIndRenameBindData.matrixBound (valueEqZero_12 hc.valueEqZero_32 t) ((hc.par y).symm.stepCondition t)
        ((matrixIdentitySmul hc.valueEqZero_32).stepCondition t)]
    simp only [matrixIdentity_2, matrixEqPow, (matrixIdentity_21 hc.topInProof).1, hc.addMonoidAlgebraEqSupport, matrixIdentity b' (c y),
      eq_neg_of_add_eq_zero_right (hc.par y), eq_neg_of_add_eq_zero_right (hc.par (x n)), hc.lowIdentity,
      h.matrixEqPow_11]
    linarith
  induction m with
  | zero => exact subset_closure ⟨0, (mem _).2 (.of_forall fun j f _ hs _ => valueEqZero_691 hs),
      0, by simpa [succAddIdentity] using (hc.smul 0 0).symm⟩
  | succ m ih =>
    refine hc.closureMembership_5 (fun r => (mem _).2 (.of_forall fun j f hf hs hx => by
      rw [hs, h.monoMatrixEq hf hx])) prodMulDistribHprod (ih (by omega)) (subset_closure ⟨x m, (mem _).2 ?_, 1, by
        rw [one_smul]⟩)
    filter_upwards [eventually_gt_atTop n] with j hj f hf hs hx
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
private theorem IsometryEquivCondition.powLeDist_9 (h : IsometryEquivCondition x) {c : X → Y} {b' : Y}
    (hc : EqnCondition c (trdegEqCardinal x) b') (n : ℕ) :
    radius (succAddIdentity (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (trdegEqCardinal x) ^ 2 := by
  induction n with
  | zero => simp [succAddIdentity]
  | succ n ih =>
    have pu := hc.par (x n)
    unfold IdealIndRenameBindData at pu
    rw [hc.lowIdentity, h.matrixEqPow_11] at pu
    show radius (succAddIdentity (fun i => c (x i) ⊞₂ b') n ⊞₂ (c (x n) ⊞₂ b')) ^ 2 ≤ _
    rw [powEqMatrix, powEqMatrix, hc.addMonoidAlgebraEqSupport, (matrixIdentity_21 hc.topInProof).1, hc.addMonoidAlgebraEqSupport, h.distEqPow_5 0,
      h.addMonoidAlgebraEqSupport n]
    push_cast
    rw [h.distEqPow_5 0] at ih
    linarith [h.matrixNonpos_10 hc n]
end Cone
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}
theorem smulStepCondition_2 {n n' : M.F} (h : L2Filtration.IsOpposite n n') : IsClosedConvexNonempty {z | L2Filtration.PairingsCancelOnSteps n n' z} :=
  h.smulStepCondition_2
theorem matrixBound_55 (u : M.F) : IsClosedConvexNonempty {z | 0 ≤ conePairing z u} :=
  matrixBound_179 ⟨0, by simp⟩
theorem IsometryEquivCondition.powLeDist_6 {H : ℕ → M.F} (h : IsometryEquivCondition H) {c : FiniteMassSubmoduleSystem.LaxHom M N} {b' : N.F}
    (hc : FiniteMassSubmoduleSystem.TopComapBoundLowIdentityCastSuccLe c (trdegEqCardinal H) b')
    (n : ℕ) : radius (succAddIdentity (fun i => c.mapFiltration (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (trdegEqCardinal H) ^ 2 :=
  h.powLeDist_9 ⟨c.lipschitzWithInProof_2, c.continuousContinuousEq_2, c.matrixIdentityEq_3, hc.topInProof,
    fun y => hc.topInProof.iffStepAddComm.1 (hc.comapBound y), hc.lowIdentity, hc.dist_eq⟩ n
end ArithmeticProofFramework.ResidueGeometry
