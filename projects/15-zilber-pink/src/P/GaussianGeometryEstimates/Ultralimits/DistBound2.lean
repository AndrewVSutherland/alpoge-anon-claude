module

public import P.WittLinearExtension.WittFrames.DepthClip
import P.GaussianGeometryMethod.RandomIntegerVariables.OfDiscreteIndepFun
import P.WittLinearExtension.WittFrames.DistLePow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

namespace ConeActMulActionDepthData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R)
private theorem depthNonneg_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) : 0 ≤ 𝔭.depth R := hWeightedHomogeneousComponent.2.1.filterGtLog.2
theorem valueNonneg_101 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (z x : W.X) : 0 ≤ W.contDiffAtEqFderiv 𝔭 z x := by
  unfold contDiffAtEqFderiv
  linarith [W.matrixBound_9 𝔭 z x hWeightedHomogeneousComponent, MetricSpaceZeroMulActionCombClass.matrixIdentity z x]
theorem subgroupEquivMatrixIdentityEq {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (g : ProjectiveVarietiesImpl) (z x : W.X) :
    W.contDiffAtEqFderiv 𝔭 (g • z) (g • x) = W.contDiffAtEqFderiv 𝔭 z x := by
  simp only [contDiffAtEqFderiv, W.subgroupEquiv_5 𝔭 g x hWeightedHomogeneousComponent, W.subgroupEquiv_6 𝔭 g z _ hWeightedHomogeneousComponent, W.matrixIdentity_11]
private theorem valueEqZero_242 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (p) : W.limUnderAtTop 𝔭 0 p = 0 := by
  simpa [MetricSpaceZeroMulActionCombClass.zero_smul'] using W.natAbsEqMul 𝔭 0 0 p hWeightedHomogeneousComponent
theorem lamLeDist {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x : W.X) (p q) :
    W.limUnderAtTop 𝔭 x p - W.limUnderAtTop 𝔭 x q ≤ idealEqLog x * dist p q := by
  have h := W.subLeDist_3 𝔭 x 0 p q hWeightedHomogeneousComponent
  rw [valueEqZero_242 W hWeightedHomogeneousComponent, valueEqZero_242 W hWeightedHomogeneousComponent] at h
  simpa using h
theorem subLeDist_12 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x y : W.X) (p) :
    W.limUnderAtTop 𝔭 x p - W.limUnderAtTop 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.subLeDist_3 𝔭 x y p (W.ν 𝔭 0) hWeightedHomogeneousComponent
  rw [W.valueEqZero_54 𝔭 x hWeightedHomogeneousComponent, W.valueEqZero_54 𝔭 y hWeightedHomogeneousComponent] at h
  linarith
theorem continuousGt_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) :
    Continuous fun q : W.X × W.B 𝔭 => W.limUnderAtTop 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + idealEqLog q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := subLeDist_12 W hWeightedHomogeneousComponent q₀.1 q.1 q.2
    have b := lamLeDist W hWeightedHomogeneousComponent q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [subLeDist_12 W hWeightedHomogeneousComponent q.1 q₀.1 q.2, lamLeDist W hWeightedHomogeneousComponent q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + idealEqLog q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem mulBoundInProof_256 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x z : W.X) :
    W.limUnderAtTop 𝔭 x (W.ν 𝔭 z) ≤ idealEqLog x * idealEqLog z := by
  have h := lamLeDist W hWeightedHomogeneousComponent x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.valueEqZero_54 𝔭 x hWeightedHomogeneousComponent, sub_zero, W.hDistIdentity_3 𝔭 z hWeightedHomogeneousComponent] at h
theorem powIdentity_77 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (t : ℝ≥0) (x : W.X) :
    W.limUnderAtTop 𝔭 x (W.ν 𝔭 (t • x)) = t * idealEqLog x ^ 2 := by
  have up := mulBoundInProof_256 W hWeightedHomogeneousComponent x (t • x)
  have lo := W.matrixBound_9 𝔭 x (t • x) hWeightedHomogeneousComponent
  rw [MetricSpaceZeroMulActionCombClass.valuationIdentity_3] at up
  rw [MetricSpaceZeroMulActionCombClass.matrixIdentity_90, ← MetricSpaceZeroMulActionCombClass.powEqFinrank] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem distLeAntisymmEq {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {x z : W.X} (hn : idealEqLog x = idealEqLog z)
    (h : idealEqLog z ^ 2 ≤ W.limUnderAtTop 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.hDistBound_4 𝔭 x (W.ν 𝔭 z) hWeightedHomogeneousComponent
  rw [W.hDistIdentity_3 𝔭 z hWeightedHomogeneousComponent, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem distLeMul_8 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.contDiffAtEqFderiv 𝔭 z (t • x) - ς ^ 2 * (t * idealEqLog z ^ 2 / 2) ≤ W.limUnderAtTop 𝔭 x (W.ν 𝔭 (t • x)) +
      W.limUnderAtTop 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.limUnderAtTop 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : idealEqLog (x ⊞ ς • z) ^ 2 = idealEqLog x ^ 2 + (ς : ℝ) ^ 2 * idealEqLog z ^ 2 + 2 * ς * matrixInProof x z := by
    simp only [MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, MetricSpaceZeroMulActionCombClass.matrixIdentity_9, MetricSpaceZeroMulActionCombClass.matrixIdentity_90]
    ring
  have hb := mulBoundInProof_256 W hWeightedHomogeneousComponent (x ⊞ ς • z) (t • x)
  rw [MetricSpaceZeroMulActionCombClass.valuationIdentity_3] at hb
  rw [contDiffAtEqFderiv, MetricSpaceZeroMulActionCombClass.matrixIdentity_9, powIdentity_77 W hWeightedHomogeneousComponent, W.natAbsEqMul 𝔭 ς z _ hWeightedHomogeneousComponent]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (idealEqLog (x ⊞ ς • z) - idealEqLog x))]
theorem depthLeD {ι : Type} [Fintype ι] (𝔭 : ι → valuationSubringInProof) (hWeightedHomogeneousComponent : ∀ a, (𝔭 a).SubringLamCondition R)
    (hd : Pairwise fun a a' => (𝔭 a).LinearIndependentCondition_2 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.contDiffAtEqFderiv (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * idealEqLog z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς renamingInProof_10 hpos
  have injectivePos_2 : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) hWeightedHomogeneousComponent hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (distLeMul_8 W (hWeightedHomogeneousComponent a) x z (t a) ς) (depthNonneg_3 (hWeightedHomogeneousComponent a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ injectivePos_2
  nlinarith
theorem distIdentity_95 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {S : Set W.X} (h : W.ScalarColumnImageDepCondition 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [ScalarColumnImageDepCondition, contDiffAtEqFderiv, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.subLeDist_3 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) hWeightedHomogeneousComponent, MetricSpaceZeroMulActionCombClass.distEqSubmodule x y, MetricSpaceZeroMulActionCombClass.matrixIdentity x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.hDistBound 𝔭 x y hWeightedHomogeneousComponent) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.hDistBound 𝔭 x y hWeightedHomogeneousComponent]
theorem midIdentity_14 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {S : Set W.X} (h : W.ScalarColumnImageDepCondition 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = IsCompleteCAT0.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := IsCompleteCAT0.dist_sq_geodesicPoint_le (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [distIdentity_95 W hWeightedHomogeneousComponent h hm hx, distIdentity_95 W hWeightedHomogeneousComponent h hm hy,
    distIdentity_95 W hWeightedHomogeneousComponent h hx hy] at g
  have c1 := MetricSpaceZeroMulActionCombClass.distBound_5 x x y
  have c2 := MetricSpaceZeroMulActionCombClass.distBound_5 y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (IsCompleteCAT0.geodesicPoint (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := IsCompleteCAT0.geodesicPoint (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem boundSubsingleton {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.ScalarColumnImageDepCondition 𝔭 S := by
  intro x hx z hz
  have hs := depthLeD W (fun _ : Unit => 𝔭) (fun _ => hWeightedHomogeneousComponent)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (valueNonneg_101 W hWeightedHomogeneousComponent z x)
  nlinarith
private theorem combEqMid {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {S : Set W.X} (h : W.ScalarColumnImageDepCondition 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddIdentityMatrixCombData W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      IsCompleteCAT0.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.spanIdentityEq, c.addIdentity_7]
  rw [hm]
  exact midIdentity_14 W hWeightedHomogeneousComponent h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem distLeE_3 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.ScalarColumnImageDepCondition 𝔭 S ∧ W.ScalarColumnImageDepCondition 𝔭 S' ∧
      (∀ l, idealEqLog (y l) ≤ N) ∧ Pairwise (fun l l' => matrixInProof (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : CombAddIdentityMatrixCombData W.X _ Γ)
        (c' : CombAddIdentityMatrixCombData W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, hYIdentity_2, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, aevalInProof_80⟩ :=
      h (2 ^ j)
    have spanUniv_33 := SumRangeAddCombTheory.distLeE_4 (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (combEqMid W hWeightedHomogeneousComponent hS c hc) (combEqMid W hWeightedHomogeneousComponent hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.addIdentity_7, c'.addIdentity_7, hx, hx', (hy l).1, (hy l).2]
        exact aevalInProof_80 l
    have box {Γ₀} (c₀ : CombAddIdentityMatrixCombData W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      SumRangeAddCombTheory.distLePow_18 c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l existsDenCast => by beta_reduce; rw [e₀, e₀]; exact hYIdentity_2 existsDenCast
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at spanUniv_33 d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans d1)
      spanUniv_33) ((dist_comm _ _).trans_le ((W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem distBound_112 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) (x' x'' ω : W.X) (h : matrixInProof x' ω ≤ matrixInProof x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * idealEqLog ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.contDiffAtEqFderiv 𝔭 ω x' := by
  have hb (y : W.X) : matrixInProof y ω + idealEqLog ω ^ 2 ≤ W.limUnderAtTop 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := MetricSpaceZeroMulActionCombClass.hMatrixBound_8 ω y ω
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity ω y, ← MetricSpaceZeroMulActionCombClass.powEqFinrank] at this
    exact this.trans (W.matrixBound_9 𝔭 ω _ hWeightedHomogeneousComponent)
  have cc := W.distSubZero 𝔭 ω hWeightedHomogeneousComponent (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := lamLeDist W hWeightedHomogeneousComponent ω (IsCompleteCAT0.geodesicPoint (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := IsCompleteCAT0.dist_sq_geodesicPoint_le (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ idealEqLog ω :=
    (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (MetricSpaceZeroMulActionCombClass.distBound_71 x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + idealEqLog ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (MetricSpaceZeroMulActionCombClass.distBound_71 x'' ω)]
  set m := IsCompleteCAT0.geodesicPoint (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold contDiffAtEqFderiv
  linarith [hb x', hb x'', sq_nonneg (idealEqLog ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end ConeActMulActionDepthData

end ArithmeticProofFramework.Ultralimits
