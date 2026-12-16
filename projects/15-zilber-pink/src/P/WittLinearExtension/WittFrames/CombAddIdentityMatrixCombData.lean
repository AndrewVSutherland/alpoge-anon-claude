module

public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits

class MetricSpaceZeroMulActionCombClass (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  matrixInProof : X → X → ℝ
  matrixIdentity : ∀ x y, matrixInProof x y = matrixInProof y x
  distEqSubmodule : ∀ x y, dist x y ^ 2 = matrixInProof x x + matrixInProof y y - 2 * matrixInProof x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  matrixIdentity_9 : ∀ (t : ℝ≥0) x y, matrixInProof (t • x) y = t * matrixInProof x y
  hMatrixBound_8 : ∀ z x y, matrixInProof z x + matrixInProof z y ≤ matrixInProof z (box x y)
  boxMidIdentityEq : ∀ x y, box x y = box y x
  boxEqTop : ∀ x, box x 0 = x
  boxIdentity : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  addIdentityOneSmulGe : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  hMatrixIdentity : ∀ x y, matrixInProof (box x y) (box x y) = matrixInProof x x + matrixInProof y y + 2 * matrixInProof x y
  hDistBound_8 : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export MetricSpaceZeroMulActionCombClass (matrixInProof)
infixl:65 " ⊞ " => MetricSpaceZeroMulActionCombClass.box

noncomputable abbrev idealEqLog {X : Type*} [MetricSpaceZeroMulActionCombClass X] (x : X) : ℝ := dist x 0

section PtsBijOnCondition
variable {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y]
theorem matrixIdentity_484 (x y : Y) : RadialMetricAction.conePairing x y = RadialMetricAction.conePairing y x := by
  exact RadialMetricAction.matrixIdentity x y
theorem distEqMatrix (x y : Y) : dist x y ^ 2 = RadialMetricAction.conePairing x x + RadialMetricAction.conePairing y y - 2 * RadialMetricAction.conePairing x y := by
  rw [RadialMetricAction.integrableOnEqIoi, RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow]
theorem matrixIdentity_543 (t : ℝ≥0) (x y : Y) : RadialMetricAction.conePairing (t • x) y = t * RadialMetricAction.conePairing x y := by
  exact RadialMetricAction.matrixIdentity_4 t x y
theorem boxIdentity_11 (x y : Y) : RadialMetricAction.box x y = RadialMetricAction.box y x := by
  exact RadialMetricAction.boxMidIdentityEq x y
theorem boxEqX (x : Y) : RadialMetricAction.box x 0 = x := by
  exact RadialMetricAction.boxEqTop x
theorem boxIdentity_7 (t : ℝ≥0) (x y : Y) : t • RadialMetricAction.box x y = RadialMetricAction.box (t • x) (t • y) := by
  exact RadialMetricAction.boxIdentity t x y
theorem boxEqAdd (s t : ℝ≥0) (x : Y) : RadialMetricAction.box (s • x) (t • x) = (s + t) • x := by
  exact RadialMetricAction.addIdentity_5 s t x
theorem matrixIdentity_774 (x y : Y) : RadialMetricAction.conePairing (RadialMetricAction.box x y) (RadialMetricAction.box x y) =
    RadialMetricAction.conePairing x x + RadialMetricAction.conePairing y y + 2 * RadialMetricAction.conePairing x y := by
  rw [RadialMetricAction.matrixEqPow, RadialMetricAction.powEqMatrix, RadialMetricAction.matrixEqPow, RadialMetricAction.matrixEqPow]
theorem distBound_182 (x y y' : Y) : dist (RadialMetricAction.box x y) (RadialMetricAction.box x y') ≤ dist y y' := by
  have h := RadialMetricAction.distBound x y x y'
  rwa [dist_self, zero_add] at h
end PtsBijOnCondition

@[reducible] noncomputable def MetricSpaceZeroMulActionCombClass.toMetricSpaceSubtype {Y : Type*} [MetricSpace Y] [RadialMetricAction Y] [IsCompleteCAT0 Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, RadialMetricAction.box x y ∈ S) :
    MetricSpaceZeroMulActionCombClass S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨RadialMetricAction.box x.1 y.1, hb _ x.2 _ y.2⟩
  matrixInProof x y := RadialMetricAction.conePairing x.1 y.1
  matrixIdentity x y := matrixIdentity_484 x.1 y.1
  distEqSubmodule x y := distEqMatrix x.1 y.1
  zero_smul' x := Subtype.ext (RadialMetricAction.zero_smul' x.1)
  matrixIdentity_9 t x y := matrixIdentity_543 t x.1 y.1
  hMatrixBound_8 z x y := RadialMetricAction.matrixBound z.1 x.1 y.1
  boxMidIdentityEq x y := Subtype.ext (boxIdentity_11 x.1 y.1)
  boxEqTop x := Subtype.ext (boxEqX x.1)
  boxIdentity t x y := Subtype.ext (boxIdentity_7 t x.1 y.1)
  addIdentityOneSmulGe s t x := Subtype.ext (boxEqAdd s t x.1)
  hMatrixIdentity x y := matrixIdentity_774 x.1 y.1
  hDistBound_8 x y y' := distBound_182 x.1 y.1 y'.1

namespace MetricSpaceZeroMulActionCombClass
variable {X : Type*} [MetricSpaceZeroMulActionCombClass X]
@[simp] theorem matrixEqZero_100 (x : X) : matrixInProof 0 x = 0 := by
  have h := matrixIdentity_9 (0 : ℝ≥0) x x
  rwa [zero_smul', NNReal.coe_zero, zero_mul] at h
@[simp] theorem matrixEqZero_37 (x : X) : matrixInProof x 0 = 0 := by
  rw [matrixIdentity]
  exact matrixEqZero_100 x
theorem powEqFinrank (x : X) : idealEqLog x ^ 2 = matrixInProof x x := by
  have h := distEqSubmodule x 0
  simp only [matrixEqZero_37, mul_zero, add_zero, sub_zero] at h
  exact h
@[simp] theorem valueEqZero_655 (t : ℝ≥0) : t • (0 : X) = 0 := by
  calc t • (0 : X) = t • ((0 : ℝ≥0) • (0 : X)) := by rw [zero_smul']
    _ = (t * 0) • (0 : X) := (mul_smul t 0 (0 : X)).symm
    _ = 0 := by rw [mul_zero, zero_smul']
theorem matrixIdentity_90 (t : ℝ≥0) (x y : X) : matrixInProof x (t • y) = t * matrixInProof x y := by
  rw [matrixIdentity x (t • y), matrixIdentity_9, matrixIdentity y x]
theorem lowIdentity (x y : X) : matrixInProof x y = (idealEqLog x ^ 2 + idealEqLog y ^ 2 - dist x y ^ 2) / 2 := by
  have h := distEqSubmodule x y
  rw [powEqFinrank, powEqFinrank]
  linarith
theorem matrixLeMul (x y : X) : |matrixInProof x y| ≤ idealEqLog x * idealEqLog y := by
  have hupImpl : dist x y ≤ idealEqLog x + idealEqLog y := dist_triangle_right x y 0
  have hdownImpl : |idealEqLog x - idealEqLog y| ≤ dist x y := abs_dist_sub_le x y 0
  have hd : 0 ≤ dist x y := dist_nonneg
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  have hy : 0 ≤ idealEqLog y := dist_nonneg
  have hup2 : dist x y ^ 2 ≤ (idealEqLog x + idealEqLog y) ^ 2 := pow_le_pow_left₀ hd hupImpl 2
  have hDistEqBy_31 : (idealEqLog x - idealEqLog y) ^ 2 ≤ dist x y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdownImpl 2
  rw [lowIdentity, abs_le]
  constructor <;> nlinarith
theorem distIdentity (t : ℝ≥0) (x y : X) : dist (t • x) (t • y) = t * dist x y := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hsq : dist (t • x) (t • y) ^ 2 = ((t : ℝ) * dist x y) ^ 2 := by
    rw [mul_pow, distEqSubmodule, distEqSubmodule, matrixIdentity_9, matrixIdentity_9, matrixIdentity_90, matrixIdentity_90, matrixIdentity_9, matrixIdentity_90]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg ht dist_nonneg)).1 hsq
theorem valuationIdentity_3 (t : ℝ≥0) (x : X) : idealEqLog (t • x) = t * idealEqLog x := by
  unfold idealEqLog
  conv_lhs => rw [← valueEqZero_655 (X := X) t]
  exact distIdentity t x 0
theorem distIdentity_41 (s t : ℝ≥0) (x : X) : dist (s • x) (t • x) = |(s : ℝ) - t| * idealEqLog x := by
  have hsq : dist (s • x) (t • x) ^ 2 = (|(s : ℝ) - t| * idealEqLog x) ^ 2 := by
    rw [mul_pow, sq_abs, powEqFinrank, distEqSubmodule]
    simp only [matrixIdentity_9, matrixIdentity_90]
    ring
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).1 hsq
theorem matrixLeDist_5 (x y y' : X) : matrixInProof x y - matrixInProof x y' ≤ idealEqLog x * dist y y' := by
  set d := dist y y'
  set K := matrixInProof y y + 2 * idealEqLog y * d + d ^ 2
  have bound : ∀ t : ℝ≥0, t * (2 * (matrixInProof x y - matrixInProof x y' - idealEqLog x * d)) ≤ K := by
    intro t
    have htriImpl : dist (t • x) y' ≤ dist (t • x) y + d := dist_triangle (t • x) y y'
    have hsq : dist (t • x) y' ^ 2 ≤ (dist (t • x) y + d) ^ 2 := pow_le_pow_left₀ dist_nonneg htriImpl 2
    have hfarImpl : dist (t • x) y ≤ t * idealEqLog x + idealEqLog y :=
      calc dist (t • x) y ≤ idealEqLog (t • x) + idealEqLog y := dist_triangle_right _ _ _
        _ = t * idealEqLog x + idealEqLog y := by rw [valuationIdentity_3]
    have hd : 0 ≤ d := dist_nonneg
    have hy' : 0 ≤ matrixInProof y' y' := by rw [← powEqFinrank]; positivity
    have hmul : dist (t • x) y * d ≤ (t * idealEqLog x + idealEqLog y) * d := mul_le_mul_of_nonneg_right hfarImpl hd
    rw [add_sq, distEqSubmodule (t • x) y, distEqSubmodule (t • x) y', matrixIdentity_9 t x y, matrixIdentity_9 t x y'] at hsq
    nlinarith
  by_contra hlt
  have hpos : 0 < 2 * (matrixInProof x y - matrixInProof x y' - idealEqLog x * d) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (2 * (matrixInProof x y - matrixInProof x y' - idealEqLog x * d)))
  rw [div_lt_iff₀ hpos] at hn
  have := bound n
  push_cast at this
  linarith
theorem distBound_201 (x x' y y' : X) : dist (x ⊞ y) (x' ⊞ y') ≤ dist x x' + dist y y' := by
  have h1 : dist (x ⊞ y) (x' ⊞ y) ≤ dist x x' := by
    rw [boxMidIdentityEq x y, boxMidIdentityEq x' y]
    exact hDistBound_8 y x x'
  have h2 : dist (x' ⊞ y) (x' ⊞ y') ≤ dist y y' := hDistBound_8 x' y y'
  linarith [dist_triangle (x ⊞ y) (x' ⊞ y) (x' ⊞ y')]
theorem distBound_71 (x y : X) : dist x (x ⊞ y) ≤ idealEqLog y := by
  have h := hDistBound_8 x 0 y
  rw [boxEqTop, dist_comm (0 : X) y] at h
  exact h
theorem distBound_5 (z x y : X) : dist z ((1 / 2 : ℝ≥0) • (x ⊞ y)) ^ 2 ≤
    (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 := by
  have prodMulDistribHprod := hMatrixBound_8 z x y
  simp only [distEqSubmodule, matrixIdentity_9, matrixIdentity_90, hMatrixIdentity]
  push_cast
  nlinarith
theorem continuousGtMatrix : Continuous fun p : X × X => matrixInProof p.1 p.2 := by
  have h : (fun p : X × X => matrixInProof p.1 p.2) = fun p => (idealEqLog p.1 ^ 2 + idealEqLog p.2 ^ 2 - dist p.1 p.2 ^ 2) / 2 := by
    funext p
    exact lowIdentity p.1 p.2
  rw [h]
  fun_prop
theorem continuousGt : Continuous fun p : X × X => p.1 ⊞ p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun q : X × X => dist q.1 p.1 + dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : X × X => dist q.1 p.1 + dist q.2 p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) (fun q => distBound_201 q.1 p.1 q.2 p.2) hlim
theorem continuousGe_3 : Continuous fun p : ℝ≥0 × X => p.1 • p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ q : ℝ≥0 × X, dist (q.1 • q.2) (p.1 • p.2) ≤ q.1 * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2 := by
    intro q
    have := dist_triangle (q.1 • q.2) (q.1 • p.2) (p.1 • p.2)
    rwa [distIdentity, distIdentity_41] at this
  have hlim : Tendsto (fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous fun q : ℝ≥0 × X => (q.1 : ℝ) * dist q.2 p.2 + |(q.1 : ℝ) - p.1| * idealEqLog p.2 := by fun_prop
    simpa using hc.tendsto p
  exact squeeze_zero (fun _ => dist_nonneg) hle hlim
end MetricSpaceZeroMulActionCombClass

structure CombAddIdentityMatrixCombData (X : Type*) [MetricSpaceZeroMulActionCombClass X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  addIdentity_7 : ∀ a b, comb (a + b) = comb a ⊞ comb b
  spanIdentityEq : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  matrixIdentity_95 : ∀ a b, matrixInProof (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

namespace CombAddIdentityMatrixCombData
variable {X : Type*} [MetricSpaceZeroMulActionCombClass X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : CombAddIdentityMatrixCombData X ι Γ)
theorem combEqZero : c.comb 0 = 0 := by
  have h := c.spanIdentityEq 0 0
  rw [zero_smul, MetricSpaceZeroMulActionCombClass.zero_smul'] at h
  exact h
theorem distEqSum (a b : ι → ℝ≥0) :
    dist (c.comb a) (c.comb b) ^ 2 = ∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j) := by
  have hsym : 2 * matrixInProof (c.comb a) (c.comb b) = matrixInProof (c.comb a) (c.comb b) + matrixInProof (c.comb b) (c.comb a) := by
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity (c.comb b) (c.comb a)]
    ring
  rw [MetricSpaceZeroMulActionCombClass.distEqSubmodule, hsym]
  simp only [c.matrixIdentity_95, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem continuousComb : Continuous c.comb := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hform : (fun a => dist (c.comb a) (c.comb b)) =
      fun a => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by
    funext a
    rw [← c.distEqSum, Real.sqrt_sq dist_nonneg]
  rw [hform]
  have hc : Continuous fun a : ι → ℝ≥0 => √(∑ i, ∑ j, ((a i : ℝ) - b i) * Γ i j * (a j - b j)) := by fun_prop
  simpa using hc.tendsto b
theorem matrixIdentity_293 {κ : Type*} [Fintype κ] (b : κ → ℝ≥0) (e : κ → ι → ℝ≥0) (a : ι → ℝ≥0) :
    matrixInProof (c.comb (∑ k, b k • e k)) (c.comb a) = ∑ k, b k * matrixInProof (c.comb (e k)) (c.comb a) := by
  simp only [c.matrixIdentity_95, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_sum, NNReal.coe_mul,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
theorem combIdentity {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → ι → ℝ≥0) :
    ∃ c' : CombAddIdentityMatrixCombData X κ fun k l => matrixInProof (c.comb (e k)) (c.comb (e l)),
      (∀ b, c'.comb b = c.comb (∑ k, b k • e k)) ∧ ∀ k, c'.comb (Pi.single k 1) = c.comb (e k) := by
  have haddImpl : ∀ a b : κ → ℝ≥0, c.comb (∑ k, (a + b) k • e k : ι → ℝ≥0) = c.comb (∑ k, a k • e k : ι → ℝ≥0) ⊞ c.comb (∑ k, b k • e k : ι → ℝ≥0) := by
    intro a b
    rw [← c.addIdentity_7]
    congr 1
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hsmulImpl : ∀ (t : ℝ≥0) (a : κ → ℝ≥0), c.comb (∑ k, (t • a) k • e k : ι → ℝ≥0) = t • c.comb (∑ k, a k • e k : ι → ℝ≥0) := by
    intro t a
    rw [← c.spanIdentityEq]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hip : ∀ a b : κ → ℝ≥0, matrixInProof (c.comb (∑ k, a k • e k : ι → ℝ≥0)) (c.comb (∑ k, b k • e k : ι → ℝ≥0)) =
      ∑ k, ∑ l, (a k : ℝ) * matrixInProof (c.comb (e k)) (c.comb (e l)) * b l := by
    intro a b
    rw [c.matrixIdentity_293]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity, c.matrixIdentity_293, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MetricSpaceZeroMulActionCombClass.matrixIdentity]
    ring
  refine ⟨⟨fun b => c.comb (∑ k, b k • e k : ι → ℝ≥0), haddImpl, hsmulImpl, hip⟩, fun _ => rfl, fun k => ?_⟩
  simp [Pi.single_apply]
end CombAddIdentityMatrixCombData

end ArithmeticProofFramework.Ultralimits
