module

public import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
open IsCompleteCAT0

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem latticeIffDen : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num

private lemma toNNRealGe (x y : X) : x ⊞₂ y = (2 : ℝ≥0) • geodesicPoint x y (1 / 2) := rfl

theorem boxMidIdentityEq (x y : X) : x ⊞₂ y = y ⊞₂ x :=
  congrArg ((2 : ℝ≥0) • ·) (midIdentity_2 x y)

theorem matrixBound (z x y : X) : conePairing z x + conePairing z y ≤ conePairing z (x ⊞₂ y) := by
  have := matrixInProof_147 z x y (1 / 2) latticeIffDen
  rw [toNNRealGe, matrixIdentity_2]; push_cast; linarith

theorem powEqMatrix (x y : X) : radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 + 2 * conePairing x y := by
  rw [toNNRealGe, valuationIdentity_3, mul_pow, powEqMatrix_5 x y latticeIffDen]; push_cast; ring

theorem distBound (x y x' y' : X) : dist (x ⊞₂ y) (x' ⊞₂ y') ≤ dist x x' + dist y y' := by
  have := dist_geodesicPoint_le x y x' y' latticeIffDen
  rw [toNNRealGe, toNNRealGe, RadialMetricAction.dist_smul_eq_mul]; push_cast; linarith

theorem matrixIdentity_31 (x y : X) : conePairing x (x ⊞₂ y) = radius x ^ 2 + conePairing x y := by
  have e := integrableOnEqIoi x (geodesicPoint x y (1 / 2))
  rw [distIdentity_13 x y latticeIffDen] at e
  rw [toNNRealGe, matrixIdentity_2]; push_cast
  linarith [powEqMatrix_5 x y latticeIffDen, integrableOnEqIoi x y]

theorem distIdentity_4 (x y : X) : dist x (x ⊞₂ y) = radius y := by
  have e := integrableOnEqIoi x (x ⊞₂ y)
  rw [powEqMatrix, matrixIdentity_31] at e
  exact (sq_eq_sq₀ dist_nonneg (valueNonneg y)).1 (by linarith)

theorem matrixLeDist_3 (x x' y y' : X) :
    conePairing x y - conePairing x' y - conePairing x y' + conePairing x' y' ≤ dist x x' * dist y y' := by
  linarith [IsCompleteCAT0.distBound_4 x x' y y', integrableOnEqIoi x y, integrableOnEqIoi x' y, integrableOnEqIoi x y',
    integrableOnEqIoi x' y']

theorem continuousGt : Continuous fun p : X × X => p.1 ⊞₂ p.2 := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q => ?_).continuous
  rw [Prod.dist_eq]; push_cast
  linarith [distBound p.1 p.2 q.1 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
    le_max_right (dist p.1 q.1) (dist p.2 q.2)]

theorem wIdentity_19 {w x y : X} (h : radius w ^ 2 ≤ radius (x ⊞₂ y) ^ 2)
    (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) :
    w = x ⊞₂ y :=
  xEqY (by linarith [matrixBound w x y])

theorem wIdentity {w x y : X} (h : radius w ≤ radius (x ⊞₂ y))
    (h' : radius (x ⊞₂ y) ^ 2 ≤ conePairing w x + conePairing w y) : w = x ⊞₂ y :=
  wIdentity_19 (pow_le_pow_left₀ (valueNonneg w) h 2) h'

theorem boxIdentity (a : ℝ≥0) (x y : X) : a • (x ⊞₂ y) = a • x ⊞₂ a • y := by
  rw [toNNRealGe, toNNRealGe, ← ZeroSmulMetricSpaceTheory.isometrySmulClosureEq a x y latticeIffDen, smul_smul, smul_smul, mul_comm]

theorem addIdentity_5 (a b : ℝ≥0) (x : X) : a • x ⊞₂ b • x = (a + b) • x := by
  have h := pIdentityLeOfEqEq x (a := a) (b := b) (c := (a + b) / 2) latticeIffDen (by push_cast; ring)
  rw [toNNRealGe, h, smul_smul]
  congr 1; ext; push_cast; ring

theorem boxEqTop (x : X) : x ⊞₂ 0 = x := by
  have := addIdentity_5 (1 : ℝ≥0) 0 x
  rwa [one_smul, RadialMetricAction.zero_smul', add_zero, one_smul] at this

theorem toNNRealIdentity_2 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    geodesicPoint x y t = (1 - t).toNNReal • x ⊞₂ t.toNNReal • y := by
  have ha : ((1 - t).toNNReal : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.2 ht.2)
  have hb : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
  set a := (1 - t).toNNReal
  set b := t.toNNReal
  have hx := matrixBound x (a • x) (b • y)
  have hy := matrixBound y (a • x) (b • y)
  have hp := powEqMatrix (a • x) (b • y)
  rw [matrixIdentity_2, matrixIdentity_2, matrixEqPow, ha, hb] at hx
  rw [matrixIdentity_2, matrixIdentity_2, matrixEqPow, matrixIdentity y x, ha, hb] at hy
  rw [valuationIdentity_3, valuationIdentity_3, matrixIdentity_9, ha, hb] at hp
  apply xEqY
  rw [powEqMatrix_5 x y ht, hp, matrixIdentity (geodesicPoint x y t)]
  have hg := matrixInProof_147 (a • x ⊞₂ b • y) x y t ht
  rw [matrixIdentity _ x, matrixIdentity _ y] at hg
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left hy ht.1]

theorem matrixIdentity_306 (V x : X) (s : ℝ≥0) : conePairing V (x ⊞₂ s • V) = conePairing V x + s * radius V ^ 2 := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [RadialMetricAction.zero_smul', boxEqTop]
  have h := matrixIdentity_31 (s • V) x
  rw [boxMidIdentityEq (s • V) x, matrixIdentity_4, matrixIdentity_4, valuationIdentity_3] at h
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 hs)
  linear_combination h

theorem addIdentity_100 (V x : X) (s r : ℝ≥0) : x ⊞₂ s • V ⊞₂ r • V = x ⊞₂ (s + r) • V := by
  have h := matrixBound x (x ⊞₂ s • V) (r • V)
  rw [matrixIdentity_31, matrixIdentity x (x ⊞₂ s • V ⊞₂ r • V)] at h
  apply wIdentity_19 <;>
    simp only [powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity _ V, matrixIdentity_306] at h ⊢ <;>
    push_cast <;> linarith

theorem antitoneGeDist (V x y : X) :
    Antitone fun t : ℝ≥0 => dist (x ⊞₂ t • V) (y ⊞₂ t • V) := by
  intro s t hst
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  simp only
  rw [← addIdentity_100, ← addIdentity_100]
  simpa using distBound (x ⊞₂ s • V) (u • V) (y ⊞₂ s • V) (u • V)

theorem rangeLeMatrix (z : X) (x : ℕ → X) (n : ℕ) :
    ∑ i ∈ Finset.range n, conePairing z (x i) ≤ conePairing z (succBoxMem x n) := by
  induction n with
  | zero => simp [RadialMetricAction.succBoxMem, matrixEqZero]
  | succ n ih =>
    rw [Finset.sum_range_succ, RadialMetricAction.succBoxMem]
    linarith [matrixBound z (succBoxMem x n) (x n)]

theorem addIdentity_52 (x : ℕ → X) (n : ℕ) :
    distLimUnder x n = ((n : ℝ≥0) + 1)⁻¹ • succBoxMem x (n + 1) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, inv_one, one_smul]
    show x 0 = (0 : X) ⊞₂ x 0
    rw [boxMidIdentityEq, boxEqTop]
  | succ n ih =>
    have hτ : 1 / ((n : ℝ) + 2) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
    have e1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal * ((n : ℝ≥0) + 1)⁻¹ =
        (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (sub_nonneg.2 hτ.2)]
      push_cast; field_simp; ring
    have e2 : (1 / ((n : ℝ) + 2)).toNNReal = (((n + 1 : ℕ) : ℝ≥0) + 1)⁻¹ := by
      ext
      rw [Real.coe_toNNReal _ hτ.1]
      push_cast; ring
    rw [IsCompleteCAT0.distLimUnder, ih, toNNRealIdentity_2 _ _ hτ, smul_smul, e1, e2, ← boxIdentity]
    rfl

section Flat
variable {K : Set X} {x y z : X}

theorem boxMatrixIdentityEq (h : SmulBoxMatrixInfixlData K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have key : ∀ c ∈ K, conePairing c (x ⊞₂ y ⊞₂ z) = conePairing c (x ⊞₂ (y ⊞₂ z)) := fun c hc => by
    rw [h.add _ (h.box _ hx _ hy) _ hz c hc, h.add _ hx _ (h.box _ hy _ hz) c hc,
      h.add _ hx _ hy c hc, h.add _ hy _ hz c hc]; ring
  have h1 := key _ (h.box _ (h.box _ hx _ hy) _ hz)
  have h2 := key _ (h.box _ hx _ (h.box _ hy _ hz))
  rw [matrixEqPow] at h1
  rw [matrixEqPow, matrixIdentity] at h2
  exact xEqY (by linarith)

end Flat

end ArithmeticProofFramework.RadialMetricAction.ZeroSmulMetricSpaceTheory
