module
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.RadialMetricAction

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distBound_277 (x y z : X) :
    dist z (IsCompleteCAT0.mid x y) ^ 2 ≤ dist z x ^ 2 / 2 + dist z y ^ 2 / 2 - dist x y ^ 2 / 4 := by
  have h := IsCompleteCAT0.dist_sq_geodesicPoint_le x y z (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  have e : IsCompleteCAT0.mid x y = IsCompleteCAT0.geodesicPoint x y (1 / 2) := rfl
  rw [e]
  linarith

theorem distBound_296 (x y : X) : dist x (IsCompleteCAT0.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := distBound_277 x y x
  rw [dist_self] at h
  linarith

theorem distBound_288 (x y : X) : dist y (IsCompleteCAT0.mid x y) ^ 2 ≤ dist x y ^ 2 / 4 := by
  have h := distBound_277 x y y
  rw [dist_self, dist_comm y x] at h
  linarith

theorem distBound_301 (x y a b : X) :
    dist x b ^ 2 + dist y a ^ 2 ≤ dist x a ^ 2 + dist y b ^ 2 + 2 * dist x y * dist a b := by
  have h := matrixLeDist_3 x y a b
  have e1 := integrableOnEqIoi x a
  have e2 := integrableOnEqIoi y a
  have e3Impl := integrableOnEqIoi x b
  have e4 := integrableOnEqIoi y b
  linarith

theorem midIdentity_11 (x y : X) : x ⊞₂ y = IsCompleteCAT0.mid ((2 : ℝ≥0) • x) ((2 : ℝ≥0) • y) := by
  rw [midIdentity, ← boxIdentity, smul_smul]
  norm_num

theorem distBound_266 {A B F x y S : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F)
    (hS : S = A ⊞₂ B) : dist (x ⊞₂ y) (S ⊞₂ (2 * r) • F) ^ 2 ≤ dist A B ^ 2 - dist x y ^ 2 := by
  have casesZero : radius x ^ 2 = radius A ^ 2 + r ^ 2 * radius F ^ 2 + 2 * r * conePairing A F := by
    rw [hx, powEqMatrix, valuationIdentity_3, matrixIdentity_2]; ring
  have ny : radius y ^ 2 = radius B ^ 2 + r ^ 2 * radius F ^ 2 + 2 * r * conePairing B F := by
    rw [hy, powEqMatrix, valuationIdentity_3, matrixIdentity_2]; ring
  have boxSubmoduleZMod : radius S ^ 2 = radius A ^ 2 + radius B ^ 2 + 2 * conePairing A B := by rw [hS, powEqMatrix]
  have nu := powEqMatrix x y
  have normedFieldEqNorm : radius (S ⊞₂ (2 * r) • F) ^ 2 = radius S ^ 2 + 4 * r ^ 2 * radius F ^ 2 + 4 * r * conePairing S F := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2]; push_cast; ring
  have duv := integrableOnEqIoi (x ⊞₂ y) (S ⊞₂ (2 * r) • F)
  have hMid_3 := integrableOnEqIoi x y
  have hNatDegreeMulIdentity := integrableOnEqIoi A B
  have p1 := matrixBound (x ⊞₂ y) S ((2 * r) • F)
  rw [matrixIdentity_2] at p1
  push_cast at p1
  have p2 := matrixBound S x y
  have p3Impl := matrixBound S A (r • F)
  rw [matrixIdentity_2, ← hx] at p3Impl
  have primrecGtPair := matrixBound S B (r • F)
  rw [matrixIdentity_2, ← hy] at primrecGtPair
  have primrecGt := matrixBound A A B
  rw [← hS, matrixEqPow] at primrecGt
  have mulVecAddMulVecSmul := matrixBound B A B
  rw [← hS, matrixEqPow] at mulVecAddMulVecSmul
  have baseInProof := matrixBound F x y
  rw [matrixIdentity F (x ⊞₂ y)] at baseInProof
  have powBoundInProof_23 := matrixBound F A (r • F)
  rw [matrixIdentity_2, matrixEqPow, ← hx, matrixIdentity F A] at powBoundInProof_23
  have hSqrtEqMulNonneg_2 := matrixBound F B (r • F)
  rw [matrixIdentity_2, matrixEqPow, ← hy, matrixIdentity F B] at hSqrtEqMulNonneg_2
  have hr : (0 : ℝ) ≤ r := r.2
  have hSubmoduleIdentity_4 := mul_le_mul_of_nonneg_left (le_trans (add_le_add powBoundInProof_23 hSqrtEqMulNonneg_2) baseInProof) (by positivity : (0 : ℝ) ≤ 2 * r)
  have c1 := matrixIdentity (x ⊞₂ y) S
  have c3Impl := matrixIdentity A S
  have ofNatCond := matrixIdentity B S
  have ofNatCond_2 := matrixIdentity B A
  linarith

theorem distIdentity_163 (A B F : X) (r : ℝ≥0) :
    dist ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) ^ 2 =
      (dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) ^ 2 + dist ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) ^ 2) / 2 -
        dist A B ^ 2 - 4 * r * (conePairing (A ⊞₂ B) F - conePairing A F - conePairing B F) := by
  have d1 := integrableOnEqIoi ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B)
  have d2 := integrableOnEqIoi ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F))
  have d3 := integrableOnEqIoi ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F))
  have mulLePow := integrableOnEqIoi A B
  have n1 : radius ((2 : ℝ≥0) • (r • F)) = 2 * r * radius F := by rw [valuationIdentity_3, valuationIdentity_3]; push_cast; ring
  have n2Impl : radius ((2 : ℝ≥0) • A) = 2 * radius A := by rw [valuationIdentity_3]; push_cast; ring
  have toNNRealSubmodule : radius ((2 : ℝ≥0) • B) = 2 * radius B := by rw [valuationIdentity_3]; push_cast; ring
  have powBoundInProof_3 := powEqMatrix A B
  have i1Impl : conePairing ((2 : ℝ≥0) • (r • F)) (A ⊞₂ B) = 2 * r * conePairing (A ⊞₂ B) F := by
    rw [matrixIdentity_4, matrixIdentity_4, matrixIdentity F]; push_cast; ring
  have i2Impl : conePairing ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • (r • F)) = 4 * r * conePairing A F := by
    rw [matrixIdentity_9, matrixIdentity_2]; push_cast; ring
  have i3Impl : conePairing ((2 : ℝ≥0) • B) ((2 : ℝ≥0) • (r • F)) = 4 * r * conePairing B F := by
    rw [matrixIdentity_9, matrixIdentity_2]; push_cast; ring
  rw [n1, powBoundInProof_3, i1Impl] at d1
  rw [n2Impl, n1, i2Impl] at d2
  rw [toNNRealSubmodule, n1, i3Impl] at d3
  rw [d1, d2, d3]
  linarith

theorem distBound_310 {a b f x y S : X} (hx : x = IsCompleteCAT0.mid a f) (hy : y = IsCompleteCAT0.mid b f)
    (hS : S = IsCompleteCAT0.mid a b) :
    dist f S ^ 2 ≤ (dist a f ^ 2 + dist b f ^ 2) / 2 + dist x y * dist a b - dist a b ^ 2 / 2 - dist x y ^ 2 := by
  have h1 := distBound_277 x y f
  have h2 := distBound_288 a f
  rw [← hx] at h2
  have h3 := distBound_288 b f
  rw [← hy] at h3
  have h4 := distBound_277 x y S
  rw [dist_comm S x, dist_comm S y] at h4
  have h5 := distBound_277 a b x
  rw [← hS] at h5
  have h6Impl := distBound_277 a b y
  rw [← hS] at h6Impl
  have h7 := distBound_296 a f
  rw [← hx, dist_comm a x] at h7
  have h8Impl := distBound_296 b f
  rw [← hy, dist_comm b y] at h8Impl
  have h9Impl := distBound_301 x y a b
  have h10Impl := dist_triangle f (IsCompleteCAT0.mid x y) S
  rw [dist_comm (IsCompleteCAT0.mid x y) S] at h10Impl
  have h11Impl := pow_le_pow_left₀ dist_nonneg h10Impl 2
  have h12 := sq_nonneg (dist f (IsCompleteCAT0.mid x y) - dist S (IsCompleteCAT0.mid x y))
  nlinarith

theorem distLeMatrix_20 {A B F x y : X} {r : ℝ≥0} (hx : x = A ⊞₂ r • F) (hy : y = B ⊞₂ r • F) :
    (dist A B - dist x y) ^ 2 ≤ 4 * r * (conePairing (A ⊞₂ B) F - conePairing A F - conePairing B F) := by
  have key := distBound_310 (hx.trans (midIdentity_11 A (r • F))) (hy.trans (midIdentity_11 B (r • F)))
    (midIdentity_11 A B)
  have hPointSubmoduleIdentity_2 := distIdentity_163 A B F r
  have hDistIdentity_8 : dist ((2 : ℝ≥0) • A) ((2 : ℝ≥0) • B) = 2 * dist A B := by rw [RadialMetricAction.distIdentity]; push_cast; ring
  rw [hDistIdentity_8] at key
  nlinarith

theorem powLeMul_51 {c D t : ℝ} (hD0 : 0 ≤ D) (hDrestrict : D ≤ c) (h : (c - D) ^ 2 ≤ 4 * t) :
    c ^ 2 - D ^ 2 ≤ 4 * c * √t := by
  have ht : 0 ≤ t := by nlinarith [sq_nonneg (c - D)]
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  have h1 : c - D ≤ 2 * √t := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < c - D + 2 * √t)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ c + D),
    mul_le_mul_of_nonneg_left (by linarith : c + D ≤ 2 * c) (by linarith : (0 : ℝ) ≤ 2 * √t)]

theorem distBound_244 (A B F : X) (r : ℝ≥0) :
    dist ((A ⊞₂ r • F) ⊞₂ (B ⊞₂ r • F)) ((A ⊞₂ B) ⊞₂ (2 * r) • F) ^ 2 ≤
      4 * dist A B * √(r * (conePairing (A ⊞₂ B) F - conePairing A F - conePairing B F)) := by
  have h1 := distBound_266 (A := A) (B := B) (F := F) (r := r) rfl rfl rfl
  have h2 := distLeMatrix_20 (A := A) (B := B) (F := F) (r := r) (x := A ⊞₂ r • F) (y := B ⊞₂ r • F) rfl rfl
  have hD : dist (A ⊞₂ r • F) (B ⊞₂ r • F) ≤ dist A B := by
    have h := distBound A (r • F) B (r • F)
    rwa [dist_self, add_zero] at h
  refine h1.trans (powLeMul_51 dist_nonneg hD ?_)
  linarith

end ZeroFreeHalfPlane
