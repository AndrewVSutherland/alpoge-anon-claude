module

public import P.Framework.SubmoduleSystems.CAT0Geometry.IsClosedConvexNonempty
public import P.Framework.SubmoduleSystems.CAT0Geometry.LeOfSqLeSqInterLeft

@[expose] public section

open Filter Topology Set
namespace ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
variable {X : Type*} [MetricSpace X] [IsCompleteCAT0 X]

private theorem subMemIcc {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩

theorem distCondition_3 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : DistCondition_3 x y t (geodesicPoint x y t) :=
  fun z => dist_sq_geodesicPoint_le x y z ht

theorem latticeIffDen : (1 / 2 : ℝ) ∈ Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩

theorem distIdentity_13 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist x (geodesicPoint x y t) = t * dist x y := (distCondition_3 x y ht).left ht

theorem distIdentity_16 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) y = (1 - t) * dist x y := (distCondition_3 x y ht).right ht

theorem distIdentity_109 (x y : X) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPoint x y s) (geodesicPoint x y t) = |s - t| * dist x y :=
  (distCondition_3 x y hs).distIdentity_11 (distCondition_3 x y ht) hs ht

theorem pIdentity {x y p : X} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = geodesicPoint x y t := by
  have h := dist_sq_geodesicPoint_le x y p ht
  rw [dist_comm p x] at h
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₁ 2) (sub_nonneg.2 ht.2)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h₂ 2) ht.1
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := p) (y := geodesicPoint x y t)])

theorem xIdentity_64 (x y : X) : geodesicPoint x y 0 = x :=
  (pIdentity ⟨le_rfl, zero_le_one⟩ (by simp) (by simp)).symm

theorem subIdentity_58 (x y : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : geodesicPoint x y t = geodesicPoint y x (1 - t) :=
  pIdentity (subMemIcc ht)
    (le_of_eq (by rw [dist_comm y, distIdentity_16 x y ht, dist_comm y x]))
    (le_of_eq (by rw [dist_comm _ x, distIdentity_13 x y ht, sub_sub_cancel, dist_comm y x]))

theorem midIdentity_2 (x y : X) : mid x y = mid y x := by
  show geodesicPoint x y (1 / 2) = geodesicPoint y x (1 / 2)
  rw [subIdentity_58 x y latticeIffDen]; norm_num

theorem distBound_20 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  (dist_sq_geodesicPoint_le x y z latticeIffDen).trans_eq (by ring)

theorem addMemIcc {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * r + t * s ∈ Icc (0:ℝ) 1 :=
  ⟨by nlinarith [hr.1, hs.1, ht.1, ht.2], by nlinarith [hr.2, hs.2, ht.1, ht.2]⟩

theorem addIdentity_251 (x y : X) {r s t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : geodesicPoint (geodesicPoint x y r) (geodesicPoint x y s) t = geodesicPoint x y ((1 - t) * r + t * s) := by
  have h1 := dist_sq_geodesicPoint_le (geodesicPoint x y r) (geodesicPoint x y s) x ht
  have h2 := dist_sq_geodesicPoint_le (geodesicPoint x y r) (geodesicPoint x y s) y ht
  simp only [distIdentity_109 x y hr hs, mul_pow, sq_abs, distIdentity_13 x y hr,
    distIdentity_13 x y hs, dist_comm y, distIdentity_16 x y hr, distIdentity_16 x y hs] at h1 h2
  have hu := addMemIcc hr hs ht
  refine pIdentity hu (by nlinarith [mul_nonneg hu.1 (dist_nonneg (x := x) (y := y))]) ?_
  nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (dist_nonneg (x := x) (y := y))]

theorem iccDistEq {Y : Type*} [MetricSpace Y] [IsCompleteCAT0 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f (geodesicPoint x y t) = geodesicPoint (f x) (f y) t :=
  pIdentity ht ((hf.dist_le_mul _ _).trans (by simp [distIdentity_13 x y ht, h]))
    ((hf.dist_le_mul _ _).trans (by simp [distIdentity_16 x y ht, h]))

theorem distBound_170 (x y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) (geodesicPoint x y' t) ≤ t * dist y y' := by
  have h1 := dist_sq_geodesicPoint_le x y (geodesicPoint x y' t) ht
  have h2 := dist_sq_geodesicPoint_le x y' y ht
  rw [dist_comm (geodesicPoint x y' t) x, distIdentity_13 x y' ht, dist_comm (geodesicPoint x y' t) y] at h1
  rw [dist_comm y x] at h2
  rw [dist_comm]
  nlinarith [mul_le_mul_of_nonneg_left h2 ht.1, mul_nonneg ht.1 (dist_nonneg (x := y) (y := y')),
    dist_nonneg (x := geodesicPoint x y' t) (y := geodesicPoint x y t)]

theorem distBound_39 (x y x' y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (geodesicPoint x y t) (geodesicPoint x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' := by
  have h := distBound_170 y' x x' (subMemIcc ht)
  rw [← subIdentity_58 x y' ht, ← subIdentity_58 x' y' ht] at h
  linarith [dist_triangle (geodesicPoint x y t) (geodesicPoint x y' t) (geodesicPoint x' y' t), distBound_170 x y y' ht]

theorem tendstoGt_7 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hτ : τ ∈ Icc (0:ℝ) 1) : Tendsto (fun i => geodesicPoint (x i) (y i) (t i)) l (𝓝 (geodesicPoint a b τ)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx hy ht ⊢
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_)
    (g := fun i => dist (x i) a + dist (y i) b + |t i - τ| * dist a b) ?_
  · nlinarith [dist_triangle (geodesicPoint (x i) (y i) (t i)) (geodesicPoint a b (t i)) (geodesicPoint a b τ), (h i).1,
      (h i).2, distBound_39 (x i) (y i) a b (h i), distIdentity_109 a b (h i) hτ,
      dist_nonneg (x := x i) (y := a), dist_nonneg (x := y i) (y := b)]
  · simpa [Real.dist_eq] using (hx.add hy).add (ht.mul_const (dist a b))

theorem distBound_190 (x x' y y' : X) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t * (1 - t) * (dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2)
      ≤ (1 - t) ^ 2 * dist x x' ^ 2 + t ^ 2 * dist y y' ^ 2 := by
  have hm1 := dist_sq_geodesicPoint_le x' y x ht
  have hm2Impl := dist_sq_geodesicPoint_le x' y y' ht
  rw [dist_comm y' x', dist_comm y' y] at hm2Impl
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle_right x y' (geodesicPoint x' y t)) 2
  have ht0Impl : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
  nlinarith [mul_le_mul_of_nonneg_left hsq ht0Impl, mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hm2Impl ht.1,
    sq_nonneg ((1 - t) * dist x (geodesicPoint x' y t) - t * dist y' (geodesicPoint x' y t))]

theorem distBound_43 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 := by
  have h := distBound_190 a b d c latticeIffDen
  rw [dist_comm a d, dist_comm d c] at h
  linarith

theorem distBound_4 (x x' y y' : X) : dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' := by
  rcases eq_or_ne x x' with rfl | hA
  · simp
  rcases eq_or_ne y y' with rfl | hB
  · simp
  have hA := dist_pos.2 hA
  have hB := dist_pos.2 hB
  have hs : 0 < dist x x' + dist y y' := by positivity
  have h := distBound_190 x x' y y' (t := dist x x' / (dist x x' + dist y y'))
    ⟨by positivity, (div_le_one hs).2 (by linarith)⟩
  rw [one_sub_div hs.ne', add_sub_cancel_left] at h
  field_simp at h
  nlinarith [mul_pos (mul_pos hA hB) (pow_pos hs 2)]

end ArithmeticProofFramework.IsCompleteCAT0.MetricSpaceMidTheory
