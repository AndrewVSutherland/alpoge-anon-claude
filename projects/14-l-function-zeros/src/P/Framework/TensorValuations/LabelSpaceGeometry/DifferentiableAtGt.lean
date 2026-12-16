module

public import P.Framework.TensorValuations.LabelSpaceGeometry.FlatHG

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type}

theorem addBoundEq (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d x w = F.d y w := by
  linarith [F.addBound_12 x y w, F.addBound_12 y x w, F.orCommEq x y]

theorem convexIccEq (F : TensorValuation P) {x y : P} (h : F.d x y = 0) (w : P) : F.d w x = F.d w y := by
  rw [F.orCommEq w x, F.orCommEq w y, addBoundEq F h]

theorem bBound_3 (F : TensorValuation P) {x y : P} {b : ℝ} (hb : 0 ≤ b) (h : F.d x y ^ 2 ≤ b ^ 2) :
    F.d x y ≤ b :=
  (pow_le_pow_iff_left₀ (F.valueNonneg_14 x y) hb two_ne_zero).1 h

theorem addBound_157 (F : TensorValuation P) {x v c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : F.d x c = r * F.d x v)
    (h₂ : F.d c v = (1 - r) * F.d x v) (z : P) : F.d c z ≤ (1 - r) * F.d x z + r * F.d v z := by
  have h1 := F.addBound_12 x v z
  have h2 := F.addBound_12 v x z
  have hab : (F.d x z - F.d v z) ^ 2 ≤ F.d x v ^ 2 := by
    nlinarith [F.orCommEq v x, F.valueNonneg_14 x v]
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  refine bBound_3 F (by nlinarith [F.valueNonneg_14 x z, F.valueNonneg_14 v z, hr.1]) ?_
  nlinarith [F.distBound_5 hr h₁ h₂ z, mul_nonneg (mul_nonneg hr.1 hr') (sub_nonneg.2 hab)]

variable (G : IccMaxData P)

theorem mulIdentity_108 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d p (G.aMemIntermediateField p q r) = r * G.d p q :=
  (G.hIccEqMul p q r hr).1

theorem mulIdentity_118 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) q = (1 - r) * G.d p q :=
  (G.hIccEqMul p q r hr).2

theorem leftMemIccZeroLeOneEq (p q : P) : G.d (G.aMemIntermediateField p q 0) p = 0 := by
  rw [G.orCommEq, mulIdentity_108 G p q ⟨le_rfl, zero_le_one⟩, zero_mul]

theorem powBoundInProof_171 (p q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (z : P) :
    G.d (G.aMemIntermediateField p q r) z ^ 2 ≤
      (1 - r) * G.d p z ^ 2 + r * G.d q z ^ 2 - r * (1 - r) * G.d p q ^ 2 :=
  G.distBound_5 hr (mulIdentity_108 G p q hr) (mulIdentity_118 G p q hr) z

theorem valueEqZero_238 {p q c : P} {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h₁ : G.d p c ≤ r * G.d p q)
    (h₂ : G.d c q ≤ (1 - r) * G.d p q) : G.d c (G.aMemIntermediateField p q r) = 0 := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have s₁ := pow_le_pow_left₀ (G.valueNonneg_14 p c) h₁ 2
  have s₂ := pow_le_pow_left₀ (G.valueNonneg_14 c q) h₂ 2
  have h := powBoundInProof_171 G p q hr c
  rw [G.orCommEq q c] at h
  rw [G.orCommEq]
  nlinarith [mul_le_mul_of_nonneg_left s₁ hr', mul_le_mul_of_nonneg_left s₂ hr.1,
    G.valueNonneg_14 (G.aMemIntermediateField p q r) c]

theorem mulIdentity_52 (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q s) = |r - s| * G.d p q := by
  have h := powBoundInProof_171 G p q hr (G.aMemIntermediateField p q s)
  rw [mulIdentity_108 G p q hs, G.orCommEq q, mulIdentity_118 G p q hs] at h
  refine le_antisymm (bBound_3 _ (mul_nonneg (abs_nonneg _) (G.valueNonneg_14 p q)) ?_) ?_
  · rw [mul_pow, sq_abs]
    linarith
  · rw [← abs_of_nonneg (G.valueNonneg_14 p q), ← abs_mul, sub_mul,
      ← mulIdentity_108 G p q hr, ← mulIdentity_108 G p q hs]
    have := G.addBound_12 p (G.aMemIntermediateField p q s) (G.aMemIntermediateField p q r)
    have := G.addBound_12 p (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q s)
    have := G.orCommEq (G.aMemIntermediateField p q s) (G.aMemIntermediateField p q r)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem mulBoundInProof_82 (p q q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q' r) ≤ r * G.d q q' := by
  have h₁ := powBoundInProof_171 G p q hr (G.aMemIntermediateField p q' r)
  have h₂ := powBoundInProof_171 G p q' hr q
  rw [mulIdentity_108 G p q' hr, G.orCommEq q] at h₁
  rw [G.orCommEq q' q] at h₂
  refine bBound_3 _ (mul_nonneg hr.1 (G.valueNonneg_14 q q')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr.1]

theorem mulBoundInProof_208 (p p' q : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p' q r) ≤ (1 - r) * G.d p p' := by
  have hr' : 0 ≤ 1 - r := sub_nonneg.2 hr.2
  have h₁ := powBoundInProof_171 G p q hr (G.aMemIntermediateField p' q r)
  have h₂ := powBoundInProof_171 G p' q hr p
  rw [G.orCommEq q, mulIdentity_118 G p' q hr, G.orCommEq p] at h₁
  rw [G.orCommEq p' p, G.orCommEq q p] at h₂
  refine bBound_3 _ (mul_nonneg hr' (G.valueNonneg_14 p p')) ?_
  nlinarith [mul_le_mul_of_nonneg_left h₂ hr']

theorem addBound_94 (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.aMemIntermediateField p q r) (G.aMemIntermediateField p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' := by
  linarith [G.addBound_12 (G.aMemIntermediateField p q r) (G.aMemIntermediateField p q' r) (G.aMemIntermediateField p' q' r), mulBoundInProof_82 G p q q' hr,
    mulBoundInProof_208 G p p' q' hr]

theorem convexOnGt_2 (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.aMemIntermediateField a b s) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have ht := convex_Icc (0 : ℝ) 1 hx hy hα hβ hαβ
  simp only [smul_eq_mul] at ht ⊢
  obtain rfl : α = 1 - β := by linarith
  have h := addBound_157 G.toTensorValuation (x := G.aMemIntermediateField a b x) (v := G.aMemIntermediateField a b y)
    (c := G.aMemIntermediateField a b ((1 - β) * x + β * y)) ⟨hβ, by linarith⟩ ?_ ?_ q
  · rwa [G.orCommEq q, G.orCommEq q, G.orCommEq q]
  · rw [mulIdentity_52 G a b hx ht, mulIdentity_52 G a b hx hy,
      show x - ((1 - β) * x + β * y) = β * (x - y) by ring, abs_mul, abs_of_nonneg hβ, mul_assoc]
  · rw [mulIdentity_52 G a b ht hy, mulIdentity_52 G a b hx hy,
      show (1 - β) * x + β * y - y = (1 - β) * (x - y) by ring, abs_mul, abs_of_nonneg hα,
      mul_assoc]

theorem differentiableAtGt (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.aMemIntermediateField a b s)) r := by
  have hI : Set.Ioo r₀ r₁ ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => ⟨h0.trans hs.1.le, hs.2.le.trans h1⟩
  have hL : LipschitzOnWith ⟨G.d a b, G.valueNonneg_14 a b⟩ (fun s => G.d q (G.aMemIntermediateField a b s))
      (Set.Ioo r₀ r₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [Real.dist_eq, Real.dist_eq]
    change _ ≤ G.d a b * |s - t|
    rw [mul_comm, ← mulIdentity_52 G a b (hI hs) (hI ht)]
    have := G.addBound_12 q (G.aMemIntermediateField a b t) (G.aMemIntermediateField a b s)
    have := G.addBound_12 q (G.aMemIntermediateField a b s) (G.aMemIntermediateField a b t)
    have := G.orCommEq (G.aMemIntermediateField a b t) (G.aMemIntermediateField a b s)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hd⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (by simp [h] : MeasureTheory.volume (Set.Ioo r₀ r₁) ≠ 0)
    ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).2 hL.ae_differentiableWithinAt_of_mem_real)
  exact ⟨r, hr, hd.differentiableAt (isOpen_Ioo.mem_nhds hr)⟩

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
