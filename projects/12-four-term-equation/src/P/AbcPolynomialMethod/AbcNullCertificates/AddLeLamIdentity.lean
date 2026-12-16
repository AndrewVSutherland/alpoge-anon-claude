module
public import P.NumberFieldHouses.IdealNormBounds.HTFinsumNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.modularFormCard

theorem orthonormalEqNorm {d T s w y S a N : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hs : 0 ≤ s) (hw : 1 ≤ w) (hy : 0 ≤ y)
    (hS : S ≤ 46 * w * y) (ha : a ≤ 4 * y) (hN : d * (S + 15 * y) ≤ N) :
    d * T * (S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w))) + 22 * w * y ≤
      T * (40 * (s + 1) * w - (2 * s + 1)) * N := by
  have hMulMemAdjoin : s ≤ s * w := le_mul_of_one_le_right hs hw
  have hLNonneg : 0 ≤ 40 * (s + 1) * w - (2 * s + 1) := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hN (mul_nonneg (by linarith : 0 ≤ T) hLNonneg)
  have h2 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 40 * (s + 1) * w + 2 * s * (22 * w) by positivity)
  have h3 := mul_le_mul_of_nonneg_right hS (show 0 ≤ 3 * s + 1 by positivity)
  have h4 : y ≤ w * y := le_mul_of_one_le_left hy hw
  have h5 := mul_le_mul_of_nonneg_left h4 hs
  have h6Impl : 0 ≤ s * y := mul_nonneg hs hy
  have key : S * (40 * (s + 1) * w + s) + a * (40 * (s + 1) * w + 2 * s * (22 * w)) + 22 * w * y ≤
      (S + 15 * y) * (40 * (s + 1) * w - (2 * s + 1)) := by nlinarith
  have hdT : 1 ≤ d * T := one_le_mul_of_one_le_of_one_le hd hT
  have h7 : 22 * w * y ≤ d * T * (22 * w * y) := le_mul_of_one_le_left (by positivity) hdT
  have h8Impl := mul_le_mul_of_nonneg_left key (by linarith : 0 ≤ d * T)
  nlinarith

theorem addLeMul_29 {d κ G S h o μ c m N : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hG : 8 * d * (κ + 1) ≤ G) (hS : 7 * d * S ≤ G)
    (hS0 : 0 ≤ S) (ho : 0 ≤ o) (hh : 8 * d * o ≤ h) (hμ : μ ≤ h + o) (hc : c ≤ h + o) (hm : m ≤ o)
    (hN : d * (h - o) ≤ N) : d * κ * μ + ((d - 1) * c + m) * (S + G) + h ≤ G * N := by
  have hsMem : o ≤ d * o := le_mul_of_one_le_left ho hd
  have h0 : 0 ≤ h := by nlinarith
  have hAlgebraMapEqBy_4 : 0 ≤ d * κ := by positivity
  have hMap_15 : 8 ≤ G := by nlinarith
  have hE : (d - 1) * c + m ≤ d * h - 7 / 8 * h := by
    have := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ d - 1)
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hE (by linarith : 0 ≤ S + G)
  have h2 := mul_le_mul_of_nonneg_left hS h0
  have h3 : d * h - h / 8 ≤ N := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ G)
  have h5 : μ ≤ 9 / 8 * h := by nlinarith
  have h6Impl := mul_le_mul_of_nonneg_left h5 hAlgebraMapEqBy_4
  have h7 : 8 * (d * κ) ≤ G := by nlinarith
  have h8Impl := mul_le_mul_of_nonneg_left h7 h0
  have h9Impl := mul_le_mul_of_nonneg_left hMap_15 h0
  have h10Impl := mul_nonneg h0 hS0
  nlinarith

theorem rangeLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 7 * d * ∑ i ∈ Finset.range j, subgroupEquiv d κ (i + 1) ≤ subgroupEquiv d κ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : subgroupEquiv d κ (j + 1 + 1) = 8 * d * subgroupEquiv d κ (j + 1) := by unfold subgroupEquiv; ring
    have := Nat.le_mul_of_pos_left (subgroupEquiv d κ (j + 1)) hd
    rw [Finset.sum_range_succ, e]
    nlinarith

theorem subgroupEquivBound {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : subgroupEquiv d κ i ≤ subgroupEquiv d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

theorem addLeSubgroupEquiv {d : ℕ} (hd : 1 ≤ d) (κ j : ℕ) : 8 * d * (κ + 1) ≤ subgroupEquiv d κ (j + 1) := by
  have := subgroupEquivBound hd κ (show 1 ≤ j + 1 by omega)
  rwa [subgroupEquiv, pow_one] at this

theorem powLeAdd_13 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    6 * r ^ 4 ≤ powEqMul d r s l m κ ∧ 50 * d ≤ powEqMul d r s l m κ ∧ ∀ j < d + 1, germFilter d s l m κ j ≤ powEqMul d r s l m κ := by
  have h0 : 0 < r ^ 4 := by positivity
  have h1 : 0 < submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) := by unfold submoduleInProof_26; positivity
  have h2 : 100 * d * r ^ 4 ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_right _ h1
  have h3 : submoduleInProof_26 m * (l + s + 1) + subgroupEquiv d κ (d + 1) ≤ powEqMul d r s l m κ := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨by nlinarith, by nlinarith, fun j hj => le_trans ?_ h3⟩
  cases j with
  | zero => exact le_add_right (Nat.mul_le_mul_left _ (by omega))
  | succ j => exact le_add_left (subgroupEquivBound hd κ hj.le)

theorem gamIdentity_36 (d r s l m κ : ℕ) (ω : LtImpl r → ℝ) {J : ℝ} (hJImpl : 0 < J) (j : ℕ) :
    gam d r s l m κ (fun x => ω x / J) j = gam d r s l m κ ω j / J := by
  cases j with
  | zero => simp only [gam]; ring
  | succ j => simp only [gam, max_div_div_right hJImpl.le]; ring

theorem gamNonneg_2 {d : ℕ} (hd : 1 ≤ d) (r s l m κ : ℕ) {ω : LtImpl r → ℝ} (h : ∀ x, 0 ≤ ω x) (j : ℕ) :
    0 ≤ gam d r s l m κ ω j := by
  have h1 := h LtImpl.aevalEqCoeff
  have h2 := h LtImpl.b0Impl
  have h3 := h LtImpl.coeffGt
  have h4 := h LtImpl.eighthPowerDifference
  have h5 := h LtImpl.c
  have h6Impl := h LtImpl.m
  have h7 : 0 ≤ max (ω LtImpl.a) (max (ω LtImpl.b) (ω LtImpl.c)) := (h LtImpl.a).trans (le_max_left _ _)
  have h8Impl : (0 : ℝ) ≤ d - 1 := sub_nonneg.2 (Nat.one_le_cast.2 hd)
  cases j with
  | zero => simp only [gam]; positivity
  | succ j => simp only [gam]; positivity

theorem mulBoundInProof_88 (d t : ℕ) : 8 * d ≤ lamIdentityMatrix d t := by
  have h : d < 2 ^ d := Nat.lt_two_pow_self
  have e : 2 ^ (d + 2) = 4 * 2 ^ d := by ring
  unfold lamIdentityMatrix
  nlinarith [Nat.zero_le (t * 2 ^ d)]

theorem addLeLamIdentity (s d t : ℕ) : 2 * s + 1 ≤ lamIdentity s d t := by
  have h : 0 < (t + 2) * 2 ^ (d + 2) := by positivity
  have := Nat.le_mul_of_pos_right (40 * (s + 1)) h
  unfold lamIdentity
  rw [mul_assoc]
  omega

end Arithmetic.modularFormCard
