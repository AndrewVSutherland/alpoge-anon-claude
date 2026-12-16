module
public import P.EllipticGaloisImages.WeierstrassPFunction.ValuationLeOne

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem discrEqFinrank (g h x : K) :
    g ^ 3 - 27 * h ^ 2 = (27 * h - 18 * g * x) * (4 * x ^ 3 - g * x - h) +
      (6 * g * x ^ 2 - 9 * h * x - g ^ 2) * (12 * x ^ 2 - g) := by
  ring

private theorem oneBound_450 {v : Valuation K ℝ≥0} {x : K} (hx : v (x ^ 2) ≤ 1) :
    v x ≤ 1 := by
  rwa [map_pow, pow_le_one_iff_of_nonneg zero_le two_ne_zero] at hx

private theorem valuationLeOne_3 (v : Valuation K ℝ≥0) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by rw [map_one])

private theorem ofNatLeOne_2 (v : Valuation K ℝ≥0) (n : ℕ) [n.AtLeastTwo] :
    v (OfNat.ofNat n : K) ≤ 1 := by
  rw [← Nat.cast_ofNat]; exact valuationLeOne_3 v n

private theorem mulLeOne_14 {v : Valuation K ℝ≥0} {x y : K} (hx : v x ≤ 1)
    (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

private theorem powLeOne_24 {v : Valuation K ℝ≥0} {x : K} (hx : v x ≤ 1) (n : ℕ) :
    v (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le hx

theorem AddSubgroupNegPeriodicPeriodPairData.powEqOne_28 (h : AddSubgroupNegPeriodicPeriodPairData N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {a : A} (ha : a ∉ N) (h2aImpl : a + a ∈ N) :
    v (12 * X a ^ 2 - g₂) = 1 := by
  have hx : v (X a) ≤ 1 :=
    h.valuationLeOne_14 v h2 hg₂ hg₃ (m := 2) (by simpa using h2) ha (by rwa [two_nsmul])
  have hP : 4 * X a ^ 3 - g₂ * X a - g₃ = 0 := by
    rw [← h.aevalEqAlgebraMap a ha, (h.mulMemOfReal a ha).2 h2aImpl]; ring
  have hB : v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2]
  have hD : v (12 * X a ^ 2 - g₂) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2]
  have key := discrEqFinrank g₂ g₃ (X a)
  rw [hP, mul_zero, zero_add] at key
  refine le_antisymm hD ?_
  calc 1 = v (g₂ ^ 3 - 27 * g₃ ^ 2) := hΔ.symm
    _ = v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) * v (12 * X a ^ 2 - g₂) := by
      rw [key, map_mul]
    _ ≤ 1 * v (12 * X a ^ 2 - g₂) := mul_le_mul_left hB _
    _ = v (12 * X a ^ 2 - g₂) := one_mul _

theorem AddSubgroupNegPeriodicPeriodPairData.oneIdentity_166 (h : AddSubgroupNegPeriodicPeriodPairData N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {m : ℕ} (hm : v (m : K) = 1) {a : A}
    (ha : a ∉ N) (charZeroSubEqZero : m • a ∈ N) (h2aImpl : a + a ∉ N) : v (Y a) = 1 := by
  have hx : v (X a) ≤ 1 := h.valuationLeOne_14 v h2 hg₂ hg₃ hm ha charZeroSubEqZero
  have hx2 : v (X (a + a)) ≤ 1 :=
    h.valuationLeOne_14 v h2 hg₂ hg₃ hm h2aImpl (by rw [nsmul_add]; exact N.add_mem charZeroSubEqZero charZeroSubEqZero)
  have memComplSingletonIff : (2 : K) ≠ 0 := fun h0 => by simp [h0] at h2
  have h4 : (4 : K) ≠ 0 := fun h0 => by
    have : v 4 = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
    simp [h0] at this
  have hY0Impl : Y a ≠ 0 := fun h0 => h2aImpl ((h.mulMemOfReal a ha).1 h0)
  have hPolynomialMembership := h.aevalEqAlgebraMap a ha
  have hCardEqBy_4 : v (Y a) ≤ 1 := oneBound_450 (by
    rw [hPolynomialMembership]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2])
  refine le_antisymm hCardEqBy_4 (not_lt.1 fun hlt => ?_)
  have hq : v ((12 * X a ^ 2 - g₂) / (2 * Y a)) ≤ 1 := oneBound_450 (by
    have hsq : ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 = 4 * (X (a + a) + 2 * X a) := by
      rw [(h.double a ha h2aImpl).1]
      field_simp
      ring
    rw [hsq]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2])
  have hDle : v (12 * X a ^ 2 - g₂) ≤ v (Y a) := by
    have hD : 12 * X a ^ 2 - g₂ = (12 * X a ^ 2 - g₂) / (2 * Y a) * (2 * Y a) := by
      field_simp
    rw [hD, map_mul, map_mul, h2, one_mul]
    exact mul_le_of_le_one_left zero_le hq
  have hA : v (27 * g₃ - 18 * g₂ * X a) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2]
  have hB : v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2]
  have h1 : v ((27 * g₃ - 18 * g₂ * X a) * (4 * X a ^ 3 - g₂ * X a - g₃)) < 1 := by
    rw [← hPolynomialMembership, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA)
      (pow_lt_one₀ zero_le hlt two_ne_zero)
  have h1Impl : v ((6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) * (12 * X a ^ 2 - g₂)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hB) (lt_of_le_of_lt hDle hlt)
  have := v.map_add_lt h1 h1Impl
  rw [← discrEqFinrank, hΔ] at this
  exact lt_irrefl _ this

private theorem AddSubgroupNegPeriodicPeriodPairData.subBound_60 (h : AddSubgroupNegPeriodicPeriodPairData N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {m : ℕ} (hm : v (m : K) = 1) {a b : A}
    (ha : a ∉ N) (hb : b ∉ N) (charZeroSubEqZero : m • a ∈ N) (hmb : m • b ∈ N) (hab' : a + b ∉ N)
    (hNeInProof : X a ≠ X b) : v (Y a - Y b) ≤ v (X a - X b) := by
  have hxa : v (X a) ≤ 1 := h.valuationLeOne_14 v h2 hg₂ hg₃ hm ha charZeroSubEqZero
  have hxb : v (X b) ≤ 1 := h.valuationLeOne_14 v h2 hg₂ hg₃ hm hb hmb
  have hxab : v (X (a + b)) ≤ 1 :=
    h.valuationLeOne_14 v h2 hg₂ hg₃ hm hab' (by rw [nsmul_add]; exact N.add_mem charZeroSubEqZero hmb)
  have h4 : (4 : K) ≠ 0 := fun h0 => by
    have : v 4 = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
    simp [h0] at this
  have hq : v ((Y a - Y b) / (X a - X b)) ≤ 1 := oneBound_450 (by
    have hsq : ((Y a - Y b) / (X a - X b)) ^ 2 = 4 * (X (a + b) + X a + X b) := by
      rw [(h.add a b ha hb hab' hNeInProof).1]
      field_simp
      ring
    rw [hsq]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2])
  have hD : Y a - Y b = (Y a - Y b) / (X a - X b) * (X a - X b) := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hNeInProof)]
  rw [hD, map_mul]
  exact mul_le_of_le_one_left zero_le hq

theorem AddSubgroupNegPeriodicPeriodPairData.valuationEqOne_32 (h : AddSubgroupNegPeriodicPeriodPairData N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {m : ℕ} (hm : v (m : K) = 1) {a b : A}
    (ha : a ∉ N) (hb : b ∉ N) (charZeroSubEqZero : m • a ∈ N) (hmb : m • b ∈ N) (hab : a - b ∉ N)
    (hab' : a + b ∉ N) : v (X a - X b) = 1 := by
  have hxa : v (X a) ≤ 1 := h.valuationLeOne_14 v h2 hg₂ hg₃ hm ha charZeroSubEqZero
  have hxb : v (X b) ≤ 1 := h.valuationLeOne_14 v h2 hg₂ hg₃ hm hb hmb
  have hNeInProof : X a ≠ X b := fun he => (h.fibre a b ha hb he).elim hab hab'
  refine le_antisymm (v.map_sub_le hxa hxb) (not_lt.1 fun hlt => ?_)
  have hnb : -b ∉ N := fun hn => hb (by simpa using N.neg_mem hn)
  obtain ⟨hValuePos_32, hSqrtBound_2⟩ := h.neg b hb
  have hAbsNegIdentity := h.subBound_60 v h2 hg₂ hg₃ hm ha hb charZeroSubEqZero hmb hab' hNeInProof
  have hMatrixNonneg_4 := h.subBound_60 v h2 hg₂ hg₃ hm ha hnb charZeroSubEqZero
    (by rw [smul_neg]; exact N.neg_mem hmb) (by rwa [← sub_eq_add_neg]) (by rwa [hValuePos_32])
  rw [hValuePos_32, hSqrtBound_2, sub_neg_eq_add] at hMatrixNonneg_4
  have hsum : v (Y a - Y b + (Y a + Y b)) < 1 :=
    v.map_add_lt (lt_of_le_of_lt hAbsNegIdentity hlt) (lt_of_le_of_lt hMatrixNonneg_4 hlt)
  have hdiff : v (Y a + Y b + (Y b - Y a)) < 1 := by
    refine v.map_add_lt (lt_of_le_of_lt hMatrixNonneg_4 hlt) ?_
    rw [v.map_sub_swap]; exact lt_of_le_of_lt hAbsNegIdentity hlt
  have hsum' : Y a - Y b + (Y a + Y b) = 2 * Y a := by ring
  have hRedIdentity_5 : Y a + Y b + (Y b - Y a) = 2 * Y b := by ring
  rw [hsum', map_mul, h2, one_mul] at hsum
  rw [hRedIdentity_5, map_mul, h2, one_mul] at hdiff
  have h2aImpl : a + a ∈ N := by
    by_contra h2aImpl
    exact (h.oneIdentity_166 v h2 hg₂ hg₃ hΔ hm ha charZeroSubEqZero h2aImpl).not_lt hsum
  have h2b : b + b ∈ N := by
    by_contra h2b
    exact (h.oneIdentity_166 v h2 hg₂ hg₃ hΔ hm hb hmb h2b).not_lt hdiff
  have hPa := h.aevalEqAlgebraMap a ha
  have hPb := h.aevalEqAlgebraMap b hb
  rw [(h.mulMemOfReal a ha).2 h2aImpl] at hPa
  rw [(h.mulMemOfReal b hb).2 h2b] at hPb
  have hg : (X a - X b) * (4 * (X a ^ 2 + X a * X b + X b ^ 2) - g₂) = 0 := by
    linear_combination hPb - hPa
  have hg' := (mul_eq_zero.1 hg).resolve_left (sub_ne_zero.2 hNeInProof)
  have hD : 12 * X a ^ 2 - g₂ = 2 * (2 * ((X a - X b) * (2 * X a + X b))) := by
    linear_combination hg'
  have hE : v (2 * X a + X b) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, mulLeOne_14,
      powLeOne_24, ofNatLeOne_2]
  have honeImpl := h.powEqOne_28 v h2 hg₂ hg₃ hΔ ha h2aImpl
  rw [hD, map_mul, map_mul, map_mul, h2, one_mul, one_mul] at honeImpl
  exact (lt_of_le_of_lt (mul_le_of_le_one_right zero_le hE) hlt).ne honeImpl

end Corollaries.LargeModPImage
