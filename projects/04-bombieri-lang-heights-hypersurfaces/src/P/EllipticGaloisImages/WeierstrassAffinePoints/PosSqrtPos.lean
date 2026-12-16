module

public import P.EllipticGaloisImages.WeierstrassAffinePoints.CorollariesCondition

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

private lemma addLeC (hvImpl : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x + y) ≤ c :=
  (hvImpl x y).trans (max_le hx hy)

private lemma subLeC_2 (hvImpl : IsNonarchimedean v) {x y : K} {c : ℝ} (hx : v x ≤ c)
    (hy : v y ≤ c) : v (x - y) ≤ c := by
  rw [sub_eq_add_neg]
  exact addLeC hvImpl hx (by rwa [v.map_neg])

private lemma subIdentity_226 (hvImpl : IsNonarchimedean v) {x y : K} (h : v y < v x) :
    v (x - y) = v x := by
  rw [sub_eq_add_neg]
  exact IsNonarchimedean.add_eq_left_of_lt (f_neg := fun z ↦ v.map_neg z)
    (h_lt := by rwa [v.map_neg]) (hna := hvImpl)

theorem posSqrtPos : CorollariesCondition_418 := by
  classical
  intro hHsizeIdentity K _ v W hvImpl ⟨hb₂, hNormLtOne, hNormLtOne_2, hNormLtOne_3, xRepInProof_8⟩ P Q hP hQ
  set β := v W.b₈
  set r := √β with maxInProof_116
  have hβ : 0 < β := v.pos xRepInProof_8
  have hr : 0 < r := Real.sqrt_pos.2 hβ
  have hr1 : r < 1 := by rw [maxInProof_116, Real.sqrt_lt' one_pos, one_pow]; exact hNormLtOne_3
  have hrrImpl : r ^ 2 = β := Real.sq_sqrt hβ.le
  have hIsRootEqMemRoots : β ≤ r := by nlinarith
  have hpos : ∀ R, maxMin v W R = max (min (v (R.xRep 0)) 1) r := fun _ ↦ rfl
  set q := max (v (Q.xRep 0)) r
  have hrq : r ≤ q := le_max_right _ _
  have hq1Impl : q < 1 := max_lt hQ hr1
  have hq : 0 < q := hr.trans_le hrq
  have hMinEqLeftIdentity : maxMin v W Q = q := by rw [hpos, min_eq_left hQ.le]
  suffices h : maxMin v W (P + Q) = q ∧ maxMin v W (P - Q) = q by
    have hMinEqRightIdentity : maxMin v W P = 1 := by rw [hpos, min_eq_right hP, max_eq_left hr1.le]
    have aevalInProof_94 : β / q ≤ q := by
      rw [div_le_iff₀ hq]
      nlinarith [mul_le_mul hrq hrq hr.le hq.le]
    rw [MultisetMinCondition, h.1, h.2, hMinEqRightIdentity, hMinEqLeftIdentity, min_eq_right hq1Impl.le, max_eq_left hq1Impl.le, div_one,
      one_mul, max_eq_left aevalInProof_94]
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [zero_add, zero_sub, hpos (-Q), Affine.Point.xRep_neg, ← hpos]
    exact ⟨hMinEqLeftIdentity, hMinEqLeftIdentity⟩
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl
    simp [Affine.Point.xRep_zero] at hQ
  obtain ⟨hi, hii, -, -, -⟩ := hHsizeIdentity K v W hvImpl P Q hP0 hAevalGtElim _ _ _ _ _ rfl rfl rfl rfl rfl
  set x := P.xRep 0
  set y := Q.xRep 0
  set a := v x
  set b := v y
  have hb : 0 ≤ b := v.nonneg y
  have hba : b < a := hQ.trans_le hP
  have ha : 0 < a := hb.trans_lt hba
  have ha2Impl : a ≤ a ^ 2 := by nlinarith
  have hPowIdentity_925 : 1 ≤ a ^ 2 := by nlinarith
  have hab : a * b ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hba.le ha.le]
  have hxy : v (x * y) = a * b := v.map_mul x y
  have hsum : v (x + y) ≤ a := addLeC hvImpl le_rfl hba.le
  have hu : v (x - y) ^ 2 = a ^ 2 := by rw [subIdentity_226 hvImpl hba]
  have hu0 : 0 < v (x - y) ^ 2 := by rw [hu]; positivity
  have hrem : v (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) ≤ β * a ^ 2 := by
    refine addLeC hvImpl (addLeC hvImpl ?_ ?_) (le_mul_of_one_le_right hβ.le hPowIdentity_925)
    · rw [v.map_mul, hxy]
      exact (mul_le_mul_of_nonneg_right hNormLtOne (mul_nonneg ha.le hb)).trans
        (mul_le_mul_of_nonneg_left hab hβ.le)
    · rw [v.map_mul]
      exact (mul_le_mul hNormLtOne_2 hsum (v.nonneg _) hβ.le).trans (mul_le_mul_of_nonneg_left ha2Impl hβ.le)
  have hprodImpl : corollariesInProof_43 W x y = (x * y) ^ 2 - (W.b₄ * (x * y) + W.b₆ * (x + y) + W.b₈) := by
    unfold corollariesInProof_43
    ring
  have htwo : v 2 ≤ 1 := by
    rw [← one_add_one_eq_two]
    exact addLeC hvImpl v.map_one.le v.map_one.le
  have ht : v (corollariesInProof_42 W x y) ≤ q * v (x - y) ^ 2 := by
    have hbq : b ≤ q := le_max_left _ _
    have hPowEqMulLeMulOfNonnegLeft_2 : a ^ 2 * b ≤ a ^ 2 * q := mul_le_mul_of_nonneg_left hbq (sq_nonneg a)
    rw [hu]
    unfold corollariesInProof_42
    refine addLeC hvImpl (addLeC hvImpl (addLeC hvImpl ?_ ?_) ?_) ?_
    · rw [v.map_mul, v.map_mul, hxy]
      have := mul_le_mul_of_nonneg_right (mul_le_mul htwo hsum (v.nonneg _) zero_le_one)
        (mul_nonneg ha.le hb)
      linarith
    · rw [v.map_mul, hxy, hb₂, one_mul]
      linarith [mul_le_mul_of_nonneg_left hbq ha.le, mul_le_mul_of_nonneg_right ha2Impl hq.le]
    · rw [v.map_mul]
      linarith [mul_le_mul hNormLtOne hsum (v.nonneg _) hβ.le, mul_le_mul hIsRootEqMemRoots ha2Impl ha.le hr.le,
        mul_le_mul_of_nonneg_right hrq (sq_nonneg a)]
    · linarith [le_mul_of_one_le_right hq.le hPowIdentity_925]
  rcases lt_or_ge r b with depGt_2 | hbrImpl
  · have hqb : q = b := max_eq_left depGt_2.le
    have hLogEqBy_3 : β < b ^ 2 := by nlinarith [mul_lt_mul'' depGt_2 depGt_2 hr.le hr.le]
    have hs : v (corollariesInProof_43 W x y) = q ^ 2 * v (x - y) ^ 2 := by
      rw [hprodImpl, subIdentity_226 hvImpl, map_pow, hxy, hu, hqb]
      · ring
      · rw [map_pow, hxy]
        linarith [mul_lt_mul_of_pos_left hLogEqBy_3 (pow_pos ha 2)]
    obtain ⟨hA, hB⟩ := hi q hq hu0 hs ht
    rw [hpos, hpos, hA, hB, min_eq_left hq1Impl.le, max_eq_left hrq]
    exact ⟨rfl, rfl⟩
  · have hqr : q = r := max_eq_right hbrImpl
    have hs : v (corollariesInProof_43 W x y) ≤ q ^ 2 * v (x - y) ^ 2 := by
      rw [hprodImpl, hu, hqr, hrrImpl]
      refine subLeC_2 hvImpl ?_ (by linarith)
      have hb2 : b ^ 2 ≤ β := by nlinarith [mul_le_mul hbrImpl hbrImpl hb hr.le]
      rw [map_pow, hxy]
      linarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a)]
    obtain ⟨hA, hB⟩ := hii q hq hu0 hs ht
    have hToAffinePoint : ∀ R : W.toAffine.Point, v (R.xRep 0) ≤ q → maxMin v W R = q := by
      intro R hR
      rw [hpos, max_eq_right ((min_le_left _ _).trans (hR.trans hqr.le)), hqr]
    exact ⟨hToAffinePoint _ hA, hToAffinePoint _ hB⟩

end Corollaries
