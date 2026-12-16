module

public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition
public import P.SerreUniformityBounds.LaurentSeriesIsogenies.Isomorphic

@[expose] public section

namespace Corollaries

open PowerSeries WeierstrassCurve
open scoped Classical
open OrderTopLeOfCoeffNeZeroOrderTopOneTheory

section Family

variable {K : Type} [Field K] [CharZero K]

private structure WeierstrassCurveLaurentSeriesShort (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  hEqInProof_31 : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  shortInProof : AlgebraMapSurjectiveCondition W.a₄ W₀.a₄
  shortInProof_2 : AlgebraMapSurjectiveCondition W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma powIdentity_988 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma WeierstrassCurveLaurentSeriesShort.renameIdentity_15 (hg : WeierstrassCurveLaurentSeriesShort W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : AlgebraMapSurjectiveCondition x a) (hy : AlgebraMapSurjectiveCondition y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).isomorphicImpl (by
    rw [powIdentity_988 hg.short h]
    exact ((hx.pow 3).add (hg.shortInProof.mul hx)).add hg.shortInProof_2)

private lemma WeierstrassCurveLaurentSeriesShort.toAffineNonsingular_3 (hg : WeierstrassCurveLaurentSeriesShort W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : AlgebraMapSurjectiveCondition x a) (hy : AlgebraMapSurjectiveCondition y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.renameIdentity_15 h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.hEqInProof_31
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff a b).2 (by rw [h1, h2, h3]; linear_combination e₀), ?_⟩
  rw [h1, h2, h3]
  by_cases hb : b = 0
  · left
    have hs := hg.separable a (by rw [hb] at e₀; linear_combination -e₀)
    intro h0
    apply hs
    linear_combination -h0
  · right
    intro h0
    apply hb
    have h2b : (2 : K) * b = 0 := by linear_combination h0
    simpa using h2b

omit [CharZero K] in
private lemma WeierstrassCurveLaurentSeriesShort.powIdentityShort (hg : WeierstrassCurveLaurentSeriesShort W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : WithTopOrderTopCondition 0 x) : WithTopOrderTopCondition 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [WithTopOrderTopCondition])
  obtain ⟨o, ho⟩ := orderTopEqO hy0
  have hrhs : WithTopOrderTopCondition 0 (y ^ 2) := by
    rw [powIdentity_988 hg.short h]
    have hxr := coeffInProof_26 hx
    exact (((hxr.pow 3).add (hg.shortInProof.mul hxr)).add hg.shortInProof_2).hahnSeriesLeOrderTopIffForall
  unfold WithTopOrderTopCondition at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def toAffinePoint_41 (hg : WeierstrassCurveLaurentSeriesShort W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : WithTopOrderTopCondition 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.toAffineNonsingular_3 h.1 (coeffInProof_26 hx)
        (coeffInProof_26 (hg.powIdentityShort h.1 hx)))
    else 0

private lemma coeffReduceDIteEq (hg : WeierstrassCurveLaurentSeriesShort W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : AlgebraMapSurjectiveCondition x a)
    (hy : AlgebraMapSurjectiveCondition y b) : toAffinePoint_41 hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [toAffinePoint_41, hx.hahnSeriesLeOrderTopIffForall, ↓reduceDIte]

private lemma valueEqZero_1414 (hg : WeierstrassCurveLaurentSeriesShort W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ WithTopOrderTopCondition 0 x) :
    toAffinePoint_41 hg (.some x y h) = 0 := by
  simp only [toAffinePoint_41, hx, ↓reduceDIte]

private lemma addIdentity_1025 (hg : WeierstrassCurveLaurentSeriesShort W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (toAffineNonsingular_9 : W₀.toAffine.Nonsingular a₂ b₂) (shortInProof_4 : AlgebraMapSurjectiveCondition x₁ a₁) (shortInProof_6 : AlgebraMapSurjectiveCondition y₁ b₁)
    (shortInProof_7 : AlgebraMapSurjectiveCondition x₂ a₂) (shortInProof_5 : AlgebraMapSurjectiveCondition y₂ b₂) :
    toAffinePoint_41 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ toAffineNonsingular_9 := by
  have e₁ := powIdentity_988 hg.short h₁.1
  have e₂ := powIdentity_988 hg.short h₂.1
  have hRenameIdentityIdentity := hg.renameIdentity_15 h₁.1 shortInProof_4 shortInProof_6
  have hRenameIdentityIdentity_2 := hg.renameIdentity_15 h₂.1 shortInProof_7 shortInProof_5
  have r2 : AlgebraMapSurjectiveCondition (2 : LaurentSeries K) 2 := by simpa using laurentSeries_3 (K := K) 2
  have addBound : AlgebraMapSurjectiveCondition (3 : LaurentSeries K) 3 := by simpa using laurentSeries_3 (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [toAffineIdentity_15 hg.hEqInProof_31]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [toAffineIdentity_15 hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [toAffineIdentity_15 hg.short])]
    apply valueEqZero_1414
    rw [toAffineEqPow hg.short, sub_sub]
    obtain ⟨n, d, c, hs, finrankIdentity_2, hc, fractionRingAlgebraMap, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ AlgebraMapSurjectiveCondition n c ∧ c ≠ 0 ∧ AlgebraMapSurjectiveCondition d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have hyyImpl : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have hbbImpl : b₁ = b₂ := shortInProof_6.isomorphicImpl (by rw [hyyImpl]; exact shortInProof_5)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination hbbImpl + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, toAffineEqPow_3 hg.short hx hy,
          (addBound.mul (shortInProof_4.pow 2)).add hg.shortInProof,
          hg.separable a₁ (by rw [hb] at hRenameIdentityIdentity; linear_combination -hRenameIdentityIdentity),
          by simpa [hb] using r2.mul shortInProof_6, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.lamNeZero two_ne_zero)
        exact hy (by rw [← hyyImpl, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have fractionRingAlgebraMap : AlgebraMapSurjectiveCondition (x₁ - x₂) 0 := by simpa [H₀.1] using shortInProof_4.intermediateFieldGt shortInProof_7
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have lamIdentityMatrix : AlgebraMapSurjectiveCondition (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((shortInProof_4.pow 2).add (shortInProof_4.mul shortInProof_7)).add (shortInProof_7.pow 2)).add hg.shortInProof
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at hRenameIdentityIdentity; linear_combination -hRenameIdentityIdentity)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (lamIdentityMatrix.isomorphicImpl (by rw [h]; exact laurentSeries_2))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, lamIdentityMatrix, hc,
            by simpa [hb, hb₂] using shortInProof_6.add shortInProof_5, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, shortInProof_6.intermediateFieldGt shortInProof_5, ?_, fractionRingAlgebraMap, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact notUnfoldOrderTop finrankIdentity_2 hc fractionRingAlgebraMap hd (shortInProof_4.add shortInProof_7)
  · have hToAffineIdentity_2 : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [toAffineIdentity_15 hg.hEqInProof_31]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [toAffineIdentity_15 hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨shortInProof_4.isomorphicImpl (by rw [hx]; exact shortInProof_7), shortInProof_6.isomorphicImpl (by rw [hy]; exact shortInProof_5.existsCharZeroIsAlgClosed)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some hToAffineIdentity_2]
    have submoduleInProof_2 : AlgebraMapSurjectiveCondition (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have hbbImpl : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at hRenameIdentityIdentity
            linear_combination hRenameIdentityIdentity - hRenameIdentityIdentity_2
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have hb0Impl : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← hbbImpl, hb', neg_zero]
        rw [toAffineEqPow_3 hg.hEqInProof_31 ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (shortInProof_6.isomorphicImpl (by rw [hy]; exact shortInProof_5.existsCharZeroIsAlgClosed))
          rw [toAffineEqPow_3 hg.short hx hy]
          exact ((addBound.mul (shortInProof_4.pow 2)).add hg.shortInProof).evalLePow (r2.mul shortInProof_6) hb0Impl
        · have hD : AlgebraMapSurjectiveCondition (y₁ + y₂) (2 * b₁) := by
            have h' := shortInProof_6.add shortInProof_5
            rw [← hbbImpl] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.lamNeZero hb0Impl
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have lamIdentityMatrix : AlgebraMapSurjectiveCondition (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((shortInProof_4.pow 2).add (shortInProof_4.mul shortInProof_7)).add (shortInProof_7.pow 2)).add hg.shortInProof
            rw [← ha] at h'
            convert h' using 1
            ring
          exact lamIdentityMatrix.evalLePow hD hb0Impl
      · have hx : x₁ ≠ x₂ := fun hx => ha (shortInProof_4.isomorphicImpl (by rw [hx]; exact shortInProof_7))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (shortInProof_6.intermediateFieldGt shortInProof_5).evalLePow (shortInProof_4.intermediateFieldGt shortInProof_7) (sub_ne_zero.2 ha)
    apply coeffReduceDIteEq
    · rw [toAffineEqPow hg.short, toAffineEqPow hg.hEqInProof_31]
      exact ((submoduleInProof_2.pow 2).intermediateFieldGt shortInProof_4).intermediateFieldGt shortInProof_7
    · rw [toAffineEqPow_2 hg.short, toAffineEqPow_2 hg.hEqInProof_31]
      exact ((submoduleInProof_2.mul ((((submoduleInProof_2.pow 2).intermediateFieldGt shortInProof_4).intermediateFieldGt shortInProof_7).intermediateFieldGt shortInProof_4)).add shortInProof_6).existsCharZeroIsAlgClosed

private lemma addIdentity_736 (hg : WeierstrassCurveLaurentSeriesShort W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (toAffineNonsingular_9 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ WithTopOrderTopCondition 0 x₁) (shortInProof_7 : AlgebraMapSurjectiveCondition x₂ a₂) (shortInProof_5 : AlgebraMapSurjectiveCondition y₂ b₂) :
    toAffinePoint_41 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ toAffineNonsingular_9 := by
  have e₁ := powIdentity_988 hg.short h₁.1
  have r2 : AlgebraMapSurjectiveCondition (2 : LaurentSeries K) 2 := by simpa using laurentSeries_3 (K := K) 2
  have addBound : AlgebraMapSurjectiveCondition (3 : LaurentSeries K) 3 := by simpa using laurentSeries_3 (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [WithTopOrderTopCondition])
  obtain ⟨o, ho⟩ := orderTopEqO hx0
  have hONonneg_2 : o < 0 := by
    unfold WithTopOrderTopCondition at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have hShort_3 : WithTopOrderTopCondition o x₁ := ho.ge
  have hMonoIdentity_54 : WithTopOrderTopCondition o x₂ := shortInProof_7.hahnSeriesLeOrderTopIffForall.mono hONonneg_2.le
  have dA := hg.shortInProof.hahnSeriesLeOrderTopIffForall
  have dBImpl := hg.shortInProof_2.hahnSeriesLeOrderTopIffForall
  have hShort_2 := shortInProof_5.hahnSeriesLeOrderTopIffForall
  have d2 := r2.hahnSeriesLeOrderTopIffForall
  have d3 := addBound.hahnSeriesLeOrderTopIffForall
  obtain ⟨q, hq, hQMembership_3⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have hrestImpl : WithTopOrderTopCondition o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul hShort_3).mono (by omega)).add (dBImpl.mono hONonneg_2.le)
    have toIntegerInProof : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine orderTopEqN ((show WithTopOrderTopCondition (3 * o) (x₁ ^ 3) from toIntegerInProof.ge).add
        (hrestImpl.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, hrestImpl.coeffEqZero_2 (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne toIntegerInProof
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := orderTopEqO hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have hq0Impl : q < o := by omega
  have hShort : WithTopOrderTopCondition q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ shortInProof_7.hahnSeriesLeOrderTopIffForall
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine orderTopEqN (hShort_3.intermediateFieldGt hMonoIdentity_54) ?_
    rw [HahnSeries.coeff_sub, shortInProof_7.hahnSeriesLeOrderTopIffForall.coeffEqZero_2 hONonneg_2, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, expIdentity_21⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have detMatrix : WithTopOrderTopCondition (-o) i := by
    rw [expIdentity_21]
    exact (orderTopEqWithTop hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [expIdentity_21]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply coeffReduceDIteEq
  · rw [Affine.slope_of_X_ne hx, toAffineEqPow hg.short, div_eq_mul_inv, ← expIdentity_21]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have matrixInProof_35 : WithTopOrderTopCondition q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul hShort_3).mono (by omega)).add (dBImpl.mono (by omega))).intermediateFieldGt
        (((d2.mul hShort).mul hShort_2).mono (by omega))).add ((shortInProof_5.pow 2).hahnSeriesLeOrderTopIffForall.mono
          (by omega))).add (((d3.mul hShort_3).mul (shortInProof_7.pow 2).hahnSeriesLeOrderTopIffForall).mono (by omega))
        |>.intermediateFieldGt ((r2.mul (shortInProof_7.pow 3)).hahnSeriesLeOrderTopIffForall.mono (by omega))
    simpa only [add_zero] using
      shortInProof_7.add (coeffMono (((matrixInProof_35.mul detMatrix).mul detMatrix).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, toAffineEqPow_2 hg.short, div_eq_mul_inv, ← expIdentity_21]
    have hy3Impl : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [hy3Impl]
    have hAddEqDetMatrix : WithTopOrderTopCondition (-o + -o + -o) (i * i * i) := (detMatrix.mul detMatrix).mul detMatrix
    have zMod_16 : WithTopOrderTopCondition (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul hShort_3).mono (by omega)).add (dBImpl.mono (by omega))).add
        ((((d3.mul hShort_3).mul hShort_3).mul shortInProof_7.hahnSeriesLeOrderTopIffForall).mono (by omega))).intermediateFieldGt
          (((d3.mul hShort_3).mul (shortInProof_7.pow 2).hahnSeriesLeOrderTopIffForall).mono (by omega))).add
        ((shortInProof_7.pow 3).hahnSeriesLeOrderTopIffForall.mono (by omega))
    have inrGt : WithTopOrderTopCondition o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul hShort_3).mono (by omega)).add (dBImpl.mono (by omega))).add
        ((shortInProof_5.pow 2).hahnSeriesLeOrderTopIffForall.mono (by omega))).add
          (((d3.mul hShort_3).mul (shortInProof_7.pow 2).hahnSeriesLeOrderTopIffForall).mono (by omega))).intermediateFieldGt
        ((r2.mul (shortInProof_7.pow 3)).hahnSeriesLeOrderTopIffForall.mono (by omega))
    have natDegreeLeIffCoeffEqZeroCoeffEq : WithTopOrderTopCondition (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((hShort.intermediateFieldGt (hShort_2.mono (by omega))).mul inrGt).add
        (((d2.mul (shortInProof_5.pow 2).hahnSeriesLeOrderTopIffForall).mul hShort).mono (by omega))
    have r₁ := coeffMono ((zMod_16.mul hAddEqDetMatrix).mono (by omega))
    have r₂ := coeffMono ((natDegreeLeIffCoeffEqZeroCoeffEq.mul hAddEqDetMatrix).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (shortInProof_5.add ((r2.mul shortInProof_5).mul r₁)).intermediateFieldGt r₂

private lemma addIdentity_773 (hg : WeierstrassCurveLaurentSeriesShort W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (shortInProof_7 : AlgebraMapSurjectiveCondition x₂ a₂) (shortInProof_5 : AlgebraMapSurjectiveCondition y₂ b₂) :
    toAffinePoint_41 hg (P + .some x₂ y₂ h₂) = toAffinePoint_41 hg P + toAffinePoint_41 hg (.some x₂ y₂ h₂) := by
  have toAffineNonsingular_9 := hg.toAffineNonsingular_3 h₂.1 shortInProof_7 shortInProof_5
  rw [coeffReduceDIteEq hg h₂ toAffineNonsingular_9 shortInProof_7 shortInProof_5]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change toAffinePoint_41 hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact coeffReduceDIteEq hg h₂ toAffineNonsingular_9 shortInProof_7 shortInProof_5
  · by_cases hx : WithTopOrderTopCondition 0 x₁
    · have shortInProof_4 := coeffInProof_26 hx
      have shortInProof_6 := coeffInProof_26 (hg.powIdentityShort h₁.1 hx)
      have h₁₀ := hg.toAffineNonsingular_3 h₁.1 shortInProof_4 shortInProof_6
      rw [coeffReduceDIteEq hg h₁ h₁₀ shortInProof_4 shortInProof_6]
      exact addIdentity_1025 hg h₁ h₂ h₁₀ toAffineNonsingular_9 shortInProof_4 shortInProof_6 shortInProof_7 shortInProof_5
    · rw [valueEqZero_1414 hg h₁ hx, zero_add]
      exact addIdentity_736 hg h₁ h₂ toAffineNonsingular_9 hx shortInProof_7 shortInProof_5

private lemma weierstrassCurve_19 (j₀ : ℤ) :
    WeierstrassCurveLaurentSeriesShort (weierstrassCurveLaurentSeries K j₀) (weierstrassCurve_2 j₀ (0 : K)) := by
  have matrixZModIdentity_4 : AlgebraMapSurjectiveCondition (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have hLaurentSeriesEqBy : AlgebraMapSurjectiveCondition (-27 : LaurentSeries K) (-27) := by
    simpa using (laurentSeries_3 (K := K) 27).existsCharZeroIsAlgClosed
  have hLaurentSeriesEqBy_2 : AlgebraMapSurjectiveCondition (-54 : LaurentSeries K) (-54) := by
    simpa using (laurentSeries_3 (K := K) 54).existsCharZeroIsAlgClosed
  by_cases h : j₀ = 1728
  · refine ⟨by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2, h], by simp [weierstrassCurve_2, h], ?_, ?_, ?_⟩ <;>
      simp only [weierstrassCurveLaurentSeries, weierstrassCurve_2, h, ↓reduceIte]
    · exact hLaurentSeriesEqBy
    · exact hLaurentSeriesEqBy_2.mul matrixZModIdentity_4
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have memComplSingletonIff_4 : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using memComplSingletonIff_4
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [weierstrassCurveLaurentSeries, weierstrassCurve_2, h], by simp [weierstrassCurve_2, h], ?_, ?_, ?_⟩ <;>
      simp only [weierstrassCurveLaurentSeries, weierstrassCurve_2, h, ↓reduceIte]
    · exact hLaurentSeriesEqBy.mul matrixZModIdentity_4
    · exact hLaurentSeriesEqBy_2
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem weierstrassCurveAffine_2 : CharZeroToAffineCondition := by
  intro K _ _ j₀ p T x₁ hp hPBound hT hx
  have := Fact.mk hp
  have hg := weierstrassCurve_19 (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have submatrixInProof : AlgebraMapSurjectiveCondition x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := coeffInProof_26 (hg.powIdentityShort h.1 submatrixInProof.hahnSeriesLeOrderTopIffForall)
  have hmul : ∀ k : ℕ, toAffinePoint_41 hg (k • Affine.Point.some x y h) =
      k • toAffinePoint_41 hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, addIdentity_773 hg _ h submatrixInProof ry, ih]
  have hpT : p • toAffinePoint_41 hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have hNeInProof : toAffinePoint_41 hg (Affine.Point.some x y h) ≠ 0 := by
    rw [coeffReduceDIteEq hg h (hg.toAffineNonsingular_3 h.1 submatrixInProof ry) submatrixInProof ry]
    exact Affine.Point.some_ne_zero _
  have hordImpl : addOrderOf (toAffinePoint_41 hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT hNeInProof
  refine ⟨toAffinePoint_41 hg (.some x y h), hordImpl, fun k hk0Impl hkp => ?_⟩
  have hk : k • toAffinePoint_41 hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hordImpl] at hdvd
    exact absurd (Nat.le_of_dvd hk0Impl hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : WithTopOrderTopCondition 0 u
  · obtain ⟨F, hF, hF0⟩ := coeffInProof_26 hu
    have powIdentity_6 := coeffInProof_26 hu
    have zMod_7 := coeffInProof_26 (hg.powIdentityShort huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [coeffReduceDIteEq hg huv (hg.toAffineNonsingular_3 huv.1 powIdentity_6 zMod_7) powIdentity_6 zMod_7]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (valueEqZero_1414 hg huv hu) hk

end Corollaries
