module

public import P.SerreUniformityBounds.LaurentSeriesIsogenies.CorollariesCondition

@[expose] public section

namespace Corollaries.OrderTopLeOfCoeffNeZeroOrderTopOneTheory

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def AlgebraMapSurjectiveCondition (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma laurentSeries_2 : AlgebraMapSurjectiveCondition (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma laurentSeries_3 (n : ℕ) : AlgebraMapSurjectiveCondition (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma AlgebraMapSurjectiveCondition.add {a b : LaurentSeries K} {c d : K} (ha : AlgebraMapSurjectiveCondition a c)
    (hb : AlgebraMapSurjectiveCondition b d) : AlgebraMapSurjectiveCondition (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma AlgebraMapSurjectiveCondition.existsCharZeroIsAlgClosed {a : LaurentSeries K} {c : K} (ha : AlgebraMapSurjectiveCondition a c) :
    AlgebraMapSurjectiveCondition (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma AlgebraMapSurjectiveCondition.intermediateFieldGt {a b : LaurentSeries K} {c d : K} (ha : AlgebraMapSurjectiveCondition a c)
    (hb : AlgebraMapSurjectiveCondition b d) : AlgebraMapSurjectiveCondition (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.existsCharZeroIsAlgClosed

lemma AlgebraMapSurjectiveCondition.mul {a b : LaurentSeries K} {c d : K} (ha : AlgebraMapSurjectiveCondition a c)
    (hb : AlgebraMapSurjectiveCondition b d) : AlgebraMapSurjectiveCondition (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma AlgebraMapSurjectiveCondition.pow {a : LaurentSeries K} {c : K} (ha : AlgebraMapSurjectiveCondition a c) (n : ℕ) :
    AlgebraMapSurjectiveCondition (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma AlgebraMapSurjectiveCondition.evalLePow {a b : LaurentSeries K} {c d : K} (ha : AlgebraMapSurjectiveCondition a c)
    (hb : AlgebraMapSurjectiveCondition b d) (hd : d ≠ 0) : AlgebraMapSurjectiveCondition (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma AlgebraMapSurjectiveCondition.isomorphicImpl {a : LaurentSeries K} {c d : K} (hc : AlgebraMapSurjectiveCondition a c)
    (hd : AlgebraMapSurjectiveCondition a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma AlgebraMapSurjectiveCondition.lamNeZero {a : LaurentSeries K} {c : K} (h : AlgebraMapSurjectiveCondition a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (laurentSeries_2.isomorphicImpl h).symm

def WithTopOrderTopCondition (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma WithTopOrderTopCondition.add {n : ℤ} {a b : LaurentSeries K} (ha : WithTopOrderTopCondition n a)
    (hb : WithTopOrderTopCondition n b) : WithTopOrderTopCondition n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma WithTopOrderTopCondition.existsCharZeroIsAlgClosed {n : ℤ} {a : LaurentSeries K} (ha : WithTopOrderTopCondition n a) :
    WithTopOrderTopCondition n (-a) := by
  unfold WithTopOrderTopCondition
  rwa [HahnSeries.orderTop_neg]

lemma WithTopOrderTopCondition.intermediateFieldGt {n : ℤ} {a b : LaurentSeries K} (ha : WithTopOrderTopCondition n a)
    (hb : WithTopOrderTopCondition n b) : WithTopOrderTopCondition n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.existsCharZeroIsAlgClosed

lemma WithTopOrderTopCondition.mul {n m : ℤ} {a b : LaurentSeries K} (ha : WithTopOrderTopCondition n a)
    (hb : WithTopOrderTopCondition m b) : WithTopOrderTopCondition (n + m) (a * b) := by
  unfold WithTopOrderTopCondition
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma WithTopOrderTopCondition.mono {n m : ℤ} {a : LaurentSeries K} (ha : WithTopOrderTopCondition n a)
    (h : m ≤ n) : WithTopOrderTopCondition m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma WithTopOrderTopCondition.coeffEqZero_2 {n m : ℤ} {a : LaurentSeries K}
    (ha : WithTopOrderTopCondition n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma notCorollaries {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ WithTopOrderTopCondition n a :=
  fun ha => h (ha.coeffEqZero_2 hm)

lemma orderTopEqN {n : ℤ} {a : LaurentSeries K} (ha : WithTopOrderTopCondition n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma orderTopEqO {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma orderTopEqWithTop {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := orderTopEqO (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma AlgebraMapSurjectiveCondition.hahnSeriesLeOrderTopIffForall {a : LaurentSeries K} {c : K} (h : AlgebraMapSurjectiveCondition a c) :
    WithTopOrderTopCondition 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma coeffInProof_26 {a : LaurentSeries K} (h : WithTopOrderTopCondition 0 a) :
    AlgebraMapSurjectiveCondition a (a.coeff 0) := by
  have hvImpl : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.coeffEqZero_2 hn
  rw [neg_zero, WithZero.exp_zero] at hvImpl
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 hvImpl
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma AlgebraMapSurjectiveCondition.coeff {a : LaurentSeries K} {c : K} (h : AlgebraMapSurjectiveCondition a c) :
    a.coeff 0 = c :=
  (coeffInProof_26 h.hahnSeriesLeOrderTopIffForall).isomorphicImpl h

lemma coeffMono {a : LaurentSeries K}
    (h : WithTopOrderTopCondition 1 a) : AlgebraMapSurjectiveCondition a 0 := by
  have h0 := coeffInProof_26 (h.mono zero_le_one)
  rwa [h.coeffEqZero_2 zero_lt_one] at h0

lemma AlgebraMapSurjectiveCondition.hahnSeriesLeOrderTopIffForall_2 {a : LaurentSeries K} (h : AlgebraMapSurjectiveCondition a 0) :
    WithTopOrderTopCondition 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.hahnSeriesLeOrderTopIffForall.coeffEqZero_2 hj0
  · exact h.coeff

lemma notUnfoldOrderTop {n d s : LaurentSeries K} {c e : K}
    (finrankIdentity_2 : AlgebraMapSurjectiveCondition n c) (hc : c ≠ 0) (fractionRingAlgebraMap : AlgebraMapSurjectiveCondition d 0) (hd : d ≠ 0)
    (submoduleInProof_2 : AlgebraMapSurjectiveCondition s e) : ¬ WithTopOrderTopCondition 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := orderTopEqO hd
  have hPrimrecSuccIdentity : 1 ≤ o := by
    have := fractionRingAlgebraMap.hahnSeriesLeOrderTopIffForall_2
    unfold WithTopOrderTopCondition at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    orderTopEqN finrankIdentity_2.hahnSeriesLeOrderTopIffForall (by rw [finrankIdentity_2.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      orderTopEqWithTop ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, submoduleInProof_2.hahnSeriesLeOrderTopIffForall.coeffEqZero_2 (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact notCorollaries hcoeff (by omega)

end Reduction

section orderTopInProof_3

lemma toAffineIdentity_15 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma toAffineEqPow {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma toAffineEqPow_2 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma toAffineEqPow_3 {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [toAffineIdentity_15 h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end orderTopInProof_3

end Corollaries.OrderTopLeOfCoeffNeZeroOrderTopOneTheory
