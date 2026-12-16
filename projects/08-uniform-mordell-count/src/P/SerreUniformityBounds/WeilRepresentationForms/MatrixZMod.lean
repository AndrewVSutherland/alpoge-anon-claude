module
public import P.EllipticGaloisImages.LargeImageFrames.ArithmeticVariantsCondition

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries WeierstrassCurve Matrix

namespace ExistsSqEqNegOneIffOneZsmulTheory

open scoped Classical

variable {K : Type} [Field K] [Algebra ℚ K]

abbrev weierstrassCurve_18 (K : Type) [Field K] [Algebra ℚ K] : WeierstrassCurve K :=
  weierstrassCurve_9.baseChange K

@[simp] lemma weierstrassCurveEqZero_7 : (weierstrassCurve_18 K).a₁ = 0 := by
  simp [weierstrassCurve_18, weierstrassCurve_9, WeierstrassCurve.baseChange]

@[simp] lemma weierstrassCurveEqZero : (weierstrassCurve_18 K).a₂ = 0 := by
  simp [weierstrassCurve_18, weierstrassCurve_9, WeierstrassCurve.baseChange]

@[simp] lemma weierstrassCurveEqZero_3 : (weierstrassCurve_18 K).a₃ = 0 := by
  simp [weierstrassCurve_18, weierstrassCurve_9, WeierstrassCurve.baseChange]

@[simp] lemma weierstrassCurveIdentity_13 : (weierstrassCurve_18 K).a₄ = -1 := by
  simp [weierstrassCurve_18, weierstrassCurve_9, WeierstrassCurve.baseChange]

@[simp] lemma weierstrassCurveEqZero_5 : (weierstrassCurve_18 K).a₆ = 0 := by
  simp [weierstrassCurve_18, weierstrassCurve_9, WeierstrassCurve.baseChange]

lemma weierstrassCurveToAffine_7 {i : K} (hi : i ^ 2 = -1) {x y : K}
    (h : (weierstrassCurve_18 K).toAffine.Nonsingular x y) :
    (weierstrassCurve_18 K).toAffine.Nonsingular (-x) (i * y) := by
  rw [Affine.nonsingular_iff', Affine.equation_iff] at h ⊢
  simp only [weierstrassCurveEqZero_7, weierstrassCurveEqZero, weierstrassCurveEqZero_3, weierstrassCurveIdentity_13,
    weierstrassCurveEqZero_5] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨by linear_combination y ^ 2 * hi - h1, ?_⟩
  rcases h2 with h2 | h2
  · left
    intro hc
    exact h2 (by linear_combination hc)
  · right
    intro hc
    exact h2 (by linear_combination (-i) * hc + 2 * y * hi)

def toAffinePoint_22 {i : K} (hi : i ^ 2 = -1) :
    (weierstrassCurve_18 K).toAffine.Point → (weierstrassCurve_18 K).toAffine.Point
  | .zero => .zero
  | .some x y h => .some (-x) (i * y) (weierstrassCurveToAffine_7 hi h)

lemma weierstrassCurveIdentity_29 {i : K} (hi : i ^ 2 = -1) (x₁ x₂ y₁ y₂ : K) :
    (weierstrassCurve_18 K).toAffine.slope (-x₁) (-x₂) (i * y₁) (i * y₂) =
      -i * (weierstrassCurve_18 K).toAffine.slope x₁ x₂ y₁ y₂ := by
  have hi0Impl : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  unfold Affine.slope
  simp only [Affine.negY, weierstrassCurveEqZero_7, weierstrassCurveEqZero, weierstrassCurveEqZero_3,
    weierstrassCurveIdentity_13, neg_inj, zero_mul, sub_zero, mul_zero]
  by_cases hx : x₁ = x₂
  · by_cases hy : y₁ = -y₂
    · simp [hx, hy]
    · have hy' : i * y₁ ≠ -(i * y₂) := by
        intro hc
        exact hy (by simpa [← mul_neg, hi0Impl] using hc)
      simp only [hx, ite_true, hy, hy', ite_false]
      rw [show i * y₁ - -(i * y₁) = i * (y₁ - -y₁) by ring]
      by_cases h0 : y₁ - -y₁ = 0
      · simp [h0]
      · field_simp
        rw [hi]
        ring
  · have hx' : -x₁ - -x₂ ≠ 0 := by
      intro hc
      exact hx (by linear_combination -hc)
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [hx, ite_false]
    field_simp
    ring


lemma addIdentity_894 {i : K} (hi : i ^ 2 = -1) (P Q : (weierstrassCurve_18 K).toAffine.Point) :
    toAffinePoint_22 hi (P + Q) = toAffinePoint_22 hi P + toAffinePoint_22 hi Q := by
  have hi0Impl : i ≠ 0 := by
    rintro rfl
    norm_num at hi
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = (weierstrassCurve_18 K).toAffine.negY x₂ y₂
  · have hxy' : -x₁ = -x₂ ∧ i * y₁ = (weierstrassCurve_18 K).toAffine.negY (-x₂) (i * y₂) := by
      simp only [Affine.negY, weierstrassCurveEqZero_7, weierstrassCurveEqZero_3] at hxy ⊢
      exact ⟨by rw [hxy.1], by rw [hxy.2]; ring⟩
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    exact (Affine.Point.add_of_Y_eq hxy'.1 hxy'.2).symm
  · have hxy' : ¬(-x₁ = -x₂ ∧ i * y₁ = (weierstrassCurve_18 K).toAffine.negY (-x₂) (i * y₂)) := by
      simp only [Affine.negY, weierstrassCurveEqZero_7, weierstrassCurveEqZero_3] at hxy ⊢
      rintro ⟨h1, h2⟩
      exact hxy ⟨neg_inj.mp h1, mul_left_cancel₀ hi0Impl (by linear_combination h2)⟩
    rw [Affine.Point.add_some hxy]
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, weierstrassCurveIdentity_29 hi]
    simp only [Affine.addY, Affine.negAddY, Affine.addX, Affine.negY, weierstrassCurveEqZero_7,
      weierstrassCurveEqZero, weierstrassCurveEqZero_3]
    constructor
    · linear_combination (-(weierstrassCurve_18 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 2) * hi
    · linear_combination (-(i * (weierstrassCurve_18 K).toAffine.slope x₁ x₂ y₁ y₂ ^ 3)) * hi

noncomputable def weierstrassCurveToAffine_8 {i : K} (hi : i ^ 2 = -1) :
    (weierstrassCurve_18 K).toAffine.Point →+ (weierstrassCurve_18 K).toAffine.Point :=
  AddMonoidHom.mk' (toAffinePoint_22 hi) (addIdentity_894 hi)

lemma affinePointEq_3 {i : K} (hi : i ^ 2 = -1) (P : (weierstrassCurve_18 K).toAffine.Point) :
    toAffinePoint_22 hi (toAffinePoint_22 hi P) = -P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, weierstrassCurveEqZero_7, weierstrassCurveEqZero_3]
    exact ⟨neg_neg x, by linear_combination y * hi⟩

lemma hiIdentity {i : K} (hi : i ^ 2 = -1) (hi' : (-i) ^ 2 = -1)
    (P : (weierstrassCurve_18 K).toAffine.Point) : toAffinePoint_22 hi' P = -toAffinePoint_22 hi P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp only [Affine.negY, weierstrassCurveEqZero_7, weierstrassCurveEqZero_3]
    exact ⟨trivial, by ring⟩

lemma affineEq {i j : K} (hi : i ^ 2 = -1) (hj : j ^ 2 = -1) (hij : i = j)
    (P : (weierstrassCurve_18 K).toAffine.Point) : toAffinePoint_22 hi P = toAffinePoint_22 hj P := by
  subst hij
  rfl

lemma powIdentity_635 {i : AlgebraicClosure ℚ} (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hi : i ^ 2 = -1) : σ i ^ 2 = -1 := by
  rw [← map_pow, hi, map_neg, map_one]

lemma weierstrassCurveEqPowIdentity (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) {i : AlgebraicClosure ℚ}
    (hi : i ^ 2 = -1) (P : AlgebraMapCarrier weierstrassCurve_9) :
    pointsAlgebraicClosure weierstrassCurve_9 σ (toAffinePoint_22 hi P) =
      toAffinePoint_22 (powIdentity_635 σ hi) (pointsAlgebraicClosure weierstrassCurve_9 σ P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    exact ⟨map_neg _ _, map_mul _ _ _⟩

lemma weierstrassCurveIdentity_12 (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : ∃ s : ℤˣ, ∀ P : AlgebraMapCarrier weierstrassCurve_9,
      pointsAlgebraicClosure weierstrassCurve_9 σ (toAffinePoint_22 hi P) =
        (s : ℤ) • toAffinePoint_22 hi (pointsAlgebraicClosure weierstrassCurve_9 σ P) := by
  have h : (σ i - i) * (σ i + i) = 0 := by linear_combination powIdentity_635 σ hi - hi
  rcases mul_eq_zero.mp h with h | h
  · refine ⟨1, fun P => ?_⟩
    rw [weierstrassCurveEqPowIdentity, affineEq _ hi (sub_eq_zero.mp h), Units.val_one, one_zsmul]
  · refine ⟨-1, fun P => ?_⟩
    rw [weierstrassCurveEqPowIdentity, affineEq _ (by rw [neg_sq, hi]) (eq_neg_of_add_eq_zero_left h),
      hiIdentity hi, Units.val_neg, Units.val_one, neg_one_zsmul]

variable {p : ℕ} [Fact p.Prime]

lemma mapNsmulNsmulEqMulEq {A : Type} [AddCommGroup A] (e : (Fin 2 → ZMod p) →+ A) (c : ZMod p)
    (v : Fin 2 → ZMod p) : e (c • v) = c.val • e v := by
  rw [← map_nsmul]
  congr 1
  ext k
  simp [nsmul_eq_mul]

lemma univLeAdd {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier weierstrassCurve_9}
    (he : InjectiveRangeCondition weierstrassCurve_9 p e)
    (f : AlgebraMapCarrier weierstrassCurve_9 →+ AlgebraMapCarrier weierstrassCurve_9) (a : Fin 2 → ZMod p) :
    ∃ b, e b = f (e a) := by
  have hpa : p • a = 0 := by
    ext k
    simp [nsmul_eq_mul]
  exact AddMonoidHom.mem_range.mp (he.2 _ (by rw [← map_nsmul, ← map_nsmul, hpa, map_zero, map_zero]))

noncomputable def matrixZMod_34 {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier weierstrassCurve_9}
    (he : InjectiveRangeCondition weierstrassCurve_9 p e)
    (f : AlgebraMapCarrier weierstrassCurve_9 →+ AlgebraMapCarrier weierstrassCurve_9) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  Matrix.of fun k => (univLeAdd he f (Pi.single k 1)).choose

lemma matrixZModIdentity_56 {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier weierstrassCurve_9}
    (he : InjectiveRangeCondition weierstrassCurve_9 p e)
    (f : AlgebraMapCarrier weierstrassCurve_9 →+ AlgebraMapCarrier weierstrassCurve_9) (a : Fin 2 → ZMod p) :
    e (a ᵥ* matrixZMod_34 he f) = f (e a) := by
  have ha : a = a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have hJImpl : a ᵥ* matrixZMod_34 he f = a 0 • matrixZMod_34 he f 0 + a 1 • matrixZMod_34 he f 1 := by
    ext k
    simp [vecMul, dotProduct, Fin.sum_univ_two]
  have mulLeAdd : ∀ k, e (matrixZMod_34 he f k) = f (e (Pi.single k 1)) :=
    fun k => (univLeAdd he f (Pi.single k 1)).choose_spec
  rw [show f (e a) = f (e (a 0 • Pi.single 0 1 + a 1 • Pi.single 1 1)) by rw [← ha], hJImpl,
    map_add, mapNsmulNsmulEqMulEq, mapNsmulNsmulEqMulEq, mulLeAdd, mulLeAdd, map_add, mapNsmulNsmulEqMulEq, mapNsmulNsmulEqMulEq,
    map_add, map_nsmul, map_nsmul]

lemma matrixZModIdentity_44 {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier weierstrassCurve_9}
    (he : InjectiveRangeCondition weierstrassCurve_9 p e) {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) :
    matrixZMod_34 he (weierstrassCurveToAffine_8 hi) * matrixZMod_34 he (weierstrassCurveToAffine_8 hi) = -1 := by
  have key : ∀ a, a ᵥ* (matrixZMod_34 he (weierstrassCurveToAffine_8 hi) * matrixZMod_34 he (weierstrassCurveToAffine_8 hi)) = -a := by
    intro a
    apply he.1
    rw [← vecMul_vecMul, matrixZModIdentity_56, matrixZModIdentity_56, map_neg]
    exact affinePointEq_3 hi _
  ext k l
  have hk := congrFun (key (Pi.single k 1)) l
  rw [single_one_vecMul] at hk
  fin_cases k <;> fin_cases l <;> simpa using hk

lemma zModExistsSqEqNegOneIff {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJImpl : J * J = -1)
    (hp : p % 4 = 3) : TraceZModCondition J := by
  have hsq : ∀ t : ZMod p, t ^ 2 + 1 ≠ 0 := by
    intro t ht
    exact (ZMod.exists_sq_eq_neg_one_iff.not.mpr (by omega)) ⟨t, by linear_combination -ht⟩
  have h00Impl := congrFun (congrFun hJImpl 0) 0
  have h01Impl := congrFun (congrFun hJImpl 0) 1
  have h10Impl := congrFun (congrFun hJImpl 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00Impl h01Impl h10Impl
  have htrImpl : J 0 0 + J 1 1 = 0 := by
    by_contra hNeInProof
    have hb : J 0 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h01Impl : J 0 1 * (J 0 0 + J 1 1) = 0)).resolve_right hNeInProof
    have hc : J 1 0 = 0 :=
      (mul_eq_zero.mp (by linear_combination h10Impl : J 1 0 * (J 0 0 + J 1 1) = 0)).resolve_right hNeInProof
    exact hsq (J 0 0) (by rw [hb] at h00Impl; linear_combination h00Impl)
  refine ⟨by rw [trace_fin_two]; exact htrImpl, fun t ht => hsq t ?_⟩
  rw [det_fin_two] at ht
  linear_combination ht + h00Impl - J 0 0 * htrImpl

lemma weierstrassCurve_27 (hp : p % 4 = 3)
    {e : (Fin 2 → ZMod p) →+ AlgebraMapCarrier weierstrassCurve_9} (he : InjectiveRangeCondition weierstrassCurve_9 p e)
    {i : AlgebraicClosure ℚ} (hi : i ^ 2 = -1) : CorollariesCondition_9 weierstrassCurve_9 p := by
  refine ⟨e, matrixZMod_34 he (weierstrassCurveToAffine_8 hi), he,
    zModExistsSqEqNegOneIff (matrixZModIdentity_44 he hi) hp, fun σ => ?_⟩
  obtain ⟨s, hs⟩ := weierstrassCurveIdentity_12 σ hi
  refine ⟨s, fun a b hab => ?_⟩
  rw [matrixZModIdentity_56, matrixZModIdentity_56]
  change pointsAlgebraicClosure _ σ (toAffinePoint_22 hi (e a)) = _ • toAffinePoint_22 hi (e b)
  rw [hs, hab]

end ExistsSqEqNegOneIffOneZsmulTheory

theorem primeWeierstrassCurve : ArithmeticVariantsCondition_59 := by
  intro hT p hp hPowEqZeroLe
  have : Fact p.Prime := ⟨hp⟩
  have hΔ : weierstrassCurve_9.Δ ≠ 0 := by
    norm_num [weierstrassCurve_9, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  obtain ⟨e, he, -⟩ := hT ℚ weierstrassCurve_9 p hΔ (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) (by norm_num : 0 < 2)
  exact ExistsSqEqNegOneIffOneZsmulTheory.weierstrassCurve_27 hPowEqZeroLe he hi

end Arithmetic.Variants.ModularFormHeights
