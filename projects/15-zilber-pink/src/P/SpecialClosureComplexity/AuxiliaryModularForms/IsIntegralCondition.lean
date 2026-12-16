import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.SpecialClosureComplexity
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff)
open E (snocLast subfieldInProof_2 canonicalHeights_3)

section traceInProof_10
variable {n : ℕ} (L : LieLattice n)

theorem sumIdentity_663 {R : Type} [CommRing R] (x : MatrixMvPolynomialCondition n R) (k j : Fin n) :
    ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem sumIdentity_590 {R : Type} [CommRing R] (x y : MatrixMvPolynomialCondition n R) (k : Fin n) :
    (ad L R x *ᵥ y) k = ∑ i, ∑ j, x i * (L.c i k j : R) * y j := by
  simp only [Matrix.mulVec, dotProduct, sumIdentity_663, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem negApplySumIdentityEq {R : Type} [CommRing R] (x y : MatrixMvPolynomialCondition n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  rw [Pi.neg_apply, sumIdentity_590, sumIdentity_590]
  have h : ∀ i j, x i * (L.c i k j : R) * y j = -(y j * (L.c j k i : R) * x i) := by
    intro i j; rw [L.alt j i k]; push_cast; ring
  simp_rw [h, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

theorem sumIdentity_533 {R : Type} [CommRing R] (a b u v : Fin n) :
    ∑ w, ((L.c a u w : R) * L.c b w v - L.c b u w * L.c a w v) = ∑ k, (L.c a k b : R) * L.c k u v := by
  have h := congrFun (congrFun (L.jac a b) u) v
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [Finset.sum_sub_distrib]
  exact h'

theorem sumIdentity_662 {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ a, f a w) * (∑ b, g b w) = ∑ a, ∑ b, ∑ w, f a w * g b w := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem sumIdentity_539 {R : Type} [CommRing R] (f g : Fin n → Fin n → R) :
    ∑ w, (∑ b, g b w) * (∑ a, f a w) = ∑ a, ∑ b, ∑ w, g b w * f a w := by
  rw [sumIdentity_662 g f, Finset.sum_comm]

theorem sumIdentity_851 {R : Type} [CommRing R] (F : Fin n → Fin n → Fin n → R) (G : Fin n → R) :
    ∑ k, (∑ a, ∑ b, F a k b) * G k = ∑ a, ∑ b, ∑ k, F a k b * G k := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem mulIdentity_1147 {R : Type} [CommRing R] (x y : MatrixMvPolynomialCondition n R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  ext u v
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, sumIdentity_663]
  simp only [sumIdentity_663, sumIdentity_590]
  rw [sumIdentity_851 (fun a k b => x a * (L.c a k b : R) * y b) (fun k => (L.c k u v : R)),
    sumIdentity_662 (fun a w => x a * (L.c a u w : R)) (fun b w => y b * (L.c b w v : R)),
    sumIdentity_539 (fun a w => x a * (L.c a w v : R)) (fun b w => y b * (L.c b u w : R)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  have h1 : ∑ k, x a * (L.c a k b : R) * y b * (L.c k u v : R) =
      x a * y b * ∑ k, (L.c a k b : R) * L.c k u v := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, ← sumIdentity_533, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by ring

theorem singleCast_5 {R : Type} [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem castTrace_2 {R : Type} [CommRing R] (i j : Fin n) :
    isKillingDistinct L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := by
  simp [isKillingDistinct, Matrix.trace, Matrix.mul_apply]

theorem traceIdentity_87 {R : Type} [CommRing R] (u v : MatrixMvPolynomialCondition n R) :
    u ⬝ᵥ (isKillingDistinct L R *ᵥ v) = (ad L R u * ad L R v).trace := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, castTrace_2]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem traceIdentityMatrixEq {R : Type} [CommRing R] (u v : MatrixMvPolynomialCondition n R) :
    u ⬝ᵥ (isKillingDistinct L R *ᵥ v) = v ⬝ᵥ (isKillingDistinct L R *ᵥ u) := by
  rw [traceIdentity_87, traceIdentity_87, Matrix.trace_mul_comm]

theorem traceIdentity_73 {R : Type} [CommRing R] (v x y : MatrixMvPolynomialCondition n R) :
    (ad L R (ad L R v *ᵥ x) * ad L R y).trace = (ad L R v * ad L R (ad L R x *ᵥ y)).trace := by
  rw [mulIdentity_1147, mulIdentity_1147, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem detNeZero_56 (y : MatrixMvPolynomialCondition n ℝ) (hy : y ∈ pts L) : (isKillingDistinct L ℚ).det ≠ 0 := by
  have hP : (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have h1 := hP.det_pos.ne'
  rw [Matrix.det_neg, Matrix.det_mul] at h1
  have h2 : (isKillingDistinct L ℝ).det ≠ 0 := by intro h; apply h1; rw [h]; ring
  have h3 : isKillingDistinct L ℝ = (Rat.castHom ℝ).mapMatrix (isKillingDistinct L ℚ) := by ext i j; simp [isKillingDistinct]
  rw [h3, ← RingHom.map_det] at h2
  intro h; apply h2; rw [h]; simp

theorem fEqZero_39 (hK : (isKillingDistinct L ℚ).det ≠ 0) (f : MatrixMvPolynomialCondition n ℚ)
    (h : ∀ x y, f ⬝ᵥ (ad L ℚ x *ᵥ y) = 0) : f = 0 := by
  have hKu : IsUnit (isKillingDistinct L ℚ).det := isUnit_iff_ne_zero.mpr hK
  set v := (isKillingDistinct L ℚ)⁻¹ *ᵥ f with hvdef
  have hvImpl : isKillingDistinct L ℚ *ᵥ v = f := by
    rw [hvdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hKu, Matrix.one_mulVec]
  have hf : ∀ w, f ⬝ᵥ w = (ad L ℚ v * ad L ℚ w).trace := by
    intro w; rw [← hvImpl, dotProduct_comm, traceIdentity_87, Matrix.trace_mul_comm]
  have hinj : ∀ z, isKillingDistinct L ℚ *ᵥ z = 0 → z = 0 := fun z hz => by
    have h5 := congrArg (fun t => (isKillingDistinct L ℚ)⁻¹ *ᵥ t) hz
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKu] using h5
  have h2 : ∀ x, ad L ℚ v *ᵥ x = 0 := by
    intro x
    apply hinj
    ext j
    have h6Impl : Pi.single j 1 ⬝ᵥ (isKillingDistinct L ℚ *ᵥ (ad L ℚ v *ᵥ x)) = 0 := by
      rw [traceIdentity_87, Matrix.trace_mul_comm, traceIdentity_73, ← hf]
      exact h x _
    simpa using h6Impl
  have h3 : ad L ℚ v = 0 := by
    rw [Matrix.ext_iff_mulVec]
    intro x; rw [h2, Matrix.zero_mulVec]
  ext j
  have h7 := hf (Pi.single j 1)
  rw [h3, Matrix.zero_mul, Matrix.trace_zero] at h7
  simpa using h7

theorem xEqZero_71 (hK : (isKillingDistinct L ℚ).det ≠ 0) (X : FlipCondition n ℚ) (h : ∀ x, X * ad L ℚ x = 0) : X = 0 := by
  ext i j
  have h8Impl := fEqZero_39 L hK (fun k => X i k) (fun x y => by
    have h1 : X *ᵥ (ad L ℚ x *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, h x, Matrix.zero_mulVec]
    exact congrFun h1 i)
  exact congrFun h8Impl j

theorem mulIdentity_1032 {w : FlipCondition n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) (x : MatrixMvPolynomialCondition n ℚ) :
    ad L ℚ (w *ᵥ x) = w * ad L ℚ x := by
  rw [Matrix.ext_iff_mulVec]
  intro y
  rw [negApplySumIdentityEq L (w *ᵥ x) y, Matrix.mulVec_mulVec, ← hw y, ← Matrix.mulVec_mulVec, negApplySumIdentityEq L y x,
    Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem mulIdentity_1430 (hK : (isKillingDistinct L ℚ).det ≠ 0) {w₁ w₂ : FlipCondition n ℚ}
    (h₁ : ∀ z, w₁ * ad L ℚ z = ad L ℚ z * w₁) (h₂ : ∀ z, w₂ * ad L ℚ z = ad L ℚ z * w₂) :
    w₁ * w₂ = w₂ * w₁ := by
  have h9Impl := xEqZero_71 L hK (w₁ * w₂ - w₂ * w₁) (fun x => by
    have e1 : w₁ * w₂ * ad L ℚ x = w₂ * (w₁ * ad L ℚ x) := by
      rw [Matrix.mul_assoc, ← mulIdentity_1032 L h₂ x, h₁, mulIdentity_1032 L h₂ x, Matrix.mul_assoc, ← h₁ x]
    rw [Matrix.sub_mul, e1, Matrix.mul_assoc, sub_self])
  exact sub_eq_zero.mp h9Impl

theorem mulIdentity_1087 {α αi w : FlipCondition n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1)
    (hα : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    ∀ z, (α * w * αi) * ad L ℚ z = ad L ℚ z * (α * w * αi) := by
  intro z
  have e1 : α * ad L ℚ (αi *ᵥ z) = ad L ℚ z * α := by
    rw [hα, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have e2 : αi * ad L ℚ z = ad L ℚ (αi *ᵥ z) * αi := by
    calc αi * ad L ℚ z = αi * (ad L ℚ z * α) * αi := by simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = αi * (α * ad L ℚ (αi *ᵥ z)) * αi := by rw [e1]
      _ = ad L ℚ (αi *ᵥ z) * αi := by rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
  calc α * w * αi * ad L ℚ z = α * (w * (αi * ad L ℚ z)) := by simp only [Matrix.mul_assoc]
    _ = α * (w * ad L ℚ (αi *ᵥ z)) * αi := by rw [e2]; simp only [Matrix.mul_assoc]
    _ = α * ad L ℚ (αi *ᵥ z) * w * αi := by rw [hw]; simp only [Matrix.mul_assoc]
    _ = ad L ℚ z * (α * w * αi) := by rw [e1]; simp only [Matrix.mul_assoc]

theorem wIdentity_43 {N : ℕ} {P W : FlipCondition N ℝ} (hP : P.PosDef) (hW : Wᵀ * P = P * W) :
    0 ≤ (W * W).trace ∧ ((W * W).trace = 0 → W = 0) := by
  set G := LDL.lowerInv hP with hG
  set matrixSubmoduleZMod := ⅟G with traceInProof_14
  have hLe_48 : matrixSubmoduleZMod * G = 1 := invOf_mul_self G
  have hMulEqMulInvOfSelf : G * matrixSubmoduleZMod = 1 := mul_invOf_self G
  have hT : Gᵀ * matrixSubmoduleZModᵀ = 1 := by rw [← Matrix.transpose_mul, hLe_48, Matrix.transpose_one]
  have hD : LDL.diag hP = G * P * Gᵀ := by
    rw [LDL.diag_eq_lowerInv_conj, Matrix.conjTranspose_eq_transpose_of_trivial]
  set d := LDL.diagEntries hP with vecMulVecInProof_2
  have hd : ∀ j, 0 < d j := by
    intro j
    have h1 : d j = (G * P * Gᵀ) j j := by rw [← hD]; simp [LDL.diag, d]
    rw [h1, Matrix.mul_mul_apply, Matrix.transpose_transpose]
    have hNeInProof : G j ≠ 0 := by
      intro h0
      have h2 : (G * matrixSubmoduleZMod) j j = 1 := by rw [hMulEqMulInvOfSelf]; simp
      rw [Matrix.mul_apply] at h2
      simp [h0] at h2
    simpa using hP.dotProduct_mulVec_pos hNeInProof
  set u := matrixSubmoduleZModᵀ * W * Gᵀ with hudef
  have hut : uᵀ = G * Wᵀ * matrixSubmoduleZMod := by
    rw [hudef]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsym : uᵀ * LDL.diag hP = LDL.diag hP * u := by
    rw [hut, hD, hudef]
    calc G * Wᵀ * matrixSubmoduleZMod * (G * P * Gᵀ) = G * (Wᵀ * P) * Gᵀ := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc matrixSubmoduleZMod G, hLe_48, Matrix.one_mul]
      _ = G * (P * W) * Gᵀ := by rw [hW]
      _ = G * P * Gᵀ * (matrixSubmoduleZModᵀ * W * Gᵀ) := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ matrixSubmoduleZModᵀ, hT, Matrix.one_mul]
  have hrel : ∀ i j, u j i * d j = d i * u i j := by
    intro i j
    have h4 := congrFun (congrFun hsym i) j
    simpa [LDL.diag, Matrix.mul_diagonal, Matrix.diagonal_mul, d] using h4
  have htrImpl : (W * W).trace = (u * u).trace := by
    have h5 : u * u = matrixSubmoduleZModᵀ * (W * W) * Gᵀ := by
      rw [hudef]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Gᵀ matrixSubmoduleZModᵀ, hT, Matrix.one_mul]
    rw [h5, Matrix.trace_mul_cycle, hT, Matrix.one_mul]
  have hTraceEqSum : (u * u).trace = ∑ i, ∑ j, u i j * u j i := by
    simp [Matrix.trace, Matrix.mul_apply]
  have htermImpl : ∀ i j, u i j * u j i = (u i j) ^ 2 * (d i / d j) := by
    intro i j
    have h' : u j i = d i * u i j / d j := (eq_div_iff (hd j).ne').mpr (hrel i j)
    rw [h']
    field_simp
  have hnn : ∀ i j, 0 ≤ u i j * u j i := fun i j => by
    rw [htermImpl]; exact mul_nonneg (sq_nonneg _) (div_pos (hd i) (hd j)).le
  constructor
  · rw [htrImpl, hTraceEqSum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hnn i j
  · intro h0
    rw [htrImpl, hTraceEqSum] at h0
    have hu : u = 0 := by
      ext i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)).mp h0 i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp h1 j (Finset.mem_univ j)
      rw [htermImpl] at h2
      have h3 : (u i j) ^ 2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (div_pos (hd i) (hd j)).ne'
      simpa using h3
    have h6Impl : W = Gᵀ * u * matrixSubmoduleZModᵀ := by
      rw [hudef]; simp only [Matrix.mul_assoc]
      rw [hT, Matrix.mul_one, ← Matrix.mul_assoc, hT, Matrix.one_mul]
    rw [h6Impl, hu, Matrix.mul_zero, Matrix.zero_mul]

theorem wIdentity_65 (y : MatrixMvPolynomialCondition n ℝ) (hy : y ∈ pts L) {w : FlipCondition n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w)
    (hs : wᵀ * isKillingDistinct L ℚ = isKillingDistinct L ℚ * w) : 0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) := by
  set W := (Rat.castHom ℝ).mapMatrix w with hWdef
  have hP : (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))).PosDef := hy.2
  have hK : isKillingDistinct L ℝ = (Rat.castHom ℝ).mapMatrix (isKillingDistinct L ℚ) := by ext i j; simp [isKillingDistinct]
  have hC : ∀ i, W * (L.c i).map (Int.cast : ℤ → ℝ) = (L.c i).map (Int.cast : ℤ → ℝ) * W := by
    intro i
    have h1 := congrArg (Rat.castHom ℝ).mapMatrix (hw (Pi.single i 1))
    rw [map_mul, map_mul, singleCast_5] at h1
    have h2 : (Rat.castHom ℝ).mapMatrix ((L.c i).map (Int.cast : ℤ → ℚ)) =
        (L.c i).map (Int.cast : ℤ → ℝ) := by ext a b; simp
    rwa [h2] at h1
  have hA : Commute W (ad L ℝ y) := by
    show W * ad L ℝ y = ad L ℝ y * W
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hC]
  have hSMemR : Wᵀ * isKillingDistinct L ℝ = isKillingDistinct L ℝ * W := by
    have h3 := congrArg (Rat.castHom ℝ).mapMatrix hs
    rw [map_mul, map_mul] at h3
    rw [hK, ← h3]
    congr 1
  have hX : Commute W (1 + (2 : ℝ) • ad L ℝ y ^ 2) :=
    (Commute.one_right W).add_right ((hA.pow_right 2).smul_right (2 : ℝ))
  have hWP : Wᵀ * (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) =
      (-(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ y ^ 2))) * W := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, hSMemR, Matrix.mul_assoc, hX.eq,
      Matrix.mul_assoc]
  obtain ⟨h7, h8Impl⟩ := wIdentity_43 hP hWP
  have htrImpl : (W * W).trace = (((w * w).trace : ℚ) : ℝ) := by
    rw [hWdef, ← map_mul]
    simp [Matrix.trace]
  rw [htrImpl] at h7 h8Impl
  refine ⟨by exact_mod_cast h7, fun h0 => ?_⟩
  have h9Impl := h8Impl (by rw [h0]; simp)
  ext i j
  have h10Impl := congrFun (congrFun h9Impl i) j
  simpa [hWdef] using h10Impl

theorem mulIdentity_951 {w : FlipCondition n ℚ} (hw : ∀ z, w * ad L ℚ z = ad L ℚ z * w) :
    wᵀ * isKillingDistinct L ℚ = isKillingDistinct L ℚ * w := by
  ext i j
  have e1 : (isKillingDistinct L ℚ * w) i j = (ad L ℚ (Pi.single i 1) * ad L ℚ (w *ᵥ Pi.single j 1)).trace := by
    rw [← traceIdentity_87, Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e2 : (wᵀ * isKillingDistinct L ℚ) i j = (ad L ℚ (w *ᵥ Pi.single i 1) * ad L ℚ (Pi.single j 1)).trace := by
    rw [← traceIdentity_87]
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply]
  rw [e1, e2, mulIdentity_1032 L hw, mulIdentity_1032 L hw, hw (Pi.single i 1), Matrix.mul_assoc]

end traceInProof_10

section traceInProof_12
variable {n : ℕ}

theorem isIntegralInProof_158 {a b : FlipCondition n ℚ} (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hab : Commute a b) :
    IsIntegral ℤ (a + b) ∧ IsIntegral ℤ (a * b) ∧ IsIntegral ℤ (a - b) := by
  have hc : ({a, b} : Set (FlipCondition n ℚ)).Pairwise Commute := by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  let S := Algebra.adjoin ℤ ({a, b} : Set (FlipCondition n ℚ))
  letI : CommRing S := Algebra.adjoinCommRingOfComm ℤ hc
  have hai : (a : FlipCondition n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have hbiImpl : (b : FlipCondition n ℚ) ∈ S := Algebra.subset_adjoin (by simp)
  have ha' : IsIntegral ℤ (⟨a, hai⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp ha
  have hb' : IsIntegral ℤ (⟨b, hbiImpl⟩ : S) := (isIntegral_algHom_iff S.val Subtype.val_injective).mp hb
  exact ⟨(ha'.add hb').map S.val, (ha'.mul hb').map S.val, (ha'.sub hb').map S.val⟩

theorem isIntegralInProof_99 (z : ℤ) {x : FlipCondition n ℚ} (hx : IsIntegral ℤ x) : IsIntegral ℤ ((z : ℚ) • x) := by
  have h1 : (z : ℚ) • x = algebraMap ℤ (FlipCondition n ℚ) z * x := by
    rw [Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast (algebraMap ℤ (FlipCondition n ℚ))]
  rw [h1]
  exact (isIntegralInProof_158 isIntegral_algebraMap hx (Algebra.commutes z x)).2.1

theorem isIntegralInProof_142 (A : FlipCondition n ℤ) : IsIntegral ℤ (isAlgebraicIff A) :=
  (Matrix.isIntegral A).map_of_comp_eq (RingHom.id ℤ) (Int.castRingHom ℚ).mapMatrix (RingHom.ext_int _ _)

theorem isIntegralInProof_133 {α αi w : FlipCondition n ℚ} (h1 : α * αi = 1) (h2 : αi * α = 1) (hw : IsIntegral ℤ w) :
    IsIntegral ℤ (α * w * αi) := by
  let f : FlipCondition n ℚ →ₐ[ℤ] FlipCondition n ℚ :=
    { toFun := fun x => α * x * αi
      map_one' := by simp [h1]
      map_mul' := fun x y => by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun z => by
        show α * (algebraMap ℤ (FlipCondition n ℚ) z) * αi = algebraMap ℤ (FlipCondition n ℚ) z
        rw [← Algebra.commutes, Matrix.mul_assoc, h1, Matrix.mul_one] }
  exact hw.map f

theorem traceEqZ_3 {w : FlipCondition n ℚ} (hw : IsIntegral ℤ w) : ∃ z : ℤ, w.trace = z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [Matrix.trace]⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let K := AlgebraicClosure ℚ
  set W := (algebraMap ℚ K).mapMatrix w with hWdef
  have hW : IsIntegral ℤ W := hw.map_of_comp_eq (RingHom.id ℤ) (algebraMap ℚ K).mapMatrix (RingHom.ext_int _ _)
  obtain ⟨p, hpmImpl, hp⟩ := hW
  have oneLeExpExp : ∀ μ ∈ W.charpoly.roots, IsIntegral ℤ μ := by
    intro μ hμ
    have hμ' : μ ∈ spectrum K W :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
    have h1 := spectrum.subset_polynomial_aeval W (p.map (algebraMap ℤ K)) ⟨μ, hμ', rfl⟩
    have h2 : Polynomial.aeval W (p.map (algebraMap ℤ K)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hp
    rw [h2, spectrum.zero_eq, Set.mem_singleton_iff] at h1
    refine ⟨p, hpmImpl, ?_⟩
    rw [← Polynomial.eval_map]
    exact h1
  have hsum : IsIntegral ℤ W.trace := by
    rw [Matrix.trace_eq_sum_roots_charpoly]
    exact multiset_sum_mem (S := integralClosure ℤ K) _ (fun μ hμ => oneLeExpExp μ hμ)
  have htrImpl : W.trace = algebraMap ℚ K w.trace := by
    simp [hWdef, Matrix.trace]
  rw [htrImpl] at hsum
  have h3 : IsIntegral ℤ w.trace :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ K) (algebraMap ℚ K).injective).mp hsum
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
  exact ⟨z, by rw [← hz]; simp⟩

end traceInProof_12


def IsIntegralCondition_4 (D : Dt) (l : ℕ) (w : FlipCondition D.n ℚ) : Prop :=
  (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) ∧ IsIntegral ℤ w ∧
    ∃ (s : ℕ) (B : FlipCondition D.n ℤ), (l : ℚ) ^ s • w = isAlgebraicIff B

theorem memIsUnit : PrimeCoprimeCondition := by
  intro D l M hl hM lamInProof_80 α hα ω hω
  obtain ⟨hconstInProof, ⟨j0Impl, hDn⟩, ⟨j1Impl, A, hA⟩⟩ := hα
  obtain ⟨-, hdetImpl, -, valuationSubringTotalDegree, -, hBi⟩ := hDn
  have hScIdentity_4 : ∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω := hω
  have hK := detNeZero_56 D.L D.y₀ D.mem
  have hu : IsUnit α.det := isUnit_iff_ne_zero.mpr hdetImpl
  set αi := α⁻¹ with hIsIntegralIdentity_6
  have h1 : α * αi = 1 := Matrix.mul_nonsing_inv α hu
  have h2 : αi * α = 1 := Matrix.nonsing_inv_mul α hu
  have hMulIdentity_139 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hconstInProof.1
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hCsub : ∀ a b : FlipCondition D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a - b) * ad D.L ℚ z = ad D.L ℚ z * (a - b) :=
    fun a b ha hb z => by rw [Matrix.sub_mul, Matrix.mul_sub, ha z, hb z]
  have hMulIdentity_461 : ∀ a b : FlipCondition D.n ℚ, (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      (∀ z, b * ad D.L ℚ z = ad D.L ℚ z * b) → ∀ z, (a + b) * ad D.L ℚ z = ad D.L ℚ z * (a + b) :=
    fun a b ha hb z => by rw [Matrix.add_mul, Matrix.mul_add, ha z, hb z]
  have hMulIdentity_456 : ∀ (q : ℚ) (a : FlipCondition D.n ℚ), (∀ z, a * ad D.L ℚ z = ad D.L ℚ z * a) →
      ∀ z, (q • a) * ad D.L ℚ z = ad D.L ℚ z * (q • a) :=
    fun q a ha z => by rw [Matrix.smul_mul, Matrix.mul_smul, ha z]
  have hCc : ∀ w : FlipCondition D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      ∀ z, (α * w * αi) * ad D.L ℚ z = ad D.L ℚ z * (α * w * αi) :=
    fun w hw => mulIdentity_1087 D.L h1 h2 hMulIdentity_139 hw
  have hpos : ∀ w : FlipCondition D.n ℚ, (∀ z, w * ad D.L ℚ z = ad D.L ℚ z * w) →
      0 ≤ (w * w).trace ∧ ((w * w).trace = 0 → w = 0) :=
    fun w hw => wIdentity_65 D.L D.y₀ D.mem hw (mulIdentity_951 D.L hw)
  have hTraceIdentity_8 : ∀ a b : FlipCondition D.n ℚ, ((α * a * αi) * (α * b * αi)).trace = (a * b).trace := by
    intro a b
    have h3 : (α * a * αi) * (α * b * αi) = α * (a * b) * αi := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc αi α, h2, Matrix.one_mul]
    rw [h3, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  have hzmImpl : ∀ X Y : FlipCondition D.n ℤ, isAlgebraicIff (X * Y) = isAlgebraicIff X * isAlgebraicIff Y := fun X Y =>
    map_mul (Int.castRingHom ℚ).mapMatrix X Y
  have hzs : ∀ X Y : FlipCondition D.n ℤ, isAlgebraicIff (X - Y) = isAlgebraicIff X - isAlgebraicIff Y := fun X Y =>
    map_sub (Int.castRingHom ℚ).mapMatrix X Y
  have algebraMapInProof_149 : ∀ w : FlipCondition D.n ℚ, α * w * αi - w = (α - 1) * w * αi - w * (α - 1) * αi := by
    intro w
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, h1]
    abel
  have hzAImpl : isAlgebraicIff A = (M : ℚ)⁻¹ • ((l : ℚ) ^ j1Impl • (α - 1)) := by
    rw [hA, smul_smul, inv_mul_cancel₀ hMq, one_smul]
  have hBBound_8 : isAlgebraicIff valuationSubringTotalDegree = (l : ℚ) ^ j0Impl • αi := by rw [hBi]; push_cast; rfl
  have hstepImpl : ∀ w, IsIntegralCondition_4 D l w → IsIntegralCondition_4 D l ((M : ℚ)⁻¹ • (α * w * αi - w)) ∧
      (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
    rintro w ⟨hCwImpl, hIEqIdeal, s, wMembership_2, hLogBound_49⟩
    have hMatrixDistinct : (M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w)) = α * w * αi - w := by
      rw [smul_smul, mul_inv_cancel₀ hMq, one_smul]
    have hE : (l : ℚ) ^ (j1Impl + s + j0Impl) • ((M : ℚ)⁻¹ • (α * w * αi - w)) =
        isAlgebraicIff (A * wMembership_2 * valuationSubringTotalDegree - wMembership_2 * A * valuationSubringTotalDegree) := by
      rw [hzs, hzmImpl, hzmImpl, hzmImpl, hzmImpl, hzAImpl, hBBound_8, ← hLogBound_49, algebraMapInProof_149 w, pow_add, pow_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      module
    refine ⟨⟨hMulIdentity_456 _ _ (hCsub _ _ (hCc w hCwImpl) hCwImpl), ?_, j1Impl + s + j0Impl, A * wMembership_2 * valuationSubringTotalDegree - wMembership_2 * A * valuationSubringTotalDegree, ?_⟩, hMatrixDistinct⟩
    · have hcomm : Commute (α * w * αi) w := mulIdentity_1430 D.L hK (hCc w hCwImpl) hCwImpl
      have hIsIntegralEqBy_32 : IsIntegral ℤ ((M : ℚ) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [hMatrixDistinct]; exact (isIntegralInProof_158 (isIntegralInProof_133 h1 h2 hIEqIdeal) hIEqIdeal hcomm).2.2
      have hle : IsIntegral ℤ ((l : ℚ) ^ (j1Impl + s + j0Impl) • ((M : ℚ)⁻¹ • (α * w * αi - w))) := by
        rw [hE]; exact isIntegralInProof_142 _
      have hcop : IsCoprime (M : ℤ) ((l ^ (j1Impl + s + j0Impl) : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (Nat.Coprime.pow_right _ lamInProof_80)
      obtain ⟨a, b, hab⟩ := hcop
      have hX := isIntegralInProof_99 a hIsIntegralEqBy_32
      have hY := isIntegralInProof_99 b hle
      have hXY := ((((Commute.refl ((M : ℚ)⁻¹ • (α * w * αi - w))).smul_left (M : ℚ)).smul_left
        (a : ℚ)).smul_right ((l : ℚ) ^ (j1Impl + s + j0Impl))).smul_right (b : ℚ)
      have hsum := (isIntegralInProof_158 hX hY hXY).1
      have hab' : (a : ℚ) * M + b * (l : ℚ) ^ (j1Impl + s + j0Impl) = 1 := by exact_mod_cast hab
      have hee : ∀ E : FlipCondition D.n ℚ, (a : ℚ) • ((M : ℚ) • E) + (b : ℚ) • ((l : ℚ) ^ (j1Impl + s + j0Impl) • E) = E :=
        fun E => by rw [smul_smul, smul_smul, ← add_smul, hab', one_smul]
      rw [hee] at hsum
      exact hsum
    · exact hE
  have hind : ∀ N : ℕ, ∀ w, IsIntegralCondition_4 D l w → (w * w).trace = N → α * w * αi = w := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro w hw htrImpl
    by_cases hN : N = 0
    · have h0 : w = 0 := (hpos w hw.1).2 (by rw [htrImpl, hN]; simp)
      rw [h0]; simp
    obtain ⟨hEvalGt, hMatrixDistinct⟩ := hstepImpl w hw
    set e := (M : ℚ)⁻¹ • (α * w * αi - w) with hedef
    have hCe := hEvalGt.1
    obtain ⟨z, hz⟩ := traceEqZ_3 (isIntegralInProof_158 hEvalGt.2.1 hEvalGt.2.1 (Commute.refl e)).2.1
    have hT0Impl : 0 ≤ (e * e).trace := (hpos e hCe).1
    have hcc : ((α * w * αi) * (α * w * αi)).trace = (w * w).trace := hTraceIdentity_8 w w
    set padicIntDistinct := α * w * αi with traceInProof_13
    have hsq : (padicIntDistinct - w) * (padicIntDistinct - w) = padicIntDistinct * padicIntDistinct - padicIntDistinct * w - w * padicIntDistinct + w * w := by noncomm_ring
    have hsq2 : (padicIntDistinct + w) * (padicIntDistinct + w) = padicIntDistinct * padicIntDistinct + padicIntDistinct * w + w * padicIntDistinct + w * w := by noncomm_ring
    have hExpIdentity_7 := (hpos (padicIntDistinct + w) (hMulIdentity_461 _ _ (hCc w hw.1) hw.1)).1
    rw [hsq2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm w padicIntDistinct,
      hcc, htrImpl] at hExpIdentity_7
    have hMulEqOne_2 : ((padicIntDistinct - w) * (padicIntDistinct - w)).trace = (M : ℚ) ^ 2 * (e * e).trace := by
      rw [← hMatrixDistinct, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_smul,
        smul_eq_mul]
      ring
    rw [hsq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm w padicIntDistinct, hcc,
      htrImpl] at hMulEqOne_2
    have hM3 : (3 : ℚ) ≤ M := by exact_mod_cast hM
    have hLogBound_45 : (0 : ℚ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have h9Impl : (9 : ℚ) * (e * e).trace ≤ (M : ℚ) ^ 2 * (e * e).trace :=
      mul_le_mul_of_nonneg_right (by nlinarith) hT0Impl
    have hbound : (e * e).trace < N := by nlinarith
    have hznImpl : (0 : ℤ) ≤ z := by
      have h10Impl : (0 : ℚ) ≤ z := hz ▸ hT0Impl
      exact_mod_cast h10Impl
    have hlt : z.toNat < N := by
      have h11Impl : (z : ℚ) < N := hz ▸ hbound
      have h12 : z < N := by exact_mod_cast h11Impl
      omega
    have hce : α * e * αi = e := ih z.toNat hlt e hEvalGt (by
      rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hznImpl).symm)
    have hzeroImpl : ((padicIntDistinct - w) * e).trace = 0 := by
      rw [Matrix.sub_mul, Matrix.trace_sub]
      have h13 : (padicIntDistinct * e).trace = (w * e).trace := by
        conv_lhs => rw [← hce]
        exact hTraceIdentity_8 w e
      rw [h13, sub_self]
    rw [← hMatrixDistinct, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hzeroImpl
    have hT : (e * e).trace = 0 := by
      rcases mul_eq_zero.mp hzeroImpl with h | h
      · exact absurd h hMq
      · exact h
    have he0 : e = 0 := (hpos e hCe).2 hT
    have depCondition_6 : padicIntDistinct - w = 0 := by rw [← hMatrixDistinct, he0, smul_zero]
    exact sub_eq_zero.mp depCondition_6
  set d : ℕ := ∏ i, ∏ j, (ω i j).den with hd
  have hd0Impl : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun j _ => (ω i j).den_nz
  have hint : ∀ i j, ∃ z : ℤ, (d : ℚ) * ω i j = z := by
    intro i j
    have hRangeNotMem : (ω i j).den ∣ d :=
      (Finset.dvd_prod_of_mem (fun j => (ω i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (ω i j).den) (Finset.mem_univ i))
    obtain ⟨k, hk⟩ := hRangeNotMem
    refine ⟨(ω i j).num * k, ?_⟩
    rw [hk]
    push_cast
    rw [show ((ω i j).den : ℚ) * (k : ℚ) * ω i j = (k : ℚ) * (ω i j * (ω i j).den) by ring,
      Rat.mul_den_eq_num]
    ring
  choose Z hZImpl using hint
  set w₀ := (d : ℚ) • ω with hw₀
  have hMatrixIdentity_178 : w₀ = isAlgebraicIff (Matrix.of Z) := by
    ext i j
    simp [hw₀, isAlgebraicIff, hZImpl]
  have hTrace : IsIntegralCondition_4 D l w₀ :=
    ⟨hMulIdentity_456 _ _ hScIdentity_4, by rw [hMatrixIdentity_178]; exact isIntegralInProof_142 _, 0, Matrix.of Z, by rw [pow_zero, one_smul, hMatrixIdentity_178]⟩
  obtain ⟨z, hz⟩ := traceEqZ_3 (isIntegralInProof_158 hTrace.2.1 hTrace.2.1 (Commute.refl w₀)).2.1
  have hznImpl : (0 : ℤ) ≤ z := by
    have h10Impl : (0 : ℚ) ≤ z := hz ▸ (hpos w₀ hTrace.1).1
    exact_mod_cast h10Impl
  have hfix := hind z.toNat w₀ hTrace (by rw [hz]; exact_mod_cast (Int.toNat_of_nonneg hznImpl).symm)
  have hcomImpl : α * w₀ = w₀ * α := by
    calc α * w₀ = α * w₀ * αi * α := by rw [Matrix.mul_assoc _ αi α, h2, Matrix.mul_one]
      _ = w₀ * α := by rw [hfix]
  rw [hw₀, Matrix.mul_smul, Matrix.smul_mul] at hcomImpl
  exact smul_right_injective (FlipCondition D.n ℚ) (by exact_mod_cast hd0Impl : (d : ℚ) ≠ 0) hcomImpl

end PureShimura.E7
