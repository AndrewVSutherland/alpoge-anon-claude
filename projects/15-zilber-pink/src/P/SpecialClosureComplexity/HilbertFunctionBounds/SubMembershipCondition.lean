import Mathlib
import P.SpecialClosureComplexity.HilbertFunctionBounds.SubmoduleConditionCondition

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity
open Matrix
open W (aevalIff_2 PrimeMatrixCondition IsStarProjectionCondition)
open SubgroupZModCondition (isAlgebraicIff)

section
variable {R : Type} [CommRing R]

theorem matrixMapApplyGt_3 {m : ℕ} (L : LieLattice m) {S : Type} [CommRing S] (φ : R →+* S) (x : MatrixMvPolynomialCondition m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem singleIdentity_111 {m : ℕ} (L : LieLattice m) (v : MatrixMvPolynomialCondition m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem mulIdentity_1434 {D D₁ : Dt} {ι : submoduleInProof_31 D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : MatrixMvPolynomialCondition D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, matrixMapApplyGt_3] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : MatrixMvPolynomialCondition D.n ℚ) j)) = (Pi.single i 1 : MatrixMvPolynomialCondition D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : MatrixMvPolynomialCondition D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : MatrixMvPolynomialCondition D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [singleIdentity_111 D.L z, Matrix.mul_sum]
  rw [singleIdentity_111 D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [singleIdentity_111 D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem valueEqZero_1265 {m : ℕ} (L : LieLattice m) (x : MatrixMvPolynomialCondition m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem comapIdentityEqZero_7 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.pm y *ᵥ comapIdentity y = 0 := by
  have a : D.ofRealIdentity_2 y *ᵥ comapIdentity y = 0 := valueEqZero_1265 D.L (comapIdentity y)
  unfold Dt.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem valueEqZero_1128 (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) : D.co y y = 0 := by
  unfold Dt.co; rw [comapIdentityEqZero_7, Matrix.mulVec_zero, smul_zero]

theorem powIdentity_992 {m n : ℕ} {A₁ : FlipCondition m ℂ} {A : FlipCondition n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev matrixInProof_781 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : Dt} {ι : submoduleInProof_31 D D₁}

theorem comapIdentityEqMatrix_3 (y : MatrixMvPolynomialCondition D.n ℝ) : comapIdentity (aevalIff_2 ι y) = matrixInProof_781 ι *ᵥ comapIdentity y := by
  ext i
  simp [comapIdentity, aevalIff_2, matrixInProof_781, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem aevalIffEqMatrix_6 (y : MatrixMvPolynomialCondition D.n ℝ) : D₁.ofRealIdentity_2 (aevalIff_2 ι y) * matrixInProof_781 ι = matrixInProof_781 ι * D.ofRealIdentity_2 y := by
  unfold Dt.ofRealIdentity_2; rw [comapIdentityEqMatrix_3]; exact (mulIdentity_1434 h (Rat.castHom ℂ) (comapIdentity y)).symm

theorem aevalIffEqMatrix_9 (y : MatrixMvPolynomialCondition D.n ℝ) : D₁.pm (aevalIff_2 ι y) * matrixInProof_781 ι = matrixInProof_781 ι * D.pm y := by
  have a := aevalIffEqMatrix_6 h y
  have a2 := powIdentity_992 a
  unfold Dt.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem aevalIffEqMatrix_11 (y : MatrixMvPolynomialCondition D.n ℝ) : D₁.natDegreeNeEval_2 (aevalIff_2 ι y) * matrixInProof_781 ι = matrixInProof_781 ι * D.natDegreeNeEval_2 y := by
  have a := aevalIffEqMatrix_6 h y
  have a2 := powIdentity_992 a
  unfold Dt.natDegreeNeEval_2
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem matrixIdentity_1341 (Z : MatrixMvPolynomialCondition D.n ℂ) : D₁.e2 (matrixInProof_781 ι *ᵥ Z) * matrixInProof_781 ι = matrixInProof_781 ι * D.e2 Z := by
  have a := (mulIdentity_1434 h (Rat.castHom ℂ) Z).symm
  have a2 := powIdentity_992 a
  unfold Dt.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev flipCondition_6 (D : Dt) (y₁ y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem aevalIffEqMatrix_3 (y₁ y : MatrixMvPolynomialCondition D.n ℝ) : flipCondition_6 D₁ (aevalIff_2 ι y₁) (aevalIff_2 ι y) * matrixInProof_781 ι = matrixInProof_781 ι * flipCondition_6 D y₁ y := by
  have p := aevalIffEqMatrix_9 h y
  have p₁ := aevalIffEqMatrix_9 h y₁
  have q : (1 - D₁.pm (aevalIff_2 ι y)) * matrixInProof_781 ι = matrixInProof_781 ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (aevalIff_2 ι y₁)) * matrixInProof_781 ι = matrixInProof_781 ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [flipCondition_6]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (aevalIff_2 ι y)) (matrixInProof_781 ι), q]
  simp only [Matrix.mul_assoc]

theorem aevalIffEqMatrix_12 (inj : Function.Injective (matrixInProof_781 ι).mulVec) (y₁ y : MatrixMvPolynomialCondition D.n ℝ)
    (hM : IsUnit (flipCondition_6 D₁ (aevalIff_2 ι y₁) (aevalIff_2 ι y)).det) :
    D₁.co (aevalIff_2 ι y₁) (aevalIff_2 ι y) = matrixInProof_781 ι *ᵥ D.co y₁ y := by
  have hMulEqOne_2 := aevalIffEqMatrix_3 h y₁ y
  set M₁ := flipCondition_6 D₁ (aevalIff_2 ι y₁) (aevalIff_2 ι y)
  set M := flipCondition_6 D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMulEqOne_2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have boundedDegree_139 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (matrixInProof_781 ι *ᵥ w) = matrixInProof_781 ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, hMulEqOne_2,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ boundedDegree_139, Matrix.mul_one]
  have hw : D₁.pm (aevalIff_2 ι y) *ᵥ comapIdentity (aevalIff_2 ι y₁) = matrixInProof_781 ι *ᵥ (D.pm y *ᵥ comapIdentity y₁) := by
    rw [comapIdentityEqMatrix_3, Matrix.mulVec_mulVec, aevalIffEqMatrix_9 h y, ← Matrix.mulVec_mulVec]
  unfold Dt.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : Dt} {ι : submoduleInProof_31 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem aevalIffEqMatrix_10 (β₁ : FlipCondition D₁.n ℂ) (g : FlipCondition D.n ℂ) (hβ : β₁ * matrixInProof_781 ι = matrixInProof_781 ι * g) (y₀ : MatrixMvPolynomialCondition D.n ℝ)
    (Z : MatrixMvPolynomialCondition D.n ℂ) :
    (D₁.natDegreeNeEval_2 (aevalIff_2 ι y₀) * β₁ * D₁.e2 (matrixInProof_781 ι *ᵥ Z) * D₁.natDegreeNeEval_2 (aevalIff_2 ι y₀) + (1 - D₁.natDegreeNeEval_2 (aevalIff_2 ι y₀))) * matrixInProof_781 ι =
      matrixInProof_781 ι * (D.natDegreeNeEval_2 y₀ * g * D.e2 Z * D.natDegreeNeEval_2 y₀ + (1 - D.natDegreeNeEval_2 y₀)) := by
  have p := aevalIffEqMatrix_11 h y₀
  have e := matrixIdentity_1341 h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.natDegreeNeEval_2 _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem injectiveAevalIff {D D₁ : Dt} {ι : submoduleInProof_31 D D₁} (inj : Function.Injective (matrixInProof_781 ι).mulVec) :
    Function.Injective (aevalIff_2 ι : MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D₁.n ℝ) := by
  intro u v e
  have e' : matrixInProof_781 ι *ᵥ comapIdentity u = matrixInProof_781 ι *ᵥ comapIdentity v := by rw [← comapIdentityEqMatrix_3, ← comapIdentityEqMatrix_3, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : Dt} {ι : submoduleInProof_31 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (matrixInProof_781 ι).mulVec)
  (hX : ∀ y ∈ D.X, aevalIff_2 ι y ∈ D₁.X) (hy : D₁.y₀ = aevalIff_2 ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem aevalIffEqMatrix_5 {y : MatrixMvPolynomialCondition D.n ℝ} (distInProof_15 : y ∈ D.X) : D₁.co D₁.y₀ (aevalIff_2 ι y) = matrixInProof_781 ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (pts D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (flipCondition_6 D₁ (aevalIff_2 ι D.y₀) (aevalIff_2 ι y)).det
  · rw [hy]; exact aevalIffEqMatrix_12 h inj _ _ hM
  · have z : D₁.co D₁.y₀ (aevalIff_2 ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [valueEqZero_1128, hy]; unfold Dt.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y distInProof_15) m0 z
    rw [hy] at e
    have := injectiveAevalIff inj e
    subst this
    rw [hy, valueEqZero_1128, valueEqZero_1128, Matrix.mulVec_zero]

theorem aevalIffMembership_4 {f : MatrixMvPolynomialCondition D₁.n ℝ → ℂ} (hf : f ∈ D₁.castGtDet) : (fun y => f (aevalIff_2 ι y)) ∈ D.castGtDet := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (matrixInProof_781 ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : MatrixMvPolynomialCondition D.n ℂ => matrixInProof_781 ι *ᵥ z) := by
      have : (fun z : MatrixMvPolynomialCondition D.n ℂ => matrixInProof_781 ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (matrixInProof_781 ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, distInProof_15, rfl⟩
    exact ⟨aevalIff_2 ι y, hX y distInProof_15, aevalIffEqMatrix_5 h inj hX hy hinj distInProof_15⟩
  · intro y distInProof_15
    show f (aevalIff_2 ι y) = φ (matrixInProof_781 ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y distInProof_15), aevalIffEqMatrix_5 h inj hX hy hinj distInProof_15]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, aevalIff_2 ι y = L y := by intro y; simp [L, aevalIff_2]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y distInProof_15 => ?_⟩
    have b : 1 + ‖aevalIff_2 ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (aevalIff_2 ι y)‖ ≤ C * (1 + ‖aevalIff_2 ι y‖) ^ k := hC _ (hX y distInProof_15)
      _ ≤ max C 0 * (1 + ‖aevalIff_2 ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem injectiveMatrix_33 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (matrixInProof_781 ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have hProdMemIdentity : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hProdMemIdentity)
  have Gc : IsUnit ((matrixInProof_781 ι)ᵀ * matrixInProof_781 ι).det := by
    have : (matrixInProof_781 ι)ᵀ * matrixInProof_781 ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have hMatrixIdentity_199 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply hMatrixIdentity_199
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem connectedComponentInPtsMem (D : Dt) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (pts D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem injOnInProof_3 (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) (D : Dt) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, hcoImpl⟩ := coe D D.y₀ (connectedComponentInPtsMem D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', hIfPosIdentity, rfl⟩ := hb.surjOn hy'
  rw [(hcoImpl b hb1).1, (hcoImpl b' hIfPosIdentity).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.xiImpl, comapIdentity] using this
  rw [this]

def connectedComponentInSubset_2 (D : Dt) (y₁ : MatrixMvPolynomialCondition D.n ℝ) (m : y₁ ∈ D.X) : Dt := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem connectedComponentInEqEq_2 (D : Dt) (y₁ : MatrixMvPolynomialCondition D.n ℝ) (m : y₁ ∈ D.X) : (connectedComponentInSubset_2 D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem subMembershipIdentity_37 (D : Dt) (y₁ : MatrixMvPolynomialCondition D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (connectedComponentInSubset_2 D y₁ m).subMembership M = D.subMembership M := by
  have e : hermitianDomain (connectedComponentInSubset_2 D y₁ m).L (connectedComponentInSubset_2 D y₁ m).y₀ = hermitianDomain D.L D.y₀ := connectedComponentInEqEq_2 D y₁ m
  simp only [Dt.subMembership, ArithmeticActionCondition_2]
  rw [e]
  rfl

def SubgroupMemPtsCondition_3 : Prop := ∀ (D : Dt) (y₁ : MatrixMvPolynomialCondition D.n ℝ) (m : y₁ ∈ D.X), ∃ j : MatrixMvPolynomialCondition D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (memPts D.n), Γ ≤ D.subMembership 3 → ∀ k, ∀ f ∈ finiteDimensionalAdjoin D Γ k, (fun y => j y ^ k * f y) ∈ finiteDimensionalAdjoin (connectedComponentInSubset_2 D y₁ m) Γ k

def SubmoduleAevalIffCondition : Prop := ∀ D D₁ (ι : submoduleInProof_31 D D₁) N X, IsStarProjectionCondition D → IsStarProjectionCondition D₁ → PrimeMatrixCondition D D₁ ι N X → D₁.y₀ = aevalIff_2 ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : memPts D₁.n) (γ : memPts D.n), β ∈ D₁.subMembership 3 → γ ∈ D.subMembership 3 → ι * isAlgebraicIff γ.1 = isAlgebraicIff β.1 * ι →
    ∀ y ∈ D.X, D₁.castGt (β.1.map (Int.cast : ℤ → ℂ)) (aevalIff_2 ι y) = D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem aevalIffEqArithmeticAction_5 {D D₁ : Dt} {ι : submoduleInProof_31 D D₁} {γ : memPts D.n} {β : memPts D₁.n} (e : ι * isAlgebraicIff γ.1 = isAlgebraicIff β.1 * ι)
    (y : MatrixMvPolynomialCondition D.n ℝ) : aevalIff_2 ι (arithmeticAction γ y) = arithmeticAction β (aevalIff_2 ι y) := by
  have e' : (ι * isAlgebraicIff γ.1).map (Rat.castHom ℝ) = (isAlgebraicIff β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have z1Impl : (isAlgebraicIff γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [SubgroupZModCondition.isAlgebraicIff]
  have z2Impl : (isAlgebraicIff β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [SubgroupZModCondition.isAlgebraicIff]
  rw [z1Impl, z2Impl, Rat.coe_castHom] at e'
  simp only [aevalIff_2, arithmeticAction, Matrix.mulVec_mulVec, e']

theorem aevalIffMemMul (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) {D D₁ : Dt} {ι : submoduleInProof_31 D D₁} {N X : ℕ} (hB : PrimeMatrixCondition D D₁ ι N X)
    (hy : D₁.y₀ = aevalIff_2 ι D.y₀) {e : ℕ}
    (hd : ∀ (β : memPts D₁.n) (γ : memPts D.n), β ∈ D₁.subMembership 3 → γ ∈ D.subMembership 3 → ι * isAlgebraicIff γ.1 = isAlgebraicIff β.1 * ι →
      ∀ y ∈ D.X, D₁.castGt (β.1.map (Int.cast : ℤ → ℂ)) (aevalIff_2 ι y) = D.castGt (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (memPts D.n)) (hΓ : Γ ≤ D.subMembership 3) (Γ₁ : Subgroup (memPts D₁.n)) (hSubMembershipBound : Γ₁ ≤ D₁.subMembership 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * isAlgebraicIff γ.1 = isAlgebraicIff β.1 * ι) (k : ℕ) (g : MatrixMvPolynomialCondition D₁.n ℝ → ℂ) (hg : g ∈ finiteDimensionalAdjoin D₁ Γ₁ k) :
    (fun y => g (aevalIff_2 ι y)) ∈ finiteDimensionalAdjoin D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := injectiveMatrix_33 ι hr
  refine ⟨aevalIffMembership_4 h inj hX hy (injOnInProof_3 hc coe D₁) hg.1, fun γ hγ y distInProof_15 => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (aevalIff_2 ι (arithmeticAction γ y)) = _ * g (aevalIff_2 ι y)
  rw [aevalIffEqArithmeticAction_5 eβ, hg.2 β hβ _ (hX y distInProof_15), hd β γ (hSubMembershipBound hβ) (hΓ hγ) eβ y distInProof_15, ← pow_mul]

theorem aevalIffHX (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) (mv : SubgroupMemPtsCondition_3) (dt : SubmoduleAevalIffCondition) : SubmoduleSubMembershipCondition := by
  intro D D₁ ι N X sD castHomInProof hB
  have m : aevalIff_2 ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (connectedComponentInPtsMem D)
  obtain ⟨j₁, hCastHom_3, hj₁⟩ := mv D₁ _ m
  have hX' := connectedComponentInEqEq_2 D₁ _ m
  have hB' : PrimeMatrixCondition D (connectedComponentInSubset_2 D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have hByIdentity_693 : IsStarProjectionCondition (connectedComponentInSubset_2 D₁ _ m) := by
    refine ⟨fun h0 => sD.1 (injectiveAevalIff (injectiveMatrix_33 ι hB.2.1) ?_), castHomInProof.2⟩
    have : aevalIff_2 ι (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 := by simp [aevalIff_2]
    rw [this]; exact h0
  obtain ⟨e, e0, en, hdetImpl⟩ := dt D (connectedComponentInSubset_2 D₁ _ m) ι N X sD hByIdentity_693 hB' rfl
  refine ⟨e, fun y => j₁ (aevalIff_2 ι y), e0, en, fun y hy => hCastHom_3 _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ hSubMembershipBound hc' k f hf
  have hf' := hj₁ Γ₁ hSubMembershipBound k f hf
  have hSmulRe : Γ₁ ≤ (connectedComponentInSubset_2 D₁ _ m).subMembership 3 := by rw [subMembershipIdentity_37]; exact hSubMembershipBound
  exact aevalIffMemMul hc coe hB' rfl hdetImpl Γ hΓ Γ₁ hSmulRe hc' k _ hf'

def matrixMulVecLin_3 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem sumIdentity_831 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : matrixMulVecLin_3 ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [matrixMulVecLin_3]

theorem matrixEqBijective {n n₁ : ℕ} (L : LieLattice n) (L₁ : LieLattice n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (smImpl : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (matrixMulVecLin_3 ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (matrixMulVecLin_3 ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have addSubgroupInProof_6 : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := addSubgroupInProof_6
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (matrixMulVecLin_3 ι ω)
  have mapDomainEqDegree : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have hByIdentity_441 : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [sumIdentity_831, sumIdentity_831, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (mapDomainEqDegree (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := smImpl K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← mapDomainEqDegree ω' hc' x y]; exact hByIdentity_441 x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have colIdentityMemValuationSubring : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hvImpl
    rw [sumIdentity_831, Fin.sum_univ_castSucc] at hvImpl
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at hvImpl
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = matrixMulVecLin_3 ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [sumIdentity_831]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right hvImpl
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at hvImpl
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, sumIdentity_831]; exact hvImpl)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ colIdentityMemValuationSubring) colIdentityMemValuationSubring

theorem matrixIdentity_1061 {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem mulIdentity_1415 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (matrixMulVecLin_3 ι ω)) : e * n = n₁ := by
  have le1Impl := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (matrixMulVecLin_3 ι ω) hb)
  rw [Module.finrank_pi_fintype] at le1Impl
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at le1Impl
  exact le1Impl

theorem detIdentity_102 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (matrixMulVecLin_3 ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let MvPolynomialCarrier_3 : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, MvPolynomialCarrier_3 *ᵥ w = matrixMulVecLin_3 ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [sumIdentity_831, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, MvPolynomialCarrier_3, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact mulIdentity_1415 ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := MvPolynomialCarrier_3.submatrix id σ.symm
  have logMvPolynomial : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = MvPolynomialCarrier_3 *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have matrixLog_2 : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 logMvPolynomial)
  let idealInProof_3 : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let AnalyticOnNhdMetricCondition : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * idealInProof_3 = idealInProof_3 * AnalyticOnNhdMetricCondition := matrixIdentity_1061 W A₁ A hA
  have hQc : idealInProof_3.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [idealInProof_3, W, Q, MvPolynomialCarrier_3]
  have k2Impl : A₁ * idealInProof_3.submatrix id σ.symm = idealInProof_3.submatrix id σ.symm * AnalyticOnNhdMetricCondition.submatrix σ.symm σ.symm := by
    calc A₁ * idealInProof_3.submatrix id σ.symm = (A₁ * idealInProof_3).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ idealInProof_3 id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (idealInProof_3 * AnalyticOnNhdMetricCondition).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul idealInProof_3 AnalyticOnNhdMetricCondition id σ.symm σ.symm σ.symm.bijective
  have hIdealDistinct_18 : (idealInProof_3.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [hQc, ← hd]
    exact (matrixLog_2.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det k2Impl
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ hIdealDistinct_18 this

theorem castHomIdentity_13 {m : ℕ} (L : LieLattice m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : MatrixMvPolynomialCondition m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, matrixMapApplyGt_3] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : MatrixMvPolynomialCondition m ℚ) j)) = (Pi.single i 1 : MatrixMvPolynomialCondition m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [singleIdentity_111 L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def SubMembershipCondition_4 : Prop := ∀ D₁ : Dt, IsStarProjectionCondition D₁ → ∀ β ∈ D₁.subMembership 3, ∀ ω : FlipCondition D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → isAlgebraicIff β.1 * ω = ω * isAlgebraicIff β.1

theorem injInjectiveMatrix (hc : Lie.PtsBijOnCondition) (coe : Lie.TailGtPolynomialCondition) (detNePow : SubMembershipCondition_4) : SubmoduleAevalIffCondition := by
  intro D D₁ ι N X sD castHomInProof hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := injectiveMatrix_33 ι hr
  have hinj := injOnInProof_3 hc coe D₁
  have pos : ∀ E : Dt, IsStarProjectionCondition E → 0 < E.n := by
    intro E toNNRealInProof
    by_contra h0
    apply toNNRealInProof.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := matrixEqBijective D.L D₁.L ι (pos D sD) h sD.2 sp
  have hcard := mulIdentity_1415 ι ω hb
  have n0 := pos D sD
  have n1 := pos D₁ castHomInProof
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y distInProof_15
  have hCStrictBound : β.1.map (Int.cast : ℤ → ℂ) * matrixInProof_781 ι = matrixInProof_781 ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * isAlgebraicIff γ.1).map (Rat.castHom ℂ) = (isAlgebraicIff β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have z1Impl : (isAlgebraicIff γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [SubgroupZModCondition.isAlgebraicIff]
    have z2Impl : (isAlgebraicIff β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [SubgroupZModCondition.isAlgebraicIff]
    rw [z1Impl, z2Impl] at e'
    exact e'.symm
  unfold Dt.castGt
  rw [aevalIffEqMatrix_5 h inj hX hy hinj distInProof_15, hy]
  apply detIdentity_102 ι ω hb
  intro a
  set A₁ := D₁.natDegreeNeEval_2 (aevalIff_2 ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (matrixInProof_781 ι *ᵥ D.co D.y₀ y) * D₁.natDegreeNeEval_2 (aevalIff_2 ι D.y₀) +
    (1 - D₁.natDegreeNeEval_2 (aevalIff_2 ι D.y₀))
  have padicIntDistinct : ∀ W : MatrixMvPolynomialCondition D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => castHomIdentity_13 D₁.L (ω a) (hω a) W
  have tendstoGtCompletion : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.natDegreeNeEval_2 w) := by
    intro w; unfold Dt.natDegreeNeEval_2 Dt.ofRealIdentity_2
    exact (((padicIntDistinct _).smul_right I).add_right ((padicIntDistinct _).pow_right 2)).smul_right _ |>.neg_right
  have k1InProof_2 : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold Dt.e2
    exact ((Commute.one_right _).add_right (padicIntDistinct W)).add_right (((padicIntDistinct W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (detNePow D₁ castHomInProof β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have z2Impl : (isAlgebraicIff β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [SubgroupZModCondition.isAlgebraicIff]
    rw [z2Impl] at e1
    exact e1.symm
  have isAdicCompleteIdeal_2 : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((tendstoGtCompletion _).mul_right cβ).mul_right (k1InProof_2 _)).mul_right (tendstoGtCompletion _)).add_right ((Commute.one_right _).sub_right (tendstoGtCompletion _))
  have hj := aevalIffEqMatrix_10 h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) hCStrictBound D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← isAdicCompleteIdeal_2.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end PureShimura.SpecialClosureComplexity
