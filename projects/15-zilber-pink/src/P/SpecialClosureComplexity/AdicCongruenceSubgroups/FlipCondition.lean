import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix

section memCentralizerIff
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]

theorem iffEndMemEigenspaceIff_3 {h y : MatrixMvPolynomialCondition n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y :=
  Module.End.mem_eigenspace_iff

theorem addMembership_62 {h y z : MatrixMvPolynomialCondition n K} {i j : ℤ} (hy : y ∈ wt L h i) (hz : z ∈ wt L h j) :
    ad L K z *ᵥ y ∈ wt L h (j + i) := by
  rw [iffEndMemEigenspaceIff_3] at hy hz ⊢
  rw [PureShimura.L.arithmeticEqMvPolynomial, hz, hy, PureShimura.L.matrixMapSmulEq, Matrix.smul_mulVec, Matrix.mulVec_smul, Int.cast_add, add_smul]

theorem yEqZero_34 {h y : MatrixMvPolynomialCondition n K} {c : ℕ} {i : ℤ} (hZImpl : Zd L c h) (hi : i ∉ Set.Icc (-c : ℤ) c)
    (hy : y ∈ wt L h i) : y = 0 := by
  have hd : Disjoint (wt L h i) (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) := by
    have hle : (⨆ j ∈ Set.Icc (-c : ℤ) c, wt L h j) ≤
        ⨆ μ ∈ {μ : K | μ ≠ (i : K)}, Module.End.eigenspace (ad L K h).mulVecLin μ := by
      refine iSup₂_le fun j hj => ?_
      have hNeInProof : (j : K) ≠ (i : K) := fun e => hi ((Int.cast_injective e) ▸ hj)
      exact le_iSup₂_of_le (f := fun μ (_ : μ ∈ {μ : K | μ ≠ (i : K)}) =>
        Module.End.eigenspace (ad L K h).mulVecLin μ) (j : K) hNeInProof le_rfl
    exact ((Module.End.eigenspaces_iSupIndep _).disjoint_biSup (x := (i : K))
      (y := {μ : K | μ ≠ (i : K)}) (by simp)).mono_right hle
  have hb : wt L h i = ⊥ := by
    have := hd
    unfold Zd at hZImpl
    rw [hZImpl, disjoint_top] at this
    exact this
  rw [hb] at hy
  exact (Submodule.mem_bot K).1 hy

theorem aEqB_34 {h : MatrixMvPolynomialCondition n K} {c : ℕ} (hZImpl : Zd L c h) {A B : FlipCondition n K}
    (hAB : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  have hk : ⊤ ≤ LinearMap.ker (A.mulVecLin - B.mulVecLin) := by
    unfold Zd at hZImpl
    rw [← hZImpl]
    exact iSup₂_le fun i hi y hy => by simp [sub_eq_zero, hAB i hi y hy]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  have := hk (Submodule.mem_top (x := v))
  simpa [sub_eq_zero] using this

def flipCondition_3 (A : FlipCondition n K) (c : K) : FlipCondition n K := 1 + c • A + (2⁻¹ : K) • (c • A) ^ 2

theorem powIdentity_360 (A : FlipCondition n K) (c : K) (v : MatrixMvPolynomialCondition n K) :
    flipCondition_3 A c *ᵥ v = v + c • (A *ᵥ v) + (2⁻¹ * c ^ 2) • (A *ᵥ A *ᵥ v) := by
  rw [flipCondition_3, smul_pow, add_mulVec, add_mulVec, one_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pow_two A, ← mulVec_mulVec, smul_smul]

theorem isNilpotentIdentity_3 {A : FlipCondition n K} (h3 : A ^ 3 = 0) (c : K) : IsNilpotent.exp (c • A) = flipCondition_3 A c := by
  have h3Impl : (c • A) ^ 3 = 0 := by rw [smul_pow, h3, smul_zero]
  have hq : ∀ M : FlipCondition n K, (2⁻¹ : ℚ) • M = (2⁻¹ : K) • M := fun M => by
    ext i j; simp [Rat.smul_def]
  rw [IsNilpotent.exp_eq_sum h3Impl, flipCondition_3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, hq]

theorem uIdentity_18 {A : FlipCondition n K} {u : MatrixMvPolynomialCondition n K} (h : A *ᵥ u = 0) (c : K) : flipCondition_3 A c *ᵥ u = u := by
  rw [powIdentity_360, h, mulVec_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem mulEqQ_3 {A Q : FlipCondition n K} (h : A * Q = 0) (c : K) : flipCondition_3 A c * Q = Q := by
  simp only [flipCondition_3, add_mul, one_mul, smul_mul_assoc, smul_pow, pow_two, mul_assoc, h, mul_zero, smul_zero,
    add_zero]

theorem commuteInProof_40 {P A : FlipCondition n K} (h : Commute P A) (c : K) : Commute P (flipCondition_3 A c) := by
  unfold flipCondition_3
  exact ((Commute.one_right _).add_right (h.smul_right c)).add_right (((h.smul_right c).pow_right 2).smul_right _)

section str
variable {X Y : FlipCondition n K} {u0 u1 primrecGtUnpair : MatrixMvPolynomialCondition n K}

theorem addEqPow_72 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = (2 : K) • u0) (h2 : X *ᵥ primrecGtUnpair = (2 : K) • u1) (c a b d : K) :
    flipCondition_3 X c *ᵥ (a • u0 + b • u1 + d • primrecGtUnpair) = (a + 2 * c * b + 2 * c ^ 2 * d) • u0 + (b + 2 * c * d) • u1 + d • primrecGtUnpair := by
  rw [powIdentity_360]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem addEqPow_61 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = primrecGtUnpair) (h2 : Y *ᵥ primrecGtUnpair = 0) (c a b d : K) :
    flipCondition_3 Y c *ᵥ (a • u0 + b • u1 + d • primrecGtUnpair) = a • u0 + (b + c * a) • u1 + (d + c * b + 2⁻¹ * c ^ 2 * a) • primrecGtUnpair := by
  rw [powIdentity_360]
  simp only [mulVec_add, mulVec_smul, h0, h1, h2, smul_zero, zero_add, add_zero]
  module

theorem addIdentity_981 (h0 : X *ᵥ u0 = 0) (h1 : X *ᵥ u1 = u0) (c a b : K) :
    flipCondition_3 X c *ᵥ (a • u0 + b • u1) = (a + c * b) • u0 + b • u1 := by
  rw [powIdentity_360]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

theorem addIdentity_753 (h0 : Y *ᵥ u0 = u1) (h1 : Y *ᵥ u1 = 0) (c a b : K) :
    flipCondition_3 Y c *ᵥ (a • u0 + b • u1) = a • u0 + (b + c * a) • u1 := by
  rw [powIdentity_360]
  simp only [mulVec_add, mulVec_smul, h0, h1, smul_zero, zero_add, add_zero]
  module

def flipCondition_4 (X Y : FlipCondition n K) (μ : K) : FlipCondition n K :=
  flipCondition_3 X μ * flipCondition_3 Y (-μ⁻¹) * flipCondition_3 X μ * flipCondition_3 X (-1) * flipCondition_3 Y 1 * flipCondition_3 X (-1)

theorem addEqPow_68 (hClosedBallMembership : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = (2 : K) • u0) (hX2 : X *ᵥ primrecGtUnpair = (2 : K) • u1)
    (hY0Impl : Y *ᵥ u0 = u1) (hHahnSeriesIdentity : Y *ᵥ u1 = primrecGtUnpair) (hOneIdentity_12 : Y *ᵥ primrecGtUnpair = 0) {μ : K} (hμ : μ ≠ 0) (a b d : K) :
    flipCondition_4 X Y μ *ᵥ (a • u0 + b • u1 + d • primrecGtUnpair) = (μ ^ 2 * a) • u0 + b • u1 + (μ⁻¹ ^ 2 * d) • primrecGtUnpair := by
  simp only [flipCondition_4, ← mulVec_mulVec, addEqPow_72 hClosedBallMembership hX1 hX2, addEqPow_61 hY0Impl hHahnSeriesIdentity hOneIdentity_12]
  match_scalars <;> field_simp <;> ring

theorem addIdentity_995 (hClosedBallMembership : X *ᵥ u0 = 0) (hX1 : X *ᵥ u1 = u0) (hY0Impl : Y *ᵥ u0 = u1) (hHahnSeriesIdentity : Y *ᵥ u1 = 0)
    {μ : K} (hμ : μ ≠ 0) (a b : K) :
    flipCondition_4 X Y μ *ᵥ (a • u0 + b • u1) = (μ * a) • u0 + (μ⁻¹ * b) • u1 := by
  simp only [flipCondition_4, ← mulVec_mulVec, addIdentity_981 hClosedBallMembership hX1, addIdentity_753 hY0Impl hHahnSeriesIdentity]
  match_scalars <;> field_simp <;> ring

theorem uIdentity_49 {u : MatrixMvPolynomialCondition n K} (hX : X *ᵥ u = 0) (hY : Y *ᵥ u = 0) (μ : K) : flipCondition_4 X Y μ *ᵥ u = u := by
  simp only [flipCondition_4, ← mulVec_mulVec, uIdentity_18 hX, uIdentity_18 hY]
end str

section triangular
variable {x E F : MatrixMvPolynomialCondition n K} (hZImpl : Zd L 2 x) (hE : E ∈ wt L x 2) (hF : F ∈ wt L x (-2))
  (hEF : ad L K E *ᵥ F = x)

include hEF in
theorem addIdentity_1081 (v : MatrixMvPolynomialCondition n K) :
    ad L K E *ᵥ ad L K F *ᵥ v = ad L K F *ᵥ ad L K E *ᵥ v + ad L K x *ᵥ v := by
  rw [PureShimura.L.arithmeticEqMvPolynomial, hEF, add_comm]

include hZImpl in
theorem yEqZero_27 {y : MatrixMvPolynomialCondition n K} {i : ℤ} (hi : 2 < i ∨ i < -2) (hy : y ∈ wt L x i) : y = 0 :=
  yEqZero_34 hZImpl (fun h => by obtain ⟨h1, h2⟩ := h; push_cast at h1 h2; omega) hy

include hZImpl hE in
theorem powEqZero_19 : ad L K E ^ 3 = 0 := aEqB_34 hZImpl fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact yEqZero_27 hZImpl (i := 2 + (2 + (2 + i))) (by omega) (addMembership_62 (addMembership_62 (addMembership_62 hy hE) hE) hE)

include hZImpl hF in
theorem powEqZero_21 : ad L K F ^ 3 = 0 := aEqB_34 hZImpl fun i hi y hy => by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h2
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
  exact yEqZero_27 hZImpl (i := -2 + (-2 + (-2 + i))) (by omega) (addMembership_62 (addMembership_62 (addMembership_62 hy hF) hF) hF)

include hZImpl hE hF hEF in
theorem addMembershipAddIdentityEq_2 {u : MatrixMvPolynomialCondition n K} (hu : u ∈ wt L x 2) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u ∧
    ad L K E *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = (2 : K) • ad L K F *ᵥ u ∧ ad L K F *ᵥ ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := yEqZero_27 hZImpl (i := 2 + 2) (by norm_num) (addMembership_62 hu hE)
  have b : ad L K E *ᵥ ad L K F *ᵥ u = (2 : K) • u := by
    rw [addIdentity_1081 hEF, a, mulVec_zero, zero_add, iffEndMemEigenspaceIff_3.1 hu]; norm_num
  refine ⟨a, b, ?_, yEqZero_27 hZImpl (i := -2 + (-2 + (-2 + 2))) (by norm_num)
    (addMembership_62 (addMembership_62 (addMembership_62 hu hF) hF) hF)⟩
  rw [addIdentity_1081 hEF, b, mulVec_smul, iffEndMemEigenspaceIff_3.1 (addMembership_62 hu hF)]; norm_num

include hZImpl hE hF hEF in
theorem addMembershipAddIdentityEq {u : MatrixMvPolynomialCondition n K} (hu : u ∈ wt L x 1) : ad L K E *ᵥ u = 0 ∧ ad L K E *ᵥ ad L K F *ᵥ u = u ∧
    ad L K F *ᵥ ad L K F *ᵥ u = 0 := by
  have a : ad L K E *ᵥ u = 0 := yEqZero_27 hZImpl (i := 2 + 1) (by norm_num) (addMembership_62 hu hE)
  refine ⟨a, ?_, yEqZero_27 hZImpl (i := -2 + (-2 + 1)) (by norm_num) (addMembership_62 (addMembership_62 hu hF) hF)⟩
  rw [addIdentity_1081 hEF, a, mulVec_zero, zero_add, iffEndMemEigenspaceIff_3.1 hu, Int.cast_one, one_smul]

include hZImpl hF hEF in
theorem zEqZero_19 {z : MatrixMvPolynomialCondition n K} (hz : z ∈ wt L x (-2)) (hValueEqZero_22 : ad L K E *ᵥ z = 0) : z = 0 := by
  have h0 : ad L K F *ᵥ z = 0 := yEqZero_27 hZImpl (i := -2 + -2) (by norm_num) (addMembership_62 hz hF)
  have h := addIdentity_1081 hEF z
  rw [h0, mulVec_zero, hValueEqZero_22, mulVec_zero, zero_add, iffEndMemEigenspaceIff_3.1 hz] at h
  have h' := h.symm
  rw [smul_eq_zero] at h'
  exact h'.resolve_left (by norm_num)

include hZImpl hE hF hEF in
theorem powIdentity_374 {μ : K} (hμ : μ ≠ 0) {i : ℤ} (hi : i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ)) {y : MatrixMvPolynomialCondition n K}
    (hy : y ∈ wt L x i) : flipCondition_4 (ad L K E) (ad L K F) μ *ᵥ y = μ ^ i • y := by
  obtain ⟨h1, h2⟩ := hi
  push_cast at h1 h2
  interval_cases i
  ·
    have hMvPolynomialEqZero_3 : ad L K F *ᵥ y = 0 := yEqZero_27 hZImpl (i := -2 + -2) (by norm_num) (addMembership_62 hy hF)
    have e1 : ad L K F *ᵥ ad L K E *ᵥ y = (2 : K) • y := by
      have h := addIdentity_1081 hEF y
      rw [hMvPolynomialEqZero_3, mulVec_zero, iffEndMemEigenspaceIff_3.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_ofNat, neg_smul, add_neg_eq_zero] at h3
      exact h3
    have hw : ad L K E *ᵥ y ∈ wt L x 0 := by simpa using addMembership_62 hy hE
    have e2 : ad L K F *ᵥ ad L K E *ᵥ ad L K E *ᵥ y = (2 : K) • ad L K E *ᵥ y := by
      have h := addIdentity_1081 hEF (ad L K E *ᵥ y)
      rw [e1, iffEndMemEigenspaceIff_3.1 hw, Int.cast_zero, zero_smul, add_zero, mulVec_smul] at h
      exact h.symm
    obtain ⟨u, hu⟩ : ∃ u, u = (4⁻¹ : K) • ad L K E *ᵥ ad L K E *ᵥ y := ⟨_, rfl⟩
    have hu2 : u ∈ wt L x 2 := by
      rw [hu]; exact Submodule.smul_mem _ _ (by simpa using addMembership_62 (addMembership_62 hy hE) hE)
    have hyuImpl : ad L K F *ᵥ ad L K F *ᵥ u = y := by
      rw [hu, mulVec_smul, mulVec_smul, e2, mulVec_smul, e1, smul_smul, smul_smul]; norm_num
    obtain ⟨a, b, c, d⟩ := addMembershipAddIdentityEq_2 hZImpl hE hF hEF hu2
    have := addEqPow_68 a b c rfl rfl d hμ 0 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, hyuImpl] at this
    rw [this]; simp [_root_.zpow_neg, _root_.inv_pow]
  ·
    have hMvPolynomialEqZero_3 : ad L K F *ᵥ y = 0 := yEqZero_27 hZImpl (i := -2 + -1) (by norm_num) (addMembership_62 hy hF)
    have hu1 : ad L K E *ᵥ y ∈ wt L x 1 := by simpa using addMembership_62 hy hE
    have hyuImpl : ad L K F *ᵥ ad L K E *ᵥ y = y := by
      have h := addIdentity_1081 hEF y
      rw [hMvPolynomialEqZero_3, mulVec_zero, iffEndMemEigenspaceIff_3.1 hy] at h
      have h3 := h.symm
      simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, add_neg_eq_zero] at h3
      exact h3
    obtain ⟨a, b, c⟩ := addMembershipAddIdentityEq hZImpl hE hF hEF hu1
    have := addIdentity_995 a b rfl c hμ 0 1
    simp only [zero_smul, zero_add, one_smul, mul_one, mul_zero, hyuImpl] at this
    rw [this, _root_.zpow_neg_one]
  ·
    have hu2 : (2⁻¹ : K) • ad L K E *ᵥ y ∈ wt L x 2 := Submodule.smul_mem _ _ (by simpa using addMembership_62 hy hE)
    obtain ⟨u, hu⟩ : ∃ u, u = (2⁻¹ : K) • ad L K E *ᵥ y := ⟨_, rfl⟩
    rw [← hu] at hu2
    obtain ⟨a, b, c, d⟩ := addMembershipAddIdentityEq_2 hZImpl hE hF hEF hu2
    obtain ⟨r, hr⟩ : ∃ r, r = y - ad L K F *ᵥ u := ⟨_, rfl⟩
    have hr0 : r ∈ wt L x 0 := by
      rw [hr]; exact sub_mem hy (by simpa using addMembership_62 hu2 hF)
    have hAlgebraMapIdentity_10 : ad L K E *ᵥ r = 0 := by
      rw [hr, mulVec_sub, b, hu, smul_smul]; norm_num
    have hElimEqBy : ad L K F *ᵥ r = 0 := by
      refine zEqZero_19 hZImpl hF hEF (by simpa using addMembership_62 hr0 hF) ?_
      rw [addIdentity_1081 hEF, hAlgebraMapIdentity_10, mulVec_zero, iffEndMemEigenspaceIff_3.1 hr0, Int.cast_zero, zero_smul, add_zero]
    have distInProof_13 : y = ad L K F *ᵥ u + r := by rw [hr]; abel
    have := addEqPow_68 a b c rfl rfl d hμ 0 1 0
    simp only [zero_smul, zero_add, add_zero, one_smul, mul_zero] at this
    rw [distInProof_13, mulVec_add, this, uIdentity_49 hAlgebraMapIdentity_10 hElimEqBy, _root_.zpow_zero, one_smul]
  ·
    obtain ⟨a, b, c⟩ := addMembershipAddIdentityEq hZImpl hE hF hEF hy
    have := addIdentity_995 a b rfl c hμ 1 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this, _root_.zpow_one]
  ·
    obtain ⟨a, b, c, d⟩ := addMembershipAddIdentityEq_2 hZImpl hE hF hEF hy
    have := addEqPow_68 a b c rfl rfl d hμ 1 0 0
    simp only [zero_smul, add_zero, one_smul, mul_one, mul_zero] at this
    rw [this]; norm_num
end triangular

theorem mulIdentity_568 {E : MatrixMvPolynomialCondition n K} {Z : FlipCondition n K} (hz : Z ∈ cenImpl L K) (hEIdentity_2 : Z *ᵥ E = E) :
    ad L K E * Z = ad L K E := by
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : ad L K E * Z = Z * ad L K E := (hz E).symm
  have h2 : ad L K E *ᵥ v = Z *ᵥ ad L K E *ᵥ v := by
    calc ad L K E *ᵥ v = -(ad L K v *ᵥ E) := PureShimura.L.mulVecDotProductEq E v
      _ = -(ad L K v *ᵥ Z *ᵥ E) := by rw [hEIdentity_2]
      _ = -(Z *ᵥ ad L K v *ᵥ E) := by rw [mulVec_mulVec, ← hz v, ← mulVec_mulVec]
      _ = Z *ᵥ ad L K E *ᵥ v := by rw [PureShimura.L.mulVecDotProductEq E v, mulVec_neg]
  rw [mulVec_mulVec, h1, ← mulVec_mulVec, ← h2]
end memCentralizerIff

theorem xIdentityTwo_2 (xIdentity_6 : MvPolynomialSubgroupCondition_2) : MvPolynomialSubgroupCondition_23 := by
  intro c
  obtain ⟨C, hC⟩ := xIdentity_6 c
  refine ⟨0, fun _ _ => ⟨0, ?_⟩⟩
  intro n L l _inst a β B δ w t d hB
  obtain ⟨hIdealIdentityNotMem, -, hex⟩ := hC n L ℚ_[l] (subIffIdeal l) (l ^ β) d.ok.1
  have ty := d.ty.1
  obtain ⟨-, hE2Impl, hMap_2, hEF, -⟩ := ty.two hB
  obtain ⟨-, hZ2, -, idealSpan_49, isHomogeneousInProof_97⟩ := ty.cardIdentityEqZero
  have hl : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨μ, fractionalIdeal_5⟩ : ∃ μ : ℚ_[l], μ = (l : ℚ_[l]) ^ a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by rw [fractionalIdeal_5]; exact pow_ne_zero _ hl
  have E3 := powEqZero_19 hZ2 hE2Impl
  have hscalarImpl := powEqZero_21 hZ2 hMap_2
  have inlInProof_2 : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = flipCondition_3 (ad L ℚ_[l] d.E) c ∧ matrixInProof_7 L (c • d.E) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.E)) := ⟨3, by rw [PureShimura.L.matrixMapSmulEq, smul_pow, E3, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrixMapSmulEq, isNilpotentIdentity_3 E3], hg⟩
  have equivFinInProof : ∀ c : ℚ_[l], ∃ g : GL (Fin n) ℚ_[l], g.1 = flipCondition_3 (ad L ℚ_[l] d.F) c ∧ matrixInProof_7 L (c • d.F) g := fun c => by
    have hn : IsNilpotent (ad L ℚ_[l] (c • d.F)) := ⟨3, by rw [PureShimura.L.matrixMapSmulEq, smul_pow, hscalarImpl, smul_zero]⟩
    obtain ⟨g, hg, -⟩ := hex _ hn
    exact ⟨g, by rw [hg.2, PureShimura.L.matrixMapSmulEq, isNilpotentIdentity_3 hscalarImpl], hg⟩
  choose hLocEqVIdentity hMatrixIdentity_50 using inlInProof_2
  choose hConeIdentity hConstantHGenus using equivFinInProof
  have submoduleZMod_6 : ∀ c, (hLocEqVIdentity c).1 = flipCondition_3 (ad L ℚ_[l] d.E) c := fun c => (hMatrixIdentity_50 c).1
  have zMod_25 : ∀ c, (hConeIdentity c).1 = flipCondition_3 (ad L ℚ_[l] d.F) c := fun c => (hConstantHGenus c).1
  have matrixSumApply : ∀ c, hLocEqVIdentity c ∈ subgroupInProof_27 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hMatrixIdentity_50 c).2⟩
  have mF : ∀ c, hConeIdentity c ∈ subgroupInProof_27 L ℚ_[l] := fun c => Subgroup.subset_closure ⟨_, (hConstantHGenus c).2⟩
  have hT : d.t₀ = hLocEqVIdentity μ * hConeIdentity (-μ⁻¹) * hLocEqVIdentity μ * hLocEqVIdentity (-1) * hConeIdentity 1 * hLocEqVIdentity (-1) := by
    refine Units.ext ?_
    simp only [Units.val_mul, submoduleZMod_6, zMod_25]
    refine aEqB_34 hZ2 fun i hi y hy => ?_
    rw [d.tt.2.2 i y hy]
    change _ = flipCondition_4 (ad L _ d.E) (ad L _ d.F) μ *ᵥ y
    rw [powIdentity_374 hZ2 hE2Impl hMap_2 hEF hμ hi hy, fractionalIdeal_5, ← _root_.zpow_natCast, ← _root_.zpow_mul]
  have hSubgroupEqBy : t ∈ subgroupInProof_27 L ℚ_[l] := by
    rw [d.tt.2.1 hB, hT]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (matrixSumApply _) (mF _)) (matrixSumApply _)) (matrixSumApply _)) (mF _)) (matrixSumApply _)
  obtain ⟨s, hs⟩ : ∃ s, s = hLocEqVIdentity 1 * hConeIdentity (-1) * hLocEqVIdentity 1 := ⟨_, rfl⟩
  have hsG : s ∈ G L ℚ_[l] := hIdealIdentityNotMem (by rw [hs]; exact mul_mem (mul_mem (matrixSumApply _) (mF _)) (matrixSumApply _))
  have hInrEqInl_2 : s.1 = flipCondition_3 (ad L ℚ_[l] d.E) 1 * flipCondition_3 (ad L ℚ_[l] d.F) (-1) * flipCondition_3 (ad L ℚ_[l] d.E) 1 := by
    rw [hs]; simp only [Units.val_mul, submoduleZMod_6, zMod_25]
  have hXIdentity_6 : ad L ℚ_[l] d.E *ᵥ d.x = -((2 : ℚ_[l]) • d.E) := by
    rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 hE2Impl]; norm_num
  have hXE : ad L ℚ_[l] d.E *ᵥ d.E = 0 := PureShimura.L.valueEqZero_5 _
  have hStarIdentity_2 : ad L ℚ_[l] d.F *ᵥ d.x = (2 : ℚ_[l]) • d.F := by
    rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 hMap_2]; norm_num
  have hYE : ad L ℚ_[l] d.F *ᵥ d.E = -d.x := by rw [PureShimura.L.mulVecDotProductEq, hEF]
  have edgeInProof_8 : ad L ℚ_[l] d.F *ᵥ d.F = 0 := PureShimura.L.valueEqZero_5 _
  have hsx : s.1 *ᵥ d.x = -d.x := by
    have s1 : flipCondition_3 (ad L ℚ_[l] d.E) 1 *ᵥ d.x = d.x - (2 : ℚ_[l]) • d.E := by
      rw [powIdentity_360]; simp only [hXIdentity_6, hXE, mulVec_neg, mulVec_smul, smul_zero, neg_zero]; module
    have s2 : flipCondition_3 (ad L ℚ_[l] d.F) (-1) *ᵥ (d.x - (2 : ℚ_[l]) • d.E) = -d.x - (2 : ℚ_[l]) • d.E := by
      rw [powIdentity_360]; simp only [mulVec_sub, mulVec_add, mulVec_neg, mulVec_smul, hStarIdentity_2, hYE, edgeInProof_8, smul_zero]; module
    have s3Impl : flipCondition_3 (ad L ℚ_[l] d.E) 1 *ᵥ (-d.x - (2 : ℚ_[l]) • d.E) = -d.x := by
      rw [powIdentity_360]; simp only [mulVec_sub, mulVec_neg, mulVec_smul, hXIdentity_6, hXE, smul_zero, neg_zero, sub_zero]; module
    rw [hInrEqInl_2, ← mulVec_mulVec, ← mulVec_mulVec, s1, s2, s3Impl]
  have hHs : PureShimura.L.MvPolynomialIsHomogeneousCondition L s.1 := hsG.1.1
  have hMulMemAdjoin : ∀ {i : ℤ} {y : MatrixMvPolynomialCondition n ℚ_[l]}, y ∈ wt L d.x i → s.1 *ᵥ y ∈ wt L d.x (-i) := fun {i y} hy => by
    have e := congrArg (· *ᵥ y) (hHs d.x)
    simp only [← mulVec_mulVec, hsx, PureShimura.L.matrixMapNegEq, neg_mulVec, iffEndMemEigenspaceIff_3.1 hy, mulVec_smul] at e
    rw [iffEndMemEigenspaceIff_3, Int.cast_neg, neg_smul, e, neg_neg]
  have hMvPolynomialIdentity_7 : ad L ℚ_[l] d.E *ᵥ d.h = 0 := by rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 idealSpan_49]; simp
  have hLogHeightIdentity_2 : ad L ℚ_[l] d.F *ᵥ d.h = 0 := by rw [PureShimura.L.mulVecDotProductEq, iffEndMemEigenspaceIff_3.1 isHomogeneousInProof_97]; simp
  have hsh : s.1 *ᵥ d.h = d.h := by
    rw [hInrEqInl_2, ← mulVec_mulVec, ← mulVec_mulVec, uIdentity_18 hMvPolynomialIdentity_7, uIdentity_18 hLogHeightIdentity_2, uIdentity_18 hMvPolynomialIdentity_7]
  have hRangeIdentityIdentity_2 : s ∈ rangeIdentity_2 d.h := ⟨hsh, by
    change (s⁻¹).1 *ᵥ d.h = d.h
    conv_lhs => rw [← hsh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]⟩
  have hMemCentralizerIff_2 : d.e₁ *ᵥ d.E = d.E := by
    rw [← ty.mem.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hMemCentralizerIff : d.e₁ *ᵥ d.F = d.F := by
    rw [← ty.mem.2.2.1, mulVec_mulVec, d.cut.2.2.1]
  have hXe : ad L ℚ_[l] d.E * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, mulIdentity_568 d.cut.1 hMemCentralizerIff_2, sub_self]
  have hDifferentiableOnIdentity : ad L ℚ_[l] d.F * (1 - d.e₁) = 0 := by
    rw [mul_sub, mul_one, mulIdentity_568 d.cut.1 hMemCentralizerIff, sub_self]
  have hMulEqSub : s.1 * (1 - d.e₁) = 1 - d.e₁ := by
    rw [hInrEqInl_2, mul_assoc, mul_assoc, mulEqQ_3 hXe, mulEqQ_3 hDifferentiableOnIdentity, mulEqQ_3 hXe]
  have hsδ : s ∈ comapIffValuation_2 {δ.1} := (d.ww.2.2 s hsG).1 hMulEqSub hRangeIdentityIdentity_2
  have hAevalEqAlgebraMap_4 : PureShimura.L.MvPolynomialIsHomogeneousCondition L w.1 := d.ww.1.1.1
  have hwE : w.1 *ᵥ d.E = d.E := by rw [← ty.mem.2.1, mulVec_mulVec, d.ww.2.1]
  have withZeroInProof : w.1 *ᵥ d.F = d.F := by rw [← ty.mem.2.2.1, mulVec_mulVec, d.ww.2.1]
  have hValuationIdentity_7 : Commute w.1 (ad L ℚ_[l] d.E) := by
    show w.1 * ad L ℚ_[l] d.E = ad L ℚ_[l] d.E * w.1
    rw [hAevalEqAlgebraMap_4 d.E, hwE]
  have hLamIdentity_11 : Commute w.1 (ad L ℚ_[l] d.F) := by
    show w.1 * ad L ℚ_[l] d.F = ad L ℚ_[l] d.F * w.1
    rw [hAevalEqAlgebraMap_4 d.F, withZeroInProof]
  have hws : Commute w.1 s.1 := by
    rw [hInrEqInl_2]; exact ((commuteInProof_40 hValuationIdentity_7 1).mul_right (commuteInProof_40 hLamIdentity_11 (-1))).mul_right (commuteInProof_40 hValuationIdentity_7 1)
  have hByIdentity_177 : s ∈ comapIffValuation_2 {δ.1, w.1} := by
    obtain ⟨h1, h2⟩ := hsδ
    have h1Impl : (s : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h1
    have h2' : ((s⁻¹ : GL (Fin n) ℚ_[l]) : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1} := h2
    refine ⟨show (s : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_,
      show ((s⁻¹ : GL (Fin n) ℚ_[l]) : FlipCondition n ℚ_[l]) ∈ Submonoid.centralizer {δ.1, w.1} from
      Submonoid.mem_centralizer_iff.2 fun g hg => ?_⟩
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h1Impl _ (Set.mem_singleton _)
      · exact hws.eq
    · rcases hg with rfl | rfl
      · exact Submonoid.mem_centralizer_iff.1 h2' _ (Set.mem_singleton _)
      · exact hws.units_inv_right.eq
  refine ⟨hSubgroupEqBy, s, ⟨hsG, hByIdentity_177⟩, ?_⟩
  rw [d.tt.2.1 hB, mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
  refine Units.ext ?_
  simp only [Units.val_mul]
  refine aEqB_34 hZ2 fun i _ y hy => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, d.tt.2.2 i y hy, mulVec_smul, mulVec_smul, d.tt.2.2 (-i) _ (hMulMemAdjoin hy),
    smul_smul, ← _root_.zpow_add₀ hl, show (a : ℤ) * i + a * -i = 0 by ring, _root_.zpow_zero, one_smul]

theorem xIdentity_82 (xIdentity_6 : MvPolynomialSubgroupCondition_2) : MvPolynomialSubgroupCondition_23 := xIdentityTwo_2 xIdentity_6

end PureShimura.AdicIndexBounds
