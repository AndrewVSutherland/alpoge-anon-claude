import Mathlib
import P.PureShimuraVarieties.SymplecticEmbeddings.FreeAlgebraN
import P.PureShimuraVarieties.SymplecticEmbeddings.SubSubmoduleCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl
open Matrix

section
variable {n : ℕ} (L : LieLattice n) {R : Type} [Field R] [CharZero R]

theorem negApplyNegSmulEq (x : MatrixMvPolynomialCondition n R) : ad L R (-x) = -ad L R x := by
  simp only [ad, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem addIdentity_1103 (y a b : MatrixMvPolynomialCondition n R) : ad L R y *ᵥ (ad L R a *ᵥ b) =
    ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b := by
  rw [mulIdentity_668, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem addIdentity_1235 (y : MatrixMvPolynomialCondition n R) (p q : MatrixMvPolynomialCondition n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R y *ᵥ (ad L R y *ᵥ (ad L R p *ᵥ q)) =
      (-2 : R) • (ad L R p *ᵥ q) + (2 : R) • (ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q)) := by
  have d : ∀ a b, ad L R y *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (ad L R y *ᵥ b) + ad L R (ad L R y *ᵥ a) *ᵥ b :=
    fun a b => addIdentity_1103 L y a b
  rw [d p q, Matrix.mulVec_add, d p (ad L R y *ᵥ q), d (ad L R y *ᵥ p) q, hp, hq, negApplyNegSmulEq, Matrix.neg_mulVec,
    Matrix.mulVec_neg]
  module

theorem addIdentityEq_5 (y : MatrixMvPolynomialCondition n R) (h3 : ad L R y ^ 3 = -ad L R y) (p q : MatrixMvPolynomialCondition n R)
    (hp : ad L R y *ᵥ (ad L R y *ᵥ p) = -p) (hq : ad L R y *ᵥ (ad L R y *ᵥ q) = -q) :
    ad L R (ad L R y *ᵥ p) *ᵥ (ad L R y *ᵥ q) = ad L R p *ᵥ q := by
  set A := ad L R y with hA
  set w := ad L R p *ᵥ q with hw
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => addIdentity_1103 L y a b
  have h1 : A *ᵥ w = ad L R p *ᵥ (A *ᵥ q) + ad L R (A *ᵥ p) *ᵥ q := d p q
  have h2 : A *ᵥ (A *ᵥ w) = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by
    rw [h1, Matrix.mulVec_add, d p (A *ᵥ q), d (A *ᵥ p) q, hp, hq, negApplyNegSmulEq, Matrix.neg_mulVec, Matrix.mulVec_neg]
    module
  have h3Impl : A *ᵥ (A *ᵥ (A *ᵥ w)) = -(A *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have h4 : A *ᵥ (A *ᵥ (A *ᵥ w)) = (-4 : R) • (A *ᵥ w) := by
    rw [h2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, d (A *ᵥ p) (A *ᵥ q), hp, hq, negApplyNegSmulEq,
      Matrix.neg_mulVec, Matrix.mulVec_neg, h1]
    module
  have h5 : A *ᵥ w = 0 := by
    have : (3 : R) • (A *ᵥ w) = 0 := by
      have e := h3Impl.symm.trans h4
      calc (3 : R) • (A *ᵥ w) = -(A *ᵥ w) - (-4 : R) • (A *ᵥ w) := by module
        _ = 0 := by rw [e, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have h6Impl : A *ᵥ (A *ᵥ w) = 0 := by rw [h5, Matrix.mulVec_zero]
  rw [h6Impl] at h2
  have : (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q) - w) = 0 := by
    rw [smul_sub]
    calc (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) - (2 : R) • w = (-2 : R) • w + (2 : R) • (ad L R (A *ᵥ p) *ᵥ (A *ᵥ q)) := by module
      _ = 0 := h2.symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_left (by norm_num))

theorem powIdentity_974 (y : MatrixMvPolynomialCondition n R) (h3 : ad L R y ^ 3 = -ad L R y) (u v : MatrixMvPolynomialCondition n R) :
    (1 + (2 : R) • ad L R y ^ 2) *ᵥ (ad L R u *ᵥ v) =
      ad L R ((1 + (2 : R) • ad L R y ^ 2) *ᵥ u) *ᵥ ((1 + (2 : R) • ad L R y ^ 2) *ᵥ v) := by
  set A := ad L R y with hA
  have polynomialMvPolynomial : ∀ x, (1 + (2 : R) • A ^ 2) *ᵥ x = x + (2 : R) • (A *ᵥ (A *ᵥ x)) := by
    intro x
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
  have a3 : ∀ x, A *ᵥ (A *ᵥ (A *ᵥ x)) = -(A *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show A * A * A = A ^ 3 by rw [pow_succ, pow_two], h3, Matrix.neg_mulVec]
  have d : ∀ a b, A *ᵥ (ad L R a *ᵥ b) = ad L R a *ᵥ (A *ᵥ b) + ad L R (A *ᵥ a) *ᵥ b := fun a b => addIdentity_1103 L y a b
  set u0 := u + A *ᵥ (A *ᵥ u)
  set u1 := -(A *ᵥ (A *ᵥ u))
  set v0 := v + A *ᵥ (A *ᵥ v)
  set v1 := -(A *ᵥ (A *ᵥ v))
  have hu : u = u0 + u1 := by simp [u0, u1]
  have hvImpl : v = v0 + v1 := by simp [v0, v1]
  have hu0 : A *ᵥ u0 = 0 := by simp only [u0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hv0Impl : A *ᵥ v0 = 0 := by simp only [v0, Matrix.mulVec_add, a3, add_neg_cancel]
  have hu1 : A *ᵥ (A *ᵥ u1) = -u1 := by simp only [u1, Matrix.mulVec_neg, a3, neg_neg]
  have hv1 : A *ᵥ (A *ᵥ v1) = -v1 := by simp only [v1, Matrix.mulVec_neg, a3, neg_neg]
  have submoduleInProof_36 : (1 + (2 : R) • A ^ 2) *ᵥ u = u0 - u1 := by rw [polynomialMvPolynomial]; simp only [u0, u1]; module
  have fderivEqAdd : (1 + (2 : R) • A ^ 2) *ᵥ v = v0 - v1 := by rw [polynomialMvPolynomial]; simp only [v0, v1]; module
  have k := addIdentityEq_5 L y h3 u1 v1 hu1 hv1
  have z0 : ad L R (0 : MatrixMvPolynomialCondition n R) = 0 := by simp [ad]
  have mulIdentity_22 : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v0)) = 0 := by rw [d u0 v0, hu0, hv0Impl, z0, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Matrix.mulVec_zero]
  have hPermIdentity : A *ᵥ (A *ᵥ (ad L R u0 *ᵥ v1)) = -(ad L R u0 *ᵥ v1) := by
    rw [d u0 v1, hu0, z0, Matrix.zero_mulVec, add_zero, d u0 (A *ᵥ v1), hu0, z0, Matrix.zero_mulVec, add_zero, hv1,
      Matrix.mulVec_neg]
  have subNeZero : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v0)) = -(ad L R u1 *ᵥ v0) := by
    rw [d u1 v0, hv0Impl, Matrix.mulVec_zero, zero_add, d (A *ᵥ u1) v0, hv0Impl, Matrix.mulVec_zero, zero_add, hu1, negApplyNegSmulEq,
      Matrix.neg_mulVec]
  have e11 : A *ᵥ (A *ᵥ (ad L R u1 *ᵥ v1)) = 0 := by
    have e := addIdentity_1235 L y u1 v1 hu1 hv1
    rw [k] at e
    rw [e]
    module
  have hbrImpl : ∀ a b c e : MatrixMvPolynomialCondition n R, ad L R (a + b) *ᵥ (c + e) =
      ad L R a *ᵥ c + ad L R a *ᵥ e + ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [addIdentity_576, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    abel
  have hbs : ∀ a b c e : MatrixMvPolynomialCondition n R, ad L R (a - b) *ᵥ (c - e) =
      ad L R a *ᵥ c - ad L R a *ᵥ e - ad L R b *ᵥ c + ad L R b *ᵥ e := by
    intro a b c e
    rw [sub_eq_add_neg, sub_eq_add_neg, hbrImpl, negApplyNegSmulEq, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
      Matrix.mulVec_neg]
    abel
  have L1 : ad L R u *ᵥ v = ad L R u0 *ᵥ v0 + ad L R u0 *ᵥ v1 + ad L R u1 *ᵥ v0 + ad L R u1 *ᵥ v1 := by
    rw [← hbrImpl, ← hu, ← hvImpl]
  rw [submoduleInProof_36, fderivEqAdd, hbs, polynomialMvPolynomial, L1]
  simp only [Matrix.mulVec_add]
  rw [mulIdentity_22, hPermIdentity, subNeZero, e11]
  module
end

theorem elimEqZero_9 {n : ℕ} (X U elimInProof_4 SubmoduleMemPtsCondition : FlipCondition n ℂ) (evalInProof_31 : X * U = U * X) (ecInProof_2 : X * elimInProof_4 = elimInProof_4 * X) (hAddGt : U * SubmoduleMemPtsCondition = SubmoduleMemPtsCondition * U) :
    ((X * SubmoduleMemPtsCondition - SubmoduleMemPtsCondition * X) * (U * elimInProof_4 - elimInProof_4 * U)).trace = 0 := by
  have e1 : (X * SubmoduleMemPtsCondition * elimInProof_4 * U).trace = (X * SubmoduleMemPtsCondition * U * elimInProof_4).trace := by
    rw [Matrix.trace_mul_comm (X * SubmoduleMemPtsCondition * elimInProof_4) U]
    rw [show U * (X * SubmoduleMemPtsCondition * elimInProof_4) = X * SubmoduleMemPtsCondition * U * elimInProof_4 by
      rw [← mul_assoc, ← mul_assoc, ← evalInProof_31, mul_assoc X U SubmoduleMemPtsCondition, hAddGt, ← mul_assoc]]
  have e2 : (SubmoduleMemPtsCondition * X * elimInProof_4 * U).trace = (SubmoduleMemPtsCondition * X * U * elimInProof_4).trace := by
    rw [Matrix.trace_mul_comm (SubmoduleMemPtsCondition * X * elimInProof_4) U]
    rw [show U * (SubmoduleMemPtsCondition * X * elimInProof_4) = SubmoduleMemPtsCondition * X * U * elimInProof_4 by
      rw [← mul_assoc, ← mul_assoc, hAddGt, mul_assoc SubmoduleMemPtsCondition U X, ← evalInProof_31, ← mul_assoc]]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [e1, e2]
  ring

section
variable (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ)

theorem comapIdentityEqOfRealHom_5 (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℂ (comapIdentity x) = (ad D.L ℝ x).map Complex.ofRealHom := by
  ext i j
  simp [ad, comapIdentity, Matrix.sum_apply]

theorem ofRealHomIdentity : isKillingDistinct D.L ℂ = (isKillingDistinct D.L ℝ).map Complex.ofRealHom := by
  ext i j
  simp [isKillingDistinct]

theorem comapIdentityIdentity_47 (hy : y ∈ D.X) : ad D.L ℂ (comapIdentity y) ^ 3 = -ad D.L ℂ (comapIdentity y) := by
  obtain ⟨h3, -⟩ : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  rw [comapIdentityEqOfRealHom_5, ← Matrix.map_pow, h3, Matrix.map_neg _ (map_neg Complex.ofRealHom)]

def comapIdentity_40 : FlipCondition D.n ℂ := 1 + (2 : ℂ) • ad D.L ℂ (comapIdentity y) ^ 2

def comapIdentityStar (x : MatrixMvPolynomialCondition D.n ℂ) : MatrixMvPolynomialCondition D.n ℂ := -(comapIdentity_40 D y *ᵥ star x)

theorem comapIdentityEqOfRealHom_6 : comapIdentity_40 D y = (1 + (2 : ℝ) • ad D.L ℝ y ^ 2).map Complex.ofRealHom := by
  unfold comapIdentity_40
  rw [comapIdentityEqOfRealHom_5]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, pow_two, Matrix.mul_apply]

theorem starEqOfRealHom (M : FlipCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℂ) :
    star (M.map Complex.ofRealHom *ᵥ x) = M.map Complex.ofRealHom *ᵥ star x := by
  ext i
  simp [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]

theorem starIdentity_35 (x z : MatrixMvPolynomialCondition D.n ℂ) : star (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (star x) *ᵥ star z := by
  ext k
  simp [Matrix.mulVec, dotProduct, sumIdentity_291, Pi.star_apply, star_sum, star_mul', Complex.star_def]

theorem comapIdentityIdentity_56 (x : MatrixMvPolynomialCondition D.n ℂ) :
    comapIdentity_40 D y *ᵥ x = x + (2 : ℂ) • (ad D.L ℂ (comapIdentity y) *ᵥ (ad D.L ℂ (comapIdentity y) *ᵥ x)) := by
  unfold comapIdentity_40
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]

theorem comapIdentityIdentity_70 (hy : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℂ) :
    ad D.L ℂ (comapIdentity y) *ᵥ (ad D.L ℂ (comapIdentity y) *ᵥ (ad D.L ℂ (comapIdentity y) *ᵥ x)) = -(ad D.L ℂ (comapIdentity y) *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    show ad D.L ℂ (comapIdentity y) * ad D.L ℂ (comapIdentity y) * ad D.L ℂ (comapIdentity y) = ad D.L ℂ (comapIdentity y) ^ 3 by rw [pow_succ, pow_two],
    comapIdentityIdentity_47 D y hy, Matrix.neg_mulVec]

theorem comapIdentityEqX (hy : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℂ) : comapIdentity_40 D y *ᵥ (comapIdentity_40 D y *ᵥ x) = x := by
  rw [comapIdentityIdentity_56 D y x, comapIdentityIdentity_56, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    comapIdentityIdentity_70 D y hy (ad D.L ℂ (comapIdentity y) *ᵥ x)]
  module

theorem xIdentity_217 (hy : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℂ) : comapIdentityStar D y (comapIdentityStar D y x) = x := by
  unfold comapIdentityStar
  rw [star_neg, comapIdentityEqOfRealHom_6, starEqOfRealHom, star_star, ← comapIdentityEqOfRealHom_6, Matrix.mulVec_neg, neg_neg, comapIdentityEqX D y hy]

theorem unfoldStarIdentityEq (hy : y ∈ D.X) (x z : MatrixMvPolynomialCondition D.n ℂ) :
    comapIdentityStar D y (ad D.L ℂ x *ᵥ z) = ad D.L ℂ (comapIdentityStar D y z) *ᵥ comapIdentityStar D y x := by
  unfold comapIdentityStar
  rw [starIdentity_35]
  unfold comapIdentity_40
  rw [powIdentity_974 D.L (comapIdentity y) (comapIdentityIdentity_47 D y hy), negApplyNegSmulEq, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  conv_rhs => rw [matrixMulVecEq_2]

theorem ofRealHomEqAdd (P : FlipCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℂ) : (x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x).re =
    (fun i => (x i).re) ⬝ᵥ P *ᵥ (fun i => (x i).re) + (fun i => (x i).im) ⬝ᵥ P *ᵥ (fun i => (x i).im) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, Pi.star_apply, Complex.star_def]
  try ring

theorem valueNeZero_522 (hy : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℂ) (hx : x ≠ 0) : x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ comapIdentityStar D y x ≠ 0 := by
  obtain ⟨-, hpd⟩ : y ∈ pts D.L := connectedComponentIn_subset _ _ hy
  set P := -(isKillingDistinct D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)) with hP
  have e : x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ comapIdentityStar D y x = x ⬝ᵥ P.map Complex.ofRealHom *ᵥ star x := by
    unfold comapIdentityStar
    rw [comapIdentityEqOfRealHom_6, ofRealHomIdentity, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.map_mul, hP, Matrix.map_neg _ (map_neg Complex.ofRealHom),
      Matrix.neg_mulVec]
  rw [e]
  intro h0
  have hreImpl := congrArg Complex.re h0
  rw [ofRealHomEqAdd, Complex.zero_re] at hreImpl
  have q : ∀ v : MatrixMvPolynomialCondition D.n ℝ, 0 ≤ v ⬝ᵥ P *ᵥ v := by
    intro v
    by_cases hvImpl : v = 0
    · simp [hvImpl]
    · have := hpd.dotProduct_mulVec_pos hvImpl
      rw [star_trivial] at this
      exact this.le
  have hab : (fun i => (x i).re) ≠ 0 ∨ (fun i => (x i).im) ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    exact Complex.ext (by simpa using congrFun hc.1 i) (by simpa using congrFun hc.2 i)
  rcases hab with ha | hb
  · have := hpd.dotProduct_mulVec_pos ha
    rw [star_trivial] at this
    linarith [q (fun i => (x i).im)]
  · have := hpd.dotProduct_mulVec_pos hb
    rw [star_trivial] at this
    linarith [q (fun i => (x i).re)]

theorem comapIdentityIdentity_50 (x : MatrixMvPolynomialCondition D.n ℝ) : ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity x = comapIdentity (ad D.L ℝ y *ᵥ x) := by
  ext k
  simp [comapIdentity, Matrix.mulVec, dotProduct, sumIdentity_291]

theorem comapIdentityMemIntegralBound_3 (V : CoeffConstantZeroCondition D.n) : ∀ x ∈ submoduleInProof_2 V, comapIdentity x ∈ integralBound V := by
  intro x hx
  unfold submoduleInProof_2 at hx
  induction hx using Submodule.span_induction with
  | mem w hw => obtain ⟨v, hvImpl, rfl⟩ := hw; exact Submodule.subset_span ⟨v, hvImpl, rfl⟩
  | zero => rw [show comapIdentity (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 by ext; simp [comapIdentity]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [show comapIdentity (a + b) = comapIdentity a + comapIdentity b by ext; simp [comapIdentity]]; exact Submodule.add_mem _ ha hb
  | smul r a _ ha => rw [show comapIdentity (r • a) = (r : ℂ) • comapIdentity a by ext; simp [comapIdentity]]; exact Submodule.smul_mem _ _ ha

theorem integralBoundMembership_15 (hy : y ∈ D.X) (V : CoeffConstantZeroCondition D.n) (hV : ∀ x ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ x ∈ submoduleInProof_2 V) :
    ∀ w ∈ integralBound V, comapIdentityStar D y w ∈ integralBound V := by
  have hA : ∀ w ∈ integralBound V, ad D.L ℂ (comapIdentity y) *ᵥ w ∈ integralBound V := by
    intro w hw
    unfold integralBound at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hvImpl, rfl⟩ := hw
      rw [comapIdentityIdentity_50]
      exact comapIdentityMemIntegralBound_3 D V _ (hV _ (Submodule.subset_span ⟨v, hvImpl, rfl⟩))
    | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha
  have hs : ∀ w ∈ integralBound V, star w ∈ integralBound V := by
    intro w hw
    unfold integralBound at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hvImpl, rfl⟩ := hw
      rw [show star (comapIdentity (isAdicCompleteIdeal v)) = comapIdentity (isAdicCompleteIdeal v) by ext; simp [comapIdentity, isAdicCompleteIdeal, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]]
      exact Submodule.subset_span ⟨v, hvImpl, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha
  intro w hw
  unfold comapIdentityStar
  rw [comapIdentityIdentity_56]
  exact Submodule.neg_mem _ (Submodule.add_mem _ (hs w hw) (Submodule.smul_mem _ _ (hA _ (hA _ (hs w hw)))))

theorem integralBoundLeSubmodule_2 (V : CoeffConstantZeroCondition D.n) (hp : V ≤ D.aevalEqPolynomial V) :
    integralBound V ≤ Submodule.span ℂ {z | ∃ b ∈ integralBound V, ∃ b' ∈ integralBound V, z = ad D.L ℂ b *ᵥ b'} := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hvImpl, rfl⟩
  have h := hp hvImpl
  clear hvImpl
  unfold Dt.aevalEqPolynomial at h
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    exact Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, _, Submodule.subset_span ⟨x', hx', rfl⟩,
      (comapIdentityIdentity_31 D.L x x').symm⟩
  | zero =>
    show comapIdentity (isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ)) ∈ _
    rw [show comapIdentity (isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ)) = 0 by ext; simp [comapIdentity, isAdicCompleteIdeal]]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    show comapIdentity (isAdicCompleteIdeal (a + b)) ∈ _
    rw [show comapIdentity (isAdicCompleteIdeal (a + b)) = comapIdentity (isAdicCompleteIdeal a) + comapIdentity (isAdicCompleteIdeal b) by ext; simp [comapIdentity, isAdicCompleteIdeal]]; exact Submodule.add_mem _ ha hb
  | smul q a _ ha =>
    show comapIdentity (isAdicCompleteIdeal (q • a)) ∈ _
    rw [show comapIdentity (isAdicCompleteIdeal (q • a)) = (q : ℂ) • comapIdentity (isAdicCompleteIdeal a) by ext; simp [comapIdentity, isAdicCompleteIdeal]]; exact Submodule.smul_mem _ _ ha
end

theorem integralBound_14 : SubSubmoduleCondition_4 := by
  intro D y hy V hsub hst perfectFieldIsLocalRing _ I hI hidImpl hab
  have z0 : ad D.L ℂ (0 : MatrixMvPolynomialCondition D.n ℂ) = 0 := by simp [ad]
  have hIsOpenSubsetBall := integralBoundMembership_15 D y hy V hst
  have hIntegralBound : ∀ c ∈ integralBound V, ∀ b ∈ I, ad D.L ℂ c *ᵥ b ∈ I := fun c hc b hb => hidImpl c hc b hb
  have differentiableOnIdentity : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0 := fun a ha b hb => hab a ha b hb
  have pos : ∀ x, x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ comapIdentityStar D y x = 0 → x = 0 := fun x h => by
    by_contra hx
    exact valueNeZero_522 D y hy x hx h
  have comm : ∀ a b : MatrixMvPolynomialCondition D.n ℂ, ad D.L ℂ a *ᵥ b = 0 → ad D.L ℂ a * ad D.L ℂ b = ad D.L ℂ b * ad D.L ℂ a := by
    intro a b h
    have := congrArg (ad D.L ℂ) h
    rw [mulIdentity_668, z0] at this
    exact sub_eq_zero.mp this
  have s1 : ∀ a ∈ I, ad D.L ℂ a *ᵥ comapIdentityStar D y a = 0 := by
    intro a ha
    have hz : ad D.L ℂ a *ᵥ comapIdentityStar D y a ∈ I := by
      rw [matrixMulVecEq_2]
      exact I.neg_mem (hIntegralBound _ (hIsOpenSubsetBall a (hI ha)) a ha)
    have hAevalMembershipLeOne : comapIdentityStar D y (ad D.L ℂ a *ᵥ comapIdentityStar D y a) = ad D.L ℂ a *ᵥ comapIdentityStar D y a := by
      rw [unfoldStarIdentityEq D y hy, xIdentity_217 D y hy]
    apply pos
    rw [hAevalMembershipLeOne, traceIdentityMulIdentityEq, differentiableOnIdentity _ hz a ha]
    simp
  have s2 : ∀ a ∈ I, ∀ b ∈ integralBound V, ad D.L ℂ b *ᵥ a = 0 := by
    intro a ha b hb
    have hu : ad D.L ℂ b *ᵥ a ∈ I := hIntegralBound b hb a ha
    generalize hu' : ad D.L ℂ b *ᵥ a = u at hu
    have hW : ad D.L ℂ a *ᵥ comapIdentityStar D y u = 0 := by
      apply pos
      rw [unfoldStarIdentityEq D y hy a (comapIdentityStar D y u), xIdentity_217 D y hy u, traceIdentity_47, mulIdentity_668, mulIdentity_668]
      exact elimEqZero_9 _ _ _ _ (comm _ _ (differentiableOnIdentity a ha _ hu)) (comm _ _ (s1 a ha)) (comm _ _ (s1 _ hu))
    apply pos
    rw [← hu', ← traceIdentityMulIdentityEq, hu', hW]
    simp
  have s3Impl : ∀ a ∈ I, a = 0 := by
    intro a ha
    have hc : ∀ b' ∈ integralBound V, ad D.L ℂ b' *ᵥ comapIdentityStar D y a = 0 := by
      intro b' hb'
      have h1 : comapIdentityStar D y (ad D.L ℂ b' *ᵥ comapIdentityStar D y a) = 0 := by
        rw [unfoldStarIdentityEq D y hy, xIdentity_217 D y hy, matrixMulVecEq_2, s2 a ha _ (hIsOpenSubsetBall b' hb'), neg_zero]
      have := congrArg (comapIdentityStar D y) h1
      rwa [xIdentity_217 D y hy, show comapIdentityStar D y 0 = 0 by simp [comapIdentityStar]] at this
    have key : ∀ w ∈ Submodule.span ℂ {z | ∃ b ∈ integralBound V, ∃ b' ∈ integralBound V, z = ad D.L ℂ b *ᵥ b'},
        w ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ comapIdentityStar D y a = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, hb, b', hb', rfl⟩ := hw
        rw [← traceIdentityMulIdentityEq, hc b' hb']
        simp
      | zero => simp
      | add u v _ _ hu hvImpl => rw [add_dotProduct, hu, hvImpl, add_zero]
      | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]
    exact pos a (key a (integralBoundLeSubmodule_2 D V perfectFieldIsLocalRing (hI ha)))
  rw [eq_bot_iff]
  intro a ha
  exact (Submodule.mem_bot ℂ).mpr (s3Impl a ha)

theorem integralBound_24 (hz : IntegralBoundSubmoduleCondition) (he : IntegralBoundCondition) : CastGtCardCondition := nMap hz he integralBound_14

end PureShimura.BinaryPolynomialImpl
