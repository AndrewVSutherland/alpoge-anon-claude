import P.PureShimuraVarieties.SymplecticEmbeddings.MapDomainEqDegree
import P.PureShimuraVarieties.SymplecticEmbeddings.Matrix3
import P.PureShimuraVarieties.SymplecticEmbeddings.Submodule2

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomialImpl Polynomial
open Lie (colIdentity)
open scoped ComplexOrder
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {m : ℕ} {ρ : MatrixMvPolynomialCondition D.n ℚ →ₗ[ℚ] FlipCondition m ℚ}

open scoped MatrixOrder in
theorem matrixPosDef_6 {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (matrixInProof_178 H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← matrixIdentity_264]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map matrixInProof_178))
theorem bijSubMembershipMem (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem matrixEqAdd_8 (x : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_21 D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem matrixMemSubmodule_2 (h : D.SubSubmoduleCondition U y) : ∀ x ∈ submoduleInProof_2 U, matrixInProof_21 D.L y *ᵥ x ∈ submoduleInProof_2 U := fun x a => by
  rw [matrixEqAdd_8]; exact add_mem a (Submodule.smul_mem _ _ (wMembership h.2.2 _ (wMembership h.2.2 x a)))
theorem matrixNeg (h : y ∈ D.X) {x : MatrixMvPolynomialCondition D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ matrixInProof_21 D.L y *ᵥ x < 0 := by
  have := (bijSubMembershipMem h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem evalLeAevalIdentity (d : D.aevalEqPolynomial U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : MatrixMvPolynomialCondition D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ submoduleInProof_2 U, ∀ z ∈ submoduleInProof_2 U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ submoduleInProof_2 U, f x ∈ W := by
  refine (submoduleIff (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (submoduleMembership a) _ (submoduleMembership b)
  rwa [matrixIdentityMapNegEq_2] at this
theorem perfectFieldResidueField (h : D.SubSubmoduleCondition U y) (d : D.aevalEqPolynomial U = U) {z : MatrixMvPolynomialCondition D.n ℝ} (a : z ∈ submoduleInProof_2 U)
    (o : ∀ x ∈ submoduleInProof_2 U, ∀ x' ∈ submoduleInProof_2 U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (matrixNeg h.1 n).ne (by
  rw [traceIdentityTraceMulCommEq]
  exact evalLeAevalIdentity d ((dotProductBilin ℝ ℝ).flip (isKillingDistinct D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (matrixMemSubmodule_2 h z a))
theorem matrixIdentity_879 (x : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_30 ρ ℂ (comapIdentity x) = matrixInProof_178 (matrixInProof_30 ρ ℝ x) := matrixIdentity_176 ρ x
theorem integralBoundEqMatrix (s : subMembershipSubalgebra y U (matrixInProof_30 ρ ℂ)) {x z : MatrixMvPolynomialCondition D.n ℝ} (a : x ∈ submoduleInProof_2 U) (b : z ∈ submoduleInProof_2 U) :
    matrixInProof_30 ρ ℝ (ad D.L ℝ x *ᵥ z) = matrixInProof_30 ρ ℝ x * matrixInProof_30 ρ ℝ z - matrixInProof_30 ρ ℝ z * matrixInProof_30 ρ ℝ x := injectiveMatrix_17 (by
  rw [← matrixIdentity_879, comapIdentityIdentity_8, (s _ (comapIdentityMemIntegralBound.2 a)).1 _ (comapIdentityMemIntegralBound.2 b), map_sub, map_mul, map_mul, matrixIdentity_879, matrixIdentity_879])
variable (t : D.SubSubmoduleCondition U y) (d : D.aevalEqPolynomial U = U) (s : subMembershipSubalgebra y U (matrixInProof_30 ρ ℂ)) (i : Set.InjOn (matrixInProof_30 ρ ℂ) (integralBound U))
include t d s i
theorem natDegreeIdentity (w : LieAlgebraIsKillingCondition) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : FlipCondition m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' integralBound U)) Set.univ) :
    ∃ H : FlipCondition m ℝ, H.PosDef ∧ ∀ x ∈ submoduleInProof_2 U, (matrixInProof_30 ρ ℝ x)ᵀ * H = -(H * matrixInProof_30 ρ ℝ (matrixInProof_21 D.L y *ᵥ x)) := by
  have hRLeY := (bijSubMembershipMem t.1).1
  have e : Algebra.adjoin ℂ (matrixInProof_30 ρ ℂ '' integralBound U) = Algebra.adjoin ℂ (Set.range fun x : submoduleInProof_2 U => matrixInProof_178 (matrixInProof_30 ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine integralBoundLeLinearMap (W := (Algebra.adjoin ℂ (Set.range fun x : submoduleInProof_2 U => matrixInProof_178 (matrixInProof_30 ρ ℝ x))).toSubmodule.comap (matrixInProof_30 ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, submoduleMembership a⟩, (matrixIdentity_879 _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, comapIdentityMemIntegralBound.2 x.2, matrixIdentity_879 _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : submoduleInProof_2 U →ₗ[ℝ] submoduleInProof_2 U →ₗ[ℝ] submoduleInProof_2 U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, lieSub_2 t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [colIdentity, Submodule.coe_add, addIdentity_2, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [colIdentity, Submodule.coe_smul, matrixMapSmulEq, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [colIdentity, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [colIdentity, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : submoduleInProof_2 U →ₗ[ℝ] submoduleInProof_2 U, ∀ x, (θ x).1 = matrixInProof_21 D.L y *ᵥ x :=
    ⟨(matrixInProof_21 D.L y).mulVecLin.restrict (matrixMemSubmodule_2 t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (submoduleInProof_2 U), ∀ x z, κ x z = x.1 ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (isKillingDistinct D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := posDefEqMul w β θ κ (matrixInProof_30 ρ ℝ ∘ₗ (submoduleInProof_2 U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, mulVecDotProductEq]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, matrixEqOne_6 hRLeY, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (matrixInProof_71 hRLeY).colIdentity])) (fun x z => by rw [hκ, hκ, traceIdentityTraceMulCommEq])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, vecMulTransposeDotProductMulVecEq, mulVecDotProductEq u.1, neg_dotProduct, traceIdentityTraceMulCommEq])
    (fun x z => by
      simp only [hκ, hθ, matrixEqAdd_8, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        vecMulTransposeDotProductMulVecEq, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact matrixNeg t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (perfectFieldResidueField t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (comapIdentityMemIntegralBound.2 x.2) (comapIdentityMemIntegralBound.2 z.2) (by
      rw [matrixIdentity_879, matrixIdentity_879]; exact congrArg matrixInProof_178 o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (integralBoundEqMatrix s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem iccBound {H : FlipCondition m ℝ} (p : H.PosDef) (h : ∀ x ∈ submoduleInProof_2 U, (matrixInProof_30 ρ ℝ x)ᵀ * H = -(H * matrixInProof_30 ρ ℝ (matrixInProof_21 D.L y *ᵥ x)))
    {a : MatrixMvPolynomialCondition D.n ℝ} (a1 : a ∈ submoduleInProof_2 U) (a2 : ∀ x ∈ submoduleInProof_2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = matrixInProof_30 ρ ℝ a * aeval (matrixInProof_30 ρ ℝ a * matrixInProof_30 ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ submoduleInProof_2 U ⊓ D.pp y, J * matrixInProof_30 ρ ℝ x = matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ matrixInProof_30 ρ ℝ x * J = -matrixInProof_30 ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have caImpl := comapIdentityMemIntegralBound.2 a1
  have a3 : ∀ z ∈ integralBound U, colIdentity D.L ℂ (comapIdentity a) z = D.ofRealIdentity_2 y *ᵥ z := integralBoundLeLinearMap (W := LinearMap.eqLocus (ad D.L ℂ (comapIdentity a)).mulVecLin
    (D.ofRealIdentity_2 y).mulVecLin) fun x b => (comapIdentityIdentity_8 _ _).symm.trans ((congrArg comapIdentity (a2 _ (submoduleMembership b))).trans (comapIdentityIdentity_8 _ _))
  have m : ∀ z ∈ integralBound U, -I • D.ofRealIdentity_2 y *ᵥ z ∈ integralBound U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ lieSub_4 t.2.1 _ caImpl z b)
  have k : ∀ z ∈ integralBound U, -I • matrixInProof_30 ρ ℂ (comapIdentity a) * matrixInProof_30 ρ ℂ z - matrixInProof_30 ρ ℂ z * -I • matrixInProof_30 ρ ℂ (comapIdentity a) = matrixInProof_30 ρ ℂ (-I • D.ofRealIdentity_2 y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ caImpl).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ submoduleInProof_2 U, (matrixInProof_30 ρ ℂ (comapIdentity x))ᴴ * matrixInProof_178 H = matrixInProof_178 H * matrixInProof_30 ρ ℂ (-comapIdentity (matrixInProof_21 D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, matrixIdentity_879, matrixIdentity_879, matrixIdentity_264, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := mulEqSubmonoid (μ := -I • matrixInProof_30 ρ ℂ (comapIdentity a)) (𝔘 := (integralBound U).map (matrixInProof_30 ρ ℂ)) (H := matrixInProof_178 H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, lieSub_4 t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [matrixIdentity_879]
      refine evalLeAevalIdentity d (matrixInProof_178.toLinearMap ∘ₗ matrixInProof_30 ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, comapIdentityMemIntegralBound.2 b, rfl⟩, _, ⟨_, comapIdentityMemIntegralBound.2 c, rfl⟩, by
        rw [← (s _ (comapIdentityMemIntegralBound.2 b)).1 _ (comapIdentityMemIntegralBound.2 c), ← comapIdentityIdentity_8]; exact matrixIdentity_879 _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ x = -(D.ofRealIdentity_2 y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', Dt.ofRealIdentity_2, comapIdentityIdentity (bijSubMembershipMem t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (mulSelfEqOneIffImpEq c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (matrixPosDef_6 p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, matrixEqAdd_8, ← a2 a a1, valueEqZero_5, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (comapIdentityMemIntegralBound.2 (matrixMemSubmodule_2 t _ (submoduleMembership b))), rfl⟩, h' _ (submoduleMembership b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J hJImpl => ?_⟩
  obtain ⟨j1Impl, j2Impl⟩ := hr (matrixInProof_178 J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, matrixIdentity_879, hJImpl, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨injectiveMatrix_17 (by simpa only [map_mul, map_neg] using j1Impl), fun x b => ?_⟩
  have hValuationSubringGtPowerSeries := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (comapIdentityMemIntegralBound.2 b.1) (Submodule.smul_mem _ (I * c) (comapIdentityMemIntegralBound.2 (wMembership t.2.2 x b.1)))
    exact j2Impl _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, Dt.ofRealIdentity_2, mulVec_sub, mulVec_smul, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, mulVecLinApplyMulVecMulVecEq t.1 b.2,
        show comapIdentity (-x) = -comapIdentity x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := hValuationSubringGtPowerSeries 1 (.inl rfl)
  obtain ⟨q1Impl, q2Impl⟩ := hValuationSubringGtPowerSeries (-1) (.inr rfl)
  simp only [map_sub, map_smul, matrixIdentity_879, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 q1Impl q2Impl
  constructor <;> apply injectiveMatrix_17 <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • q1Impl
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • q2Impl

end PureShimura.SymplecticEmbeddings
