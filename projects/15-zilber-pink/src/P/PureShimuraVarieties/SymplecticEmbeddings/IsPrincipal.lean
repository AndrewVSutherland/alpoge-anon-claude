import P.PureShimuraVarieties.SymplecticEmbeddings.LIdentity
import P.PureShimuraVarieties.SymplecticEmbeddings.IccBound
import P.PureShimuraVarieties.SymplecticEmbeddings.MatrixMulApplyCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Complex PureShimura.L PureShimura.BinaryPolynomialImpl Polynomial
open Lie (colIdentity)
open scoped ComplexOrder
def mulIdentity (c c' : ℕ) (t : ℂ) : Prop := ∃ a : ℕ, a ≤ c' ∧ c * t = a
theorem mulIdentityFactorial {c c' d e : ℕ} {t : ℂ} (h : mulIdentity c c' (t * d)) (d0 : 0 < d) (d1 : d ≤ e) : mulIdentity (c * e.factorial) (c' * e.factorial) t := by
  obtain ⟨a, a1, a2⟩ := h
  obtain ⟨j, k⟩ := Nat.dvd_factorial d0 d1
  exact ⟨a * j, Nat.mul_le_mul a1 (k ▸ Nat.le_mul_of_pos_left j d0), by rw [k]; push_cast; linear_combination j * a2⟩
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c c' : ℕ}
theorem mulIdentityCard_4 {s : Matrix ι ι ℂ} (h : ∀ (t : ℂ) v, v ≠ 0 → s *ᵥ v = t • v → mulIdentity c c' t) (c0 : 0 < c) :
    mulIdentity c (Fintype.card ι * c') s.trace := by
  have k : ∀ (t : ℂ) v, v ≠ 0 → ((c : ℂ) • s) *ᵥ v = t • v → ∃ a : ℕ, a ≤ c' ∧ (a : ℂ) = t := fun t v v0 e => by
    have pairIdentity : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    obtain ⟨l, rfl⟩ : ∃ l, t = c * l := ⟨_, (mul_inv_cancel_left₀ pairIdentity t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    exact (h l v v0 (smul_right_injective _ pairIdentity e)).imp fun a b => ⟨b.1, b.2.symm⟩
  obtain ⟨a, e⟩ := intermediateFieldMemHomogeneous (Nat.castRingHom ℂ).rangeS.toAddSubmonoid fun t v a b => (k t v a b).imp fun _ c => c.2
  have := submatrixLeTrace (r := c') fun t v a b => by obtain ⟨a', b', rfl⟩ := k t v a b; simpa using b'
  replace e : (a : ℂ) = _ := e
  rw [← e, Complex.norm_natCast] at this
  exact ⟨a, by exact_mod_cast this, by rw [e, trace_smul, smul_eq_mul]⟩
theorem adjoinEqZero {x : Matrix ι ι ℚ} (h : ∀ (t : ℂ) v, v ≠ 0 → idealSpan_2 ℂ x *ᵥ v = t • v → mulIdentity c c' t) (c0 : 0 < c)
    (n : ∀ w : Matrix ι ι ℚ, x * (x * w) = 0 → x * w = 0) (Γ : Subring ℚ) (m : x ∈ Γ.matrix)
    (u : ∀ a : ℕ, a ≤ c' → (a : ℚ)⁻¹ ∈ Γ) : ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ x * (1 - y * x) = 0 := by
  let S : Submonoid ℚ[X] :=
    { carrier := {p | ∃ y ∈ Γ.matrix, y ∈ Algebra.adjoin ℚ {x} ∧ aeval x p = 1 - y * x}
      one_mem' := ⟨0, zero_mem _, zero_mem _, by simp⟩
      mul_mem' := fun ⟨y, a, b, e⟩ ⟨y', a', b', e'⟩ => ⟨y + y' - y * x * y', sub_mem (add_mem a a') (mul_mem (mul_mem a m) a'),
        sub_mem (add_mem b b') (mul_mem (mul_mem b (Algebra.self_mem_adjoin_singleton _ _)) b'), by
          rw [map_mul, e, e']; noncomm_ring⟩ }
  obtain ⟨p, p1, p2⟩ : ∃ p ∈ S, ∀ t, mulIdentity c c' t → aeval t (X * p) = 0 := by
    refine ⟨∏ a ∈ Finset.range (c' + 1), (1 - C ((c : ℚ) * (a : ℚ)⁻¹) * X), S.prod_mem fun a k =>
      ⟨algebraMap ℚ _ ((c : ℚ) * (a : ℚ)⁻¹), fun i j => ?_, algebraMap_mem _ _, by rw [map_sub, map_mul, aeval_C, aeval_X, map_one]⟩,
      fun t ⟨a, a1, a2⟩ => ?_⟩
    · rw [algebraMap_matrix_apply]; split_ifs
      exacts [Γ.mul_mem (natCast_mem Γ c) (u a (Nat.le_of_lt_succ (Finset.mem_range.1 k))), zero_mem _]
    rw [map_mul, aeval_X, map_prod]
    by_cases z : t = 0
    · rw [z, zero_mul]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_range.2 (Nat.lt_succ_of_le a1)) ?_)
    have : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
    simp only [map_sub, map_mul, aeval_C, aeval_X, map_one, map_inv₀, map_natCast, ← a2]; field_simp; ring
  obtain ⟨y, a, b, e⟩ := S.pow_mem p1 (Fintype.card ι)
  refine ⟨y, a, b, ?_⟩
  have := aevalEqZero_19 (X := idealSpan_2 ℂ x) (p := (X * p).map (algebraMap ℚ ℂ)) fun t v v0 k => by rw [eval_map_algebraMap, p2 t (h t v v0 k)]
  rw [← Polynomial.map_pow, aeval_map_algebraMap] at this
  replace this := (map_eq_zero_iff _ (Matrix.map_injective (algebraMap ℚ ℂ).injective)).1
    ((aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix x _).symm.trans this)
  rw [mul_pow, map_mul, e, aeval_X_pow] at this
  generalize 1 - y * x = w, Fintype.card ι = k at this
  induction k generalizing w with
  | zero => rw [pow_zero, one_mul] at this; rw [this, mul_zero]
  | succ k ih => exact n w (ih _ (by rw [← mul_assoc, ← pow_succ, this]))
end
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n}
structure ValuationSubringValuationMemMvData (U : CoeffConstantZeroCondition D.n) {κ : Type} [Fintype κ] (x x' : κ → MatrixMvPolynomialCondition D.n ℂ) : Prop where
  m : ∀ j, x j ∈ integralBound U ∧ x' j ∈ integralBound U
  e : ∀ a ∈ integralBound U, ∑ j, (a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ x' j) • x j = a ∧ ∑ j, (a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ x j) • x' j = a
theorem ValuationSubringValuationMemMvData.equivPerm {κ κ' N : Type} [Fintype κ] [Fintype κ'] [AddCommGroup N] [Module ℂ N] {x x' : κ → MatrixMvPolynomialCondition D.n ℂ} {u u' : κ' → MatrixMvPolynomialCondition D.n ℂ}
    (f : ValuationSubringValuationMemMvData U x x') (g : ValuationSubringValuationMemMvData U u u') (φ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] N) {A B : MatrixMvPolynomialCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ}
    (h : ∀ a ∈ integralBound U, A a ∈ integralBound U ∧ B a ∈ integralBound U) (k : ∀ a b, A a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ b = B b ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ a) :
    ∑ j, φ (A (x j)) (x' j) = ∑ j, φ (u j) (B (u' j)) := by
  have h1 : ∀ j, φ (A (x j)) (x' j) = ∑ l, (A (x j) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun j => by
    conv_lhs => rw [← (g.e _ (h _ (f.m j).1).1).1]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  have h2 : ∀ l, φ (u l) (B (u' l)) = ∑ j, (A (x j) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ u' l) • φ (u l) (x' j) := fun l => by
    conv_lhs => rw [← (f.e _ (h _ (g.m l).2).2).2]
    simp only [map_sum, map_smul, k]
  simp only [h1, h2]; exact Finset.sum_comm
theorem atomMemTight (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.valuationPrimes U y) {W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)}
    (w : Lie.Sub D.L W) (s : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ W, τ ∘ x ∈ W) (p : ∀ x ∈ submoduleInProof_2 U ⊓ D.pp y, comapIdentity x ∈ W) : integralBound U ≤ W := by
  obtain ⟨U', u⟩ : ∃ U' : CoeffConstantZeroCondition D.n, ∀ x, x ∈ U' ↔ comapIdentity (isAdicCompleteIdeal x) ∈ W :=
    ⟨(W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _), fun x => by rw [comapIdentityEqCastHom]; rfl⟩
  have d : W ≤ integralBound U' := algebraMapIdentity_4 fx s fun q a => by rw [← comapIdentityEqCastHom] at a ⊢; exact comapIdentityMemIntegralBound.2 (submoduleMembership ((u q).2 a))
  refine integralBoundLeLinearMap fun x a => (u x).1 (t.2 U' (fun x a z b => (u _).2 ?_) (fun x a => comapIdentityMemIntegralBound.1 (d (p x a))) a)
  rw [← matrixIdentityMapNegEq_2, comapIdentityIdentity_8]; exact w _ ((u x).1 a) _ ((u z).1 b)
def ofRealAmToLinearMap (n : ℕ) : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℂ := ofRealAm.toLinearMap.compLeft _
theorem wMembership_34 (d : D.aevalEqPolynomial U = U) {M : Type} [AddCommGroup M] [Module ℂ M] (f : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] M) {W : Submodule ℂ M}
    (h : ∀ x ∈ integralBound U, ∀ z ∈ integralBound U, f (colIdentity D.L ℂ x z) ∈ W) : ∀ x ∈ integralBound U, f x ∈ W := fun _ a =>
  integralBoundLeLinearMap (W := W.comap f) (fun x b => evalLeAevalIdentity d (ofRealAmToLinearMap _) (W := W.comap f)
    (fun x b z c => (congrArg (f · ∈ W) (comapIdentityIdentity_8 x z)).mpr (h _ (comapIdentityMemIntegralBound.2 b) _ (comapIdentityMemIntegralBound.2 c))) _ (submoduleMembership b)) a
theorem completionIdentity_5 (t : D.SubSubmoduleCondition U y) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (R : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Matrix ι κ ℂ)
    (R' : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Matrix κ ι ℂ) {H : Matrix ι ι ℂ}
    (h : ∀ x ∈ submoduleInProof_2 U, (R (comapIdentity x))ᴴ * H = R' (comapIdentity (matrixInProof_21 D.L y *ᵥ x))) : ∀ x ∈ integralBound U, ∃ z ∈ integralBound U, (R x)ᴴ * H = R' z := fun x b => by
  induction b using Submodule.span_induction with
  | mem _ b => obtain ⟨x, b, rfl⟩ := b; exact ⟨_, comapIdentityMemIntegralBound.2 (matrixMemSubmodule_2 t _ (submoduleMembership b)), h _ (submoduleMembership b)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ p q =>
    obtain ⟨Y, p, p'⟩ := p
    obtain ⟨Z, q, q'⟩ := q
    exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, Matrix.add_mul, p', q', map_add]⟩
  | smul c _ _ p =>
    obtain ⟨Y, p, p'⟩ := p
    exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, Matrix.smul_mul, p', map_smul]⟩
theorem mulEqMatrix_3 (h : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℝ) : (ad D.L ℝ x)ᵀ * D.summableGtExp y = -(D.summableGtExp y * ad D.L ℝ (matrixInProof_21 D.L y *ᵥ x)) := by
  have hRLeY := (bijSubMembershipMem h).1
  change _ * -(_ * matrixInProof_21 D.L y) = -(-(_ * matrixInProof_21 D.L y) * _)
  rw [mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_mul, mul_assoc, mul_assoc, matrixInProof_71 hRLeY, mulVec_mulVec, matrixEqOne_6 hRLeY, one_mulVec]
section
variable (t : D.SubSubmoduleCondition U y) (d : D.aevalEqPolynomial U = U) {κ : Type} [Fintype κ] {x x' : κ → MatrixMvPolynomialCondition D.n ℂ} (f : ValuationSubringValuationMemMvData U x x')
include f
theorem ValuationSubringValuationMemMvData.mulEqZero {a b : MatrixMvPolynomialCondition D.n ℂ} (m : a ∈ integralBound U) (m' : b ∈ integralBound U) (h : ∀ z ∈ integralBound U, a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ z = b ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ z) :
    a = b := by
  rw [← (f.e a m).1, ← (f.e b m').1]; simp only [(f.e b m').1, h _ (f.m _).2]
include t d
theorem aEqZero_36 {I : Set (MatrixMvPolynomialCondition D.n ℂ)} (i1Impl : I ⊆ integralBound U) (i2Impl : ∀ z ∈ integralBound U, ∀ a ∈ I, ad D.L ℂ z *ᵥ a ∈ I)
    (i3Impl : ∀ a ∈ I, ∀ b ∈ I, ad D.L ℂ a *ᵥ b = 0) {a : MatrixMvPolynomialCondition D.n ℂ} (m : a ∈ I) : a = 0 := by
  have p := matrixPosDef_6 (bijSubMembershipMem t.1).2
  obtain ⟨b, b1Impl, b2Impl⟩ := completionIdentity_5 t (matrixInProof_14 D.L ℂ) (-LinearMap.mulLeft ℂ (matrixInProof_178 (D.summableGtExp y)) ∘ₗ matrixInProof_14 D.L ℂ) (H := matrixInProof_178 (D.summableGtExp y)) (fun x _ => by
    change (ad D.L ℂ _)ᴴ * _ = -(_ * ad D.L ℂ _)
    rw [comapIdentityEqOfRealHom, comapIdentityEqOfRealHom]
    exact (congrArg (· * _) (matrixIdentity_264 (ad D.L ℝ x))).trans (by rw [← map_mul, mulEqMatrix_3 t.1, map_neg, map_mul]; rfl)) a (i1Impl m)
  change (ad D.L ℂ a)ᴴ * _ = -(_ * ad D.L ℂ b) at b2Impl
  change (matrixInProof_178 (D.summableGtExp y)).PosDef at p
  generalize matrixInProof_178 (D.summableGtExp y) = H at p b2Impl
  have k : ∀ {A B : FlipCondition D.n ℂ} {u}, Aᴴ * H = -(H * B) → B *ᵥ A *ᵥ u = 0 → A *ᵥ u = 0 := fun e z => by_contra fun n =>
    (p.dotProduct_mulVec_pos n).ne' (by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, z]; simp)
  have b3Impl : (ad D.L ℂ b)ᴴ * H = -(H * ad D.L ℂ a) := by
    simpa [p.1.eq, neg_eq_iff_eq_neg] using (congrArg conjTranspose b2Impl).symm
  refine f.mulEqZero (i1Impl m) (zero_mem _) fun z c => ?_
  rw [zero_dotProduct]
  refine wMembership_34 d ((dotProductBilin ℂ ℂ a) ∘ₗ (isKillingDistinct D.L ℂ).mulVecLin) (W := ⊥) (fun z c w _ => ?_) z c
  have : ad D.L ℂ a *ᵥ z = 0 := k b2Impl (k b3Impl (by
    rw [mulVecDotProductEq a z, mulVec_neg, mulVec_neg, i3Impl a m _ (i2Impl b b1Impl _ (i2Impl z c a m)), neg_zero]))
  change a ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ad D.L ℂ z *ᵥ w = 0
  rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, this]; simp
end
variable (U) in
def subalgebraInProof_5 : Subalgebra ℂ (FlipCondition D.n ℂ) where
  carrier := {s | ∀ x ∈ integralBound U, s *ᵥ x ∈ integralBound U ∧ ∀ z ∈ integralBound U, s *ᵥ ad D.L ℂ z *ᵥ x = ad D.L ℂ z *ᵥ s *ᵥ x}
  mul_mem' a b x m := by
    simp only [← mulVec_mulVec]; exact ⟨(a _ (b x m).1).1, fun z c => by rw [(b x m).2 z c, (a _ (b x m).1).2 z c]⟩
  add_mem' a b x m := by
    simp only [add_mulVec, mulVec_add]; exact ⟨add_mem (a x m).1 (b x m).1, fun z c => by rw [(b x m).2 z c, (a x m).2 z c]⟩
  algebraMap_mem' c x m := by
    simp only [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, mulVec_smul]
    exact ⟨Submodule.smul_mem _ _ m, fun _ _ => trivial⟩
theorem mulVecNegFactorialEq {s : FlipCondition D.n ℂ} (h : s ∈ subalgebraInProof_5 U) {x z : MatrixMvPolynomialCondition D.n ℂ} (a : x ∈ integralBound U) (b : z ∈ integralBound U) :
    ad D.L ℂ (s *ᵥ x) *ᵥ z = s *ᵥ ad D.L ℂ x *ᵥ z := by rw [mulVecDotProductEq, ← (h x a).2 z b, mulVecDotProductEq x, mulVec_neg]
def isPrincipalInProof (n : ℕ) := n ^ 5 * n.factorial ^ 2

variable (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (t : D.valuationPrimes U y) (d : D.aevalEqPolynomial U = U) {a : MatrixMvPolynomialCondition D.n ℝ}
  (a1 : a ∈ submoduleInProof_2 U) (a2 : ∀ x ∈ submoduleInProof_2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
  {x x' : κ → MatrixMvPolynomialCondition D.n ℂ} (f : ValuationSubringValuationMemMvData U x x') {R : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
  (r : ∀ x ∈ integralBound U, ∀ z ∈ integralBound U, R (colIdentity D.L ℂ x z) = R x * R z - R z * R x)
include d t r in
theorem lIdentity {ν : MatrixMvPolynomialCondition D.n ℂ} (m : ν ∈ integralBound U) (h : ∀ x ∈ integralBound U, colIdentity D.L ℂ ν (colIdentity D.L ℂ ν (colIdentity D.L ℂ ν x)) = colIdentity D.L ℂ ν x) :
    ∃ k : ℕ, k ≤ isPrincipalInProof (Fintype.card ι) ∧ (Fintype.card ι).factorial ^ 2 * (R ν * R ν).trace = k ∧
      (k = 0 → ∀ (l : ℂ) v, v ≠ 0 → R ν *ᵥ v = l • v → l = 0) := by
  have s := lieSub_4 t.1.2.1 ν m
  refine lIdentity_15 (𝒴 := R '' integralBound U) (wMembership_34 d R (fun x b z c => Submodule.subset_span ?_) ν m) ?_
  · exact ⟨_, ⟨x, b, rfl⟩, _, ⟨z, c, rfl⟩, (r x b z c).symm⟩
  · rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
    rw [← r ν m x b, ← r ν m _ (s x b), ← r ν m _ (s _ (s x b)), h x b]
include fx t a1 a2 in
theorem isUnitIffEval {e : FlipCondition D.n ℂ} (e1 : e ∈ subalgebraInProof_5 U) (e2 : e * e = e) {v : MatrixMvPolynomialCondition D.n ℂ} (v1 : v ∈ integralBound U) (v0 : e *ᵥ v ≠ 0) :
    ∃ ν ∈ integralBound U, e *ᵥ ν = ν ∧ (∀ x ∈ integralBound U, colIdentity D.L ℂ ν (colIdentity D.L ℂ ν (colIdentity D.L ℂ ν x)) = colIdentity D.L ℂ ν x) ∧
      ∃ x ∈ integralBound U, colIdentity D.L ℂ ν x ≠ 0 := by
  have s := lieSub_4 t.1.2.1
  have caImpl := Submodule.smul_mem _ I (comapIdentityMemIntegralBound.2 a1)
  have a3 : ∀ z ∈ integralBound U, colIdentity D.L ℂ (I • comapIdentity a) z = I • D.ofRealIdentity_2 y *ᵥ z := fun z b => by
    rw [colIdentity, matrixMapSmulEq, smul_mulVec]
    exact congrArg _ (integralBoundLeLinearMap (W := LinearMap.eqLocus (ad D.L ℂ (comapIdentity a)).mulVecLin (D.ofRealIdentity_2 y).mulVecLin)
      (fun x b => (comapIdentityIdentity_8 _ _).symm.trans ((congrArg comapIdentity (a2 _ (submoduleMembership b))).trans (comapIdentityIdentity_8 _ _))) b)
  have c3Impl : ∀ x ∈ integralBound U, colIdentity D.L ℂ (I • comapIdentity a) (colIdentity D.L ℂ (I • comapIdentity a) (colIdentity D.L ℂ (I • comapIdentity a) x)) = colIdentity D.L ℂ (I • comapIdentity a) x := fun x b => by
    rw [a3 _ (s _ caImpl _ (s _ caImpl x b)), a3 _ (s _ caImpl x b), a3 x b, mulVec_smul, mulVec_smul, mulVec_smul, mulVec_mulVec,
      mulVec_mulVec, ← pow_three', Dt.ofRealIdentity_2, comapIdentityIdentity (bijSubMembershipMem t.1.1), neg_mulVec]
    match_scalars; linear_combination -I * I_mul_I
  generalize I • comapIdentity a = μ at caImpl a3 c3Impl
  by_contra! z
  replace z : ∀ τ : ℂ ≃+* ℂ, ∀ x ∈ integralBound U, e *ᵥ (τ ∘ colIdentity D.L ℂ μ x) = 0 := fun τ x b => by
    have m := integralBoundMembership_5 τ caImpl
    rw [colIdentityVecMulTransposeEq, colIdentity, ← mulVecNegFactorialEq e1 m (integralBoundMembership_5 τ b)]
    refine z _ (e1 _ m).1 (by rw [mulVec_mulVec, e2]) (fun x b => ?_) _ (integralBoundMembership_5 τ b)
    have := congrArg (τ ∘ ·) (c3Impl _ (integralBoundMembership_5 τ.symm b))
    simp only [colIdentityVecMulTransposeEq, show τ ∘ τ.symm ∘ x = x from funext fun _ => τ.apply_symm_apply _] at this
    have k : ∀ x ∈ integralBound U, colIdentity D.L ℂ (e *ᵥ (τ ∘ μ)) (e *ᵥ x) = e *ᵥ colIdentity D.L ℂ (τ ∘ μ) x := fun x b => by
      rw [colIdentity, colIdentity, mulVecNegFactorialEq e1 m (e1 x b).1, ← (e1 x b).2 _ m, mulVec_mulVec, e2]
    rw [show colIdentity D.L ℂ _ x = e *ᵥ colIdentity D.L ℂ (τ ∘ μ) x from mulVecNegFactorialEq e1 m b, k _ (s _ m x b), k _ (s _ m _ (s _ m x b)), this]
  let K : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) :=
    { carrier := {x | x ∈ integralBound U ∧ ∀ τ : ℂ ≃+* ℂ, e *ᵥ (τ ∘ x) = 0}
      zero_mem' := ⟨zero_mem _, fun τ => by rw [show τ ∘ (0 : MatrixMvPolynomialCondition D.n ℂ) = 0 from funext fun _ => map_zero τ, mulVec_zero]⟩
      add_mem' := fun {x z} a b => ⟨add_mem a.1 b.1, fun τ => by
        rw [show τ ∘ (x + z) = τ ∘ x + τ ∘ z from funext fun _ => map_add τ _ _, mulVec_add, a.2, b.2, add_zero]⟩
      smul_mem' := fun c x a => ⟨Submodule.smul_mem _ _ a.1, fun τ => by
        rw [show τ ∘ (c • x) = τ c • τ ∘ x from funext fun _ => map_mul τ _ _, mulVec_smul, a.2, smul_zero]⟩ }
  refine v0 ((atomMemTight fx t (W := K) (fun x b w c => ⟨s x b.1 w c.1, fun τ => ?_⟩)
    (fun τ x b => ⟨integralBoundMembership_5 τ b.1, fun τ' => b.2 (τ.trans τ')⟩) (fun x b => ⟨comapIdentityMemIntegralBound.2 b.1, fun τ => ?_⟩) v1).2 (.refl ℂ))
  · rw [colIdentityVecMulTransposeEq, colIdentity, (e1 _ (integralBoundMembership_5 τ c.1)).2 _ (integralBoundMembership_5 τ b.1), c.2, mulVec_zero]
  · have o := Submodule.smul_mem _ I (comapIdentityMemIntegralBound.2 (wMembership t.1.2.2 x b.1))
    rw [← z τ _ o, a3 _ o, mulVec_smul, Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal, mulVecLinApplyMulVecMulVecEq t.1.1 b.2, smul_smul, I_mul_I,
      show comapIdentity (-x) = -comapIdentity x from funext fun _ => ofReal_neg _, neg_smul_neg, one_smul]
include fx t d a1 a2 f r
theorem mulIdentityCard : mulIdentity ((Fintype.card ι).factorial ^ 2 * (isPrincipalInProof D.n).factorial)
    (D.n * (isPrincipalInProof (Fintype.card ι) * D.n.factorial ^ 2 * (isPrincipalInProof D.n).factorial)) (∑ j, R (x j) * R (x' j)).trace := by
  have constantCoeffEqAdd := lieSub_4 t.1.2.1
  obtain ⟨s, s1, s2⟩ : ∃ s : FlipCondition D.n ℂ, (∀ v, s *ᵥ v = ∑ j, (R (x j) * R v).trace • x' j) ∧
      s.trace = (∑ j, R (x j) * R (x' j)).trace := ⟨LinearMap.toMatrix' (∑ j, (traceLinearMap ι ℂ ℂ ∘ₗ
        LinearMap.mulLeft ℂ (R (x j)) ∘ₗ R).smulRight (x' j)), fun v => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; simp, by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']; simp [LinearMap.trace_smulRight]⟩
  have smImpl : ∀ v, s *ᵥ v ∈ integralBound U := fun v => s1 v ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (f.m j).2
  have sk : ∀ v, ∀ z ∈ integralBound U, (s *ᵥ v) ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ z = (R z * R v).trace := fun v z c => by
    conv_rhs => rw [← (f.e z c).1]
    simp only [s1, sum_dotProduct, smul_dotProduct, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul,
      smul_eq_mul, traceIdentityTraceMulCommEq z, mul_comm (trace _)]
  have sc : s ∈ subalgebraInProof_5 U := fun v b => ⟨smImpl v, fun z c => f.mulEqZero (smImpl _) (constantCoeffEqAdd z c _ (smImpl v)) fun w e => by
    rw [sk _ w e, vecMulTransposeDotProductMulVecEq, sk v (ad D.L ℂ z *ᵥ w) (constantCoeffEqAdd z c w e), show R (_ *ᵥ v) = _ from r z c v b, show R (_ *ᵥ w) = _ from r z c w e,
      ← singleEqProdIdentity, ← trace_neg, ← neg_mul, neg_sub]⟩
  rw [← s2]
  simpa only [Fintype.card_fin] using mulIdentityCard_4 (s := s) (c := (Fintype.card ι).factorial ^ 2 * (isPrincipalInProof D.n).factorial)
    (c' := isPrincipalInProof (Fintype.card ι) * D.n.factorial ^ 2 * (isPrincipalInProof D.n).factorial) (fun l v v0 h => by
    by_cases analyticAtInProof : l = 0
    · exact ⟨0, Nat.zero_le _, by simp [analyticAtInProof]⟩
    have v1 : v ∈ integralBound U := (Submodule.smul_mem_iff _ analyticAtInProof).1 (h ▸ smImpl v)
    have n1 := sub_mem sc ((subalgebraInProof_5 U).smul_mem (one_mem _) l)
    have n2Impl : ∀ v, (s - l • 1) *ᵥ v = 0 ↔ s *ᵥ v = l • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
    generalize s - l • 1 = n at n1 n2Impl
    obtain ⟨e, e1, e2, e3Impl, w, -, e4⟩ := mulEqCard n
    replace e1 : e ∈ subalgebraInProof_5 U := Algebra.adjoin_le (Set.singleton_subset_iff.2 n1) e1
    obtain ⟨ν, m, k1Impl, k2Impl, u, u1, primrecGtUnpair⟩ := isUnitIffEval fx t a1 a2 e1 e2 v1 (by
      rwa [eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 e4), sub_mulVec, one_mulVec, ← mulVec_mulVec, (n2Impl v).2 h, mulVec_zero, sub_zero])
    have toNNRealSubmodule : ∀ k, (∀ v ∈ integralBound U, (n ^ (k + 1) * e) *ᵥ v = 0) → n *ᵥ ν = 0 := fun k => by
      induction k with
      | zero => exact fun z => by rw [← k1Impl, mulVec_mulVec, ← z ν m, zero_add, pow_one]
      | succ k ih =>
        have o := mul_mem (pow_mem n1 (k + 1)) e1
        refine fun z => ih fun v b => aEqZero_36 t.1 d f (I := (n ^ (k + 1) * e).mulVec '' integralBound U) ?_ ?_ ?_ ⟨v, b, rfl⟩
        · rintro _ ⟨v, b, rfl⟩; exact (o v b).1
        · rintro w c _ ⟨v, b, rfl⟩; exact ⟨_, constantCoeffEqAdd w c v b, (o v b).2 w c⟩
        · rintro _ ⟨v, b, rfl⟩ _ ⟨w, c, rfl⟩
          have o' := (mul_mem (pow_mem n1 k) e1 v b).1
          nth_rw 1 [pow_succ']
          rw [mul_assoc, ← mulVec_mulVec v n, mulVecNegFactorialEq n1 o' (o w c).1, (n1 _ (o w c).1).2 _ o', mulVec_mulVec w n, ← mul_assoc,
            ← pow_succ', z w c, mulVec_zero]
    obtain ⟨i, i1Impl, i2Impl, -⟩ := lIdentity t d r m k2Impl
    obtain ⟨j, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := lIdentity t d (R := matrixInProof_14 D.L ℂ) (fun x _ z _ => mulIdentity_3 x z) m k2Impl
    rw [Fintype.card_fin] at j1Impl j2Impl
    refine mulIdentityFactorial ⟨i * D.n.factorial ^ 2, Nat.mul_le_mul_right _ i1Impl, ?_⟩ (Nat.pos_of_ne_zero fun j0Impl => primrecGtUnpair ?_) j1Impl
    · rw [← sk ν ν m, (n2Impl ν).1 (toNNRealSubmodule _ fun v _ => by rw [pow_succ', mul_assoc, e3Impl, mul_zero, zero_mulVec]), smul_dotProduct, traceIdentity,
        smul_eq_mul] at i2Impl
      rw [← matrixIdentity_13] at j2Impl
      push_cast; linear_combination (D.n.factorial : ℂ) ^ 2 * i2Impl - (Fintype.card ι).factorial ^ 2 * l * j2Impl
    · have q := k2Impl u u1
      generalize colIdentity D.L ℂ ν u = Y at q
      have q1Impl : colIdentity D.L ℂ ν Y + Y = 0 := by_contra fun o => one_ne_zero (hValuationSubringGtPowerSeries j0Impl 1 _ o (by
        rw [mulVec_add, one_smul, add_comm]; exact congrArg _ q))
      exact by_contra fun o => neg_ne_zero.2 one_ne_zero (hValuationSubringGtPowerSeries j0Impl (-1) Y o (by
        rw [neg_one_smul]; exact eq_neg_of_add_eq_zero_left q1Impl))) (by positivity)

end PureShimura.SymplecticEmbeddings
