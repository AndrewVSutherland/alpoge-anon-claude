import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SingleMemSubmodule
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership
import P.InvariantKernelsAndNorms.FundamentalDomains.DiagonalEigenvectorUnitary
set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.G
open Matrix Complex Filter Topology Metric
open PureShimura.L NormedSpace
theorem valueEqZero_1280 {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := hasDerivAtGtNormedSpace x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : LieLattice n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev submoduleInProof_3 (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem addLeN : v ∈ submoduleInProof_3 L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem submoduleMembership_16 (hu : u ∈ submoduleInProof_3 L h a) (hvImpl : v ∈ submoduleInProof_3 L h b) : ad L ℝ u *ᵥ v ∈ submoduleInProof_3 L h (a + b) := by
  rw [addLeN] at *
  rw [arithmeticEqMvPolynomial, hu, hvImpl, matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]
theorem valueEqZero_591 (hu : u ∈ submoduleInProof_3 L h a) (hvImpl : v ∈ submoduleInProof_3 L h b) (e : a + b ≠ 0) : u ⬝ᵥ isKillingDistinct L ℝ *ᵥ v = 0 := by
  have := vecMulTransposeDotProductMulVecEq (L := L) h u v
  rw [addLeN.1 hu, addLeN.1 hvImpl, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem vEqZero_7 (hy : y ∈ pts L) (e : v ⬝ᵥ isKillingDistinct L ℝ *ᵥ matrixInProof_21 L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem continuousLinearMapProj (hy : y ∈ pts L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ isKillingDistinct L ℝ *ᵥ matrixInProof_21 L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (isKillingDistinct L ℝ * matrixInProof_21 L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ isKillingDistinct L ℝ *ᵥ matrixInProof_21 L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (isKillingDistinct L ℝ * matrixInProof_21 L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (vEqZero_7 hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem matrixEqV_2 (hy : y ∈ pts L) (v : Fin n → ℝ) : matrixInProof_21 L y *ᵥ matrixInProof_21 L y *ᵥ v = v := by
  rw [mulVec_mulVec, matrixEqOne_6 hy.1, one_mulVec]
theorem matrixIdentity_240 (hy : y ∈ pts L) (e : matrixInProof_21 L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(isKillingDistinct L ℝ * matrixInProof_21 L y) = -(isKillingDistinct L ℝ * matrixInProof_21 L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, mulIdentity_13, mul_assoc (isKillingDistinct L ℝ) (matrixInProof_21 L y), matrixInProof_71 hy.1 h, e, matrixMapNegEq]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem matrixMemSubmodule_5 (hy : y ∈ pts L) (e : matrixInProof_21 L y *ᵥ h = -h) (hvImpl : v ∈ submoduleInProof_3 L h a) : matrixInProof_21 L y *ᵥ v ∈ submoduleInProof_3 L h (-a) := by
  have := (matrixInProof_71 hy.1).colIdentity h v
  rw [addLeN.1 hvImpl, e, matrixMapNegEq, neg_mulVec, mulVec_smul] at this
  rw [addLeN, neg_smul, this, neg_neg]

theorem matrixEqExp_2 (hy : y ∈ pts L) (e : matrixInProof_21 L y *ᵥ v = -v) : matrixInProof_21 L y * exp (-ad L ℝ v) * matrixInProof_21 L y = exp (ad L ℝ v) := by
  have h2 := matrixEqOne_6 hy.1
  have := Matrix.exp_conj (matrixInProof_21 L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← matrixMapNegEq, ← (matrixInProof_71 hy.1).singleIdentity_3 h2, mulVec_neg, e, neg_neg]

variable (L) in
structure ConstVarSaturationData (x h : Fin n → ℝ) : Prop where
  mem : x ∈ pts L
  p : matrixInProof_21 L x *ᵥ h = -h
  triImpl : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  subalgebraGt : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def zzImpl (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ submoduleInProof_3 L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace ConstVarSaturationData
variable (t : ConstVarSaturationData L x h)
include t
theorem up (hvImpl : v ∈ submoduleInProof_3 L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.subalgebraGt
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, addLeN.1 hvImpl, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem factorialBound (hvImpl : v ∈ submoduleInProof_3 L h a) (ha : 1 < a) : v = 0 :=
  (t.up hvImpl (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem vMemSubmodule_2 (hvImpl : v ∈ submoduleInProof_3 L h a) (ha : 0 < a) : v ∈ submoduleInProof_3 L h 1 ⊔ submoduleInProof_3 L h 2⁻¹ := by
  rcases t.up hvImpl ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left hvImpl, Submodule.mem_sup_right hvImpl]
theorem sNeMass : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVecDotProductEq x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem rangeInclusion : ∃ p ∈ submoduleInProof_3 L h 1, ∃ m ∈ submoduleInProof_3 L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.triImpl
  have h2 := t.sNeMass
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ submoduleInProof_3 L h 1 := by
    rw [addLeN, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ submoduleInProof_3 L h (-1) := by
    rw [addLeN, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := arithmeticEqMvPolynomial (L := L) h x r
  rw [h2, ← hr, valueEqZero_5, valueEqZero_5, zero_add] at h3
  have h4 := arithmeticEqMvPolynomial (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [matrixMapSmulEq, addIdentity_2, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, valueEqZero_5, mulVecDotProductEq (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem mulMemOfReal (hvImpl : v ∈ submoduleInProof_3 L h 2⁻¹) : v ∈ zzImpl L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.rangeInclusion
  have h1 := arithmeticEqMvPolynomial (L := L) p m v
  have h2 := addLeN.1 hvImpl
  rw [t.factorialBound (submoduleMembership_16 hp hvImpl) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, matrixMapSmulEq, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem idealEqLog (hy : y ∈ pts L) (e : ad L ℝ h *ᵥ matrixInProof_21 L y *ᵥ h = 0) : matrixInProof_21 L y *ᵥ h = -h := by
  obtain ⟨c⟩ := mulEqOneCommMatrix t.mem.2 (matrixIdentity_240 t.mem t.p)
  refine injectiveLieAlgebra hy ((c.ext' fun a _ v hvImpl => ?_).trans (matrixMapNegEq h).symm)
  rw [neg_mulVec, hvImpl, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (matrixInProof_21 L y *ᵥ h) *ᵥ v + a • v ∈ submoduleInProof_3 L h a := add_mem
    (by simpa using submoduleMembership_16 (addLeN.2 (e.trans (zero_smul ℝ _).symm)) (addLeN.2 hvImpl)) (Submodule.smul_mem _ _ (addLeN.2 hvImpl))
  refine vEqZero_7 hy ?_
  have h2 := vecMulTransposeDotProductMulVecEq (L := L) h (ad L ℝ (matrixInProof_21 L y *ᵥ h) *ᵥ v + a • v) (matrixInProof_21 L y *ᵥ v)
  rw [addLeN.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (matrixInProof_71 hy.1).colIdentity, matrixEqV_2 hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem matrixEqExp (hy : y ∈ hermitianDomain L x) : ∃ b ∈ zzImpl L h, ∃ a ∈ zzImpl L h, ∃ y' ∈ hermitianDomain L x, matrixInProof_21 L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ pts L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := mulEqOneCommMatrix t.mem.2 (matrixIdentity_240 t.mem t.p)
  obtain ⟨_, hw, hk⟩ := continuousLinearMapProj hy0 (submoduleInProof_3 L h 1 ⊔ submoduleInProof_3 L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := matrixInProof_21 L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => vEqZero_7 t.mem (by
    have h2 := matrixMemSubmodule_5 t.mem t.p (addLeN.2 (c.mulVecMulVecSmulMulVecEq s k))
    have h3 := hk _ (t.vMemSubmodule_2 h2 (neg_pos.2 hs))
    rw [← c.sumEqV k, mulVec_sum (isKillingDistinct L ℝ), dotProduct_sum, c.sumEqV, Finset.sum_eq_single s
      (fun s' _ e => valueEqZero_591 h2 (addLeN.2 (c.mulVecMulVecSmulMulVecEq s' k)) fun h => e (by linarith))
      fun e => by rw [c.valueEqZero_366 e, zero_mulVec, mulVec_zero (isKillingDistinct L ℝ), dotProduct_zero]] at h3
    rwa [traceIdentityTraceMulCommEq])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ submoduleInProof_3 L h 1 ⊔ submoduleInProof_3 L h 2⁻¹ := by
    rw [← c.sumEqV k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := addLeN.2 (c.mulVecMulVecSmulMulVecEq s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [subIdentity, addIdentity_2, sub_mulVec, add_mulVec, c.mulVecMulVecSmulMulVecEq]
    refine sub_mem ?_ (add_mem (t.vMemSubmodule_2 (submoduleMembership_16 hb h3) (by linarith)) (t.vMemSubmodule_2 (submoduleMembership_16 ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.vMemSubmodule_2 h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := vEqZero_7 hy0 (by
    rw [(matrixInProof_71 hy0.1).colIdentity, ← hk', show matrixInProof_21 L y *ᵥ k = _ from matrixEqV_2 hy0 _, mulVecDotProductEq k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, valueEqZero_591 hp hp (by norm_num),
      valueEqZero_591 hp hq (by norm_num), valueEqZero_591 hq hp (by norm_num), valueEqZero_591 hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [mulVecDotProductEq, mulVec_smul, addLeN.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.factorialBound (submoduleMembership_16 hb ha) (by norm_num), mulVecDotProductEq, addLeN.1 hb]; module
  have e3Impl : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, cardGtSum (v := h) (by rw [e1, mulVec_neg, matrixMapSmulEq, smul_mulVec, valueEqZero_5]; simp), e1,
      cardGtSum (by rw [e2, mulVec_neg, valueEqZero_5, neg_zero]), e2]
    abel
  have hν := (rangeEqExp (L := L) b).mul (rangeEqExp ((2 : ℝ) • a))
  have e4 : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [matrixMapNegEq, matrixMapNegEq, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), expEqOne_2, one_mul, expEqOne_2]
  have hy' := expMembership (-((2 : ℝ) • a)) (expMembership (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, mulVecDotProductEq, addLeN.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.mulMemOfReal ha), _, hy', t.idealEqLog hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at e4 ⊢; rw [e4, one_mulVec]⟩
  have e5 := mul_eq_one_comm.1 e4
  have e6 := (hν.fderivIdentity e4).colIdentity (h - (b + a)) k
  rw [h3, mulVec_zero, ← e3Impl, mulVec_mulVec h, e5, one_mulVec] at e6
  rw [mulVec_mulVec y, (hν.fderivIdentity e4).matrixInProof_21 e5, ← mulVec_mulVec h, ← mulVec_mulVec, e3Impl, ← hk', ← e6]
theorem matrixEqSubmodule (hc : ∀ y ∈ hermitianDomain L x, ∃ Y, matrixInProof_21 L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ hermitianDomain L x) :
    ∃ b ∈ zzImpl L h, ∃ a ∈ zzImpl L h, ∃ l ∈ zzImpl L h, ∃ Y, matrixInProof_21 L x *ᵥ Y = -Y ∧ (∀ u ∈ submoduleInProof_3 L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.matrixEqExp hy
  obtain ⟨Z, hZImpl, rfl⟩ := hc y' hy'
  have hθ := matrixInProof_71 t.mem.1
  have hIsNonarchimedeanBound := matrixEqOne_6 t.mem.1
  have h1 := matrixEqExp_2 t.mem hZImpl
  have h2 : Z ∈ submoduleInProof_3 L h 0 := by
    have h3 := valueEqZero_1280 t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (matrixIdentity_240 t.mem (by rw [mulVec_add, hZImpl, neg_add])) (by
      rw [addIdentity_2, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (rangeEqExp Z).matrixInProof_21 (expEqOne_2 _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [mulVecDotProductEq, mulVec_add] at h3
    rw [addLeN]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ submoduleInProof_3 L h 1, ∃ z ∈ submoduleInProof_3 L h 1, w = ad L ℝ u *ᵥ matrixInProof_21 L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (matrixInProof_21 L x).mulVecLin ⊓ (submoduleInProof_3 L h 0 ⊓ zzImpl L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using submoduleMembership_16 hu (matrixMemSubmodule_5 t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show matrixInProof_21 L x *ᵥ _ ∈ 𝔩
    rw [hθ.colIdentity, matrixEqV_2 t.mem, mulVecDotProductEq]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := continuousLinearMapProj t.mem 𝔩 Z
  have hMatrixIdentity_76 : ∀ u v, (matrixInProof_21 L x *ᵥ u) ⬝ᵥ isKillingDistinct L ℝ *ᵥ matrixInProof_21 L x *ᵥ v = u ⬝ᵥ isKillingDistinct L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.isKillingDistinct hIsNonarchimedeanBound]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ isKillingDistinct L ℝ *ᵥ (Z - l) = 0 := fun u hu => (hMatrixIdentity_76 _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : matrixInProof_21 L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (vEqZero_7 t.mem (by
    have hm : matrixInProof_21 L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, hZImpl, show -Z - matrixInProof_21 L x *ᵥ l + (Z - l) = -(matrixInProof_21 L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, matrixEqV_2 t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have h6Impl : ∀ u ∈ submoduleInProof_3 L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => vEqZero_7 t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ submoduleMembership_16 (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [vecMulTransposeDotProductMulVecEq, traceIdentityTraceMulCommEq, mulVecDotProductEq u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ submoduleInProof_3 L h 1, ad L ℝ (Z - l) *ᵥ matrixInProof_21 L x *ᵥ u = 0 := fun u hu => by
    have := hθ.colIdentity (Z - l) u
    rwa [h6Impl u hu, mulVec_zero, h5, matrixMapNegEq, neg_mulVec, eq_comm, neg_eq_zero] at this
  have h8Impl : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [arithmeticEqMvPolynomial, h6Impl u hu, h7 z hz, valueEqZero, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.rangeInclusion
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, h6Impl, ?_, ?_, ?_⟩
  · rw [mulVecDotProductEq, addLeN.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, h6Impl p hp, ← matrixEqV_2 t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ matrixMemSubmodule_5 t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((mulIdentity_3 (Z - l) l).symm.trans (by rw [h8Impl, valueEqZero]))).symm, ← addIdentity_2, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end ConstVarSaturationData

end PureShimura.AutomorphicForms.G
