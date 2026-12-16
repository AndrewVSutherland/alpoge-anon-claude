import P.MixedShimuraVarieties.MixedShimuraData.MulVecAddMulVecMulVec

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set
open OptimalSubvarieties (matrixInProof_12)
variable {n m k : ℕ} {D : Datum n} {y y₀ v : MatrixMvPolynomialCondition n ℝ} {s u ξ ν μ : MatrixMvPolynomialCondition n ℂ}

theorem morGtBound {M N : FlipCondition n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : matrixInProof_12 M *ᵥ u = matrixInProof_12 N *ᵥ u := by
  rw [xEqComapIdentity u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, matrixEqComapIdentity, matrixEqComapIdentity, matrixEqComapIdentity, matrixEqComapIdentity, h _ (matrixIdentityMatrixMem _ q), h _ (matrixIdentityMatrixMem _ q)]
theorem lEqZero (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [xEqComapIdentity u, h, h, comapIdentityEqZero_3]; simp
theorem comapIdentityIdentity_45 (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (comapIdentity y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, subIdentity, matrixMapSmulEq, matrixMapSmulEq, sub_mulVec, smul_mulVec, smul_mulVec, ← W, iffSubmoduleMemIInf.1 q, smul_smul]
theorem idealInProof_3 {x : MatrixMvPolynomialCondition n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ subgroupEquiv_4 D ℂ *ᵥ ξ = -(subgroupEquiv_4 D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ ξ = -(colIdentityMemValuationSubring D ℂ *ᵥ ξ) := by
  have := singleIdentity_5 (D := D) x ξ
  simp only [e, subgroupEquivEqBinaryPolynomial_2 h, valueEqZero, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem mulEqPow_41 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * noncommRing (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (finitePlaceLeInfinitePlace c (by rw [← mulIdentity_3, e, matrixMapNegEq])).imp_right And.right
theorem mulEqZero_3 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : noncommRing (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := mulIdentity_3 (L := D.L) μ ν
  rw [e] at k
  have := (finitePlaceLeInfinitePlace (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [noncommRing_2, neg_mul_neg, neg_add_eq_sub] at this
theorem comapIdentityIdentity_43 (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : MvPolynomialIsHomogeneousCondition D.L (e2 D s * e2 D (comapIdentity v)) ∧
    e2 D s * e2 D (comapIdentity v) * (e2 D (-comapIdentity v) * e2 D (-s)) = 1 ∧ matrixMvPolynomial_3 D y v s = (e2 D s * e2 D (comapIdentity v)) *ᵥ m₀ D y :=
  have a := mulEqOne_55 (powEqZero_7 hs)
  have b := mulEqOne_55 (powEqZero_7 (mvPolynomialDistBound hvImpl))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (comapIdentity v)), b.2, one_mul, a.2], by rw [comapIdentityIdentity_20, addIdentity_354 hs, mulVec_mulVec]⟩
section
variable (h : SubRelCondition D y)
include h
theorem subMemSubmoduleMem : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (mvPolynomialDistBound (k := 0) h.1)) (Submodule.smul_mem _ _ finsuppStrictBound)
theorem coeffEqConstantCoeff (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := morGtBound (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [matrixIdentity_25, matrixEqComapIdentity_4, ← mulVec_mulVec, show matrixInProof_12 ((-4⁻¹ : ℝ) • 1 : FlipCondition n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [matrixInProof_12, e], smul_mulVec, one_mulVec] at this
  rw [comapIdentityIdentity_45 (mulVecMulVecMulVecSmulMem (subMemSubmoduleMem h) q), comapIdentityIdentity_45 q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem coeffIdentity_3 (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [comapIdentityIdentity_45 q, mulIdentity_77 (minAnalyticAt h) _ q, comapIdentityEqZero_2 h]; simp
theorem mulIdentity_759 : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := aEqB_2 fun u => by
  have a := mvPolynomialDistBound (k := 0) h.1
  have := morGtBound (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, matrixMapNegEq, neg_mulVec]) (matrixEqZero_4 u)
  rw [matrixIdentity_25, matrixIdentity_25, matrixEqComapIdentity_4, matrixEqComapIdentity_4, comapIdentityIdentity_11, matrixMapNegEq, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← mulEqSubring (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, coeffEqConstantCoeff h (matrixEqOne_4 u), coeffIdentity_3 h (prodEqMul u), mulVec_neg, neg_neg, comapIdentityIdentity_45 (matrixEqZero_4 u), comapIdentityIdentity_45 (mulVecMulVecMulVecSmulMem a (matrixEqZero_4 u)),
    comapIdentityIdentity_45 (mulVecMulVecMulVecSmulMem a (mulVecMulVecMulVecSmulMem a (matrixEqZero_4 u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem smulMulVecSubMulVecEq_2 (q : u ∈ G D ℂ 1) : noncommRing (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [noncommRing, smul_mulVec, sub_mulVec, ← mulVec_mulVec, coeffEqConstantCoeff h q]; module
theorem reLmEqV (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ comapIdentity v) = v := by
  rw [comapIdentityIdentity_45 (mvPolynomialDistBound q), comapIdentityIdentity_24]; funext i; simp [comapIdentity]
end
theorem lIdentity (h : μ ∈ pts D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, hvImpl, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := comapIdentityIdentity_43 (y := y) hvImpl hs
  have b' := mul_eq_one_comm.1 b
  have := mulIdentity_759 h
  rw [← matrixMvPolynomial_3, c, a.singleIdentity_3 b]
  generalize e2 D s * e2 D (comapIdentity v) = g, e2 D (-comapIdentity v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def subringInProof_7 (D : Datum n) (μ₀ ξ μ : MatrixMvPolynomialCondition n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem subringInProof_7.map {μ₀ : MatrixMvPolynomialCondition n ℂ} {g : FlipCondition n ℂ} (t : subringInProof_7 D μ₀ ξ μ) (a : MvPolynomialIsHomogeneousCondition D.L g) : subringInProof_7 D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [subringInProof_7, ← mulVec_add, ← mulVec_sub, ← a.colIdentity, t]
section
variable (h₀ : SubRelCondition D y₀) (h : SubRelCondition D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : subringInProof_7 D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem LieCastCondition (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (mulEqPow_41 (mulIdentity_759 h₀) e).1
  have b := congrArg (· *ᵥ u) (mulEqZero_3 (mulIdentity_759 h) t)
  have k := add_mem (subMemSubmoduleMem h₀) x0
  simp only [← mulVec_mulVec, smulMulVecSubMulVecEq_2 h₀ q, smulMulVecSubMulVecEq_2 h (mulVecMulVecMulVecSmulMem (sub_mem (subMemSubmoduleMem h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [subIdentity, sub_mulVec, mulVec_sub, coeffEqConstantCoeff h q, sub_eq_zero] at b
  rw [mulVecDotProductEq u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (mulVecMulVecMulVecSmulMem k q), by rw [addIdentity_2, add_mulVec, mulVec_add, coeffEqConstantCoeff h₀ q, arithmeticEqMvPolynomial _ ξ, e, a, matrixMapNegEq, neg_mulVec]; abel, rfl⟩
theorem comapIdentityEqU {χ : MatrixMvPolynomialCondition n ℝ} (p₀ : addSubmonoidInProof D y₀ χ) (p : addSubmonoidInProof D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (comapIdentity (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have hvImpl := matrixIdentityMatrixMem ((-2 : ℝ) • reLm) (mulVecMulVecMulVecSmulMem (subMemSubmoduleMem h) q)
  have r := reLmEqV h hvImpl
  obtain ⟨a, b, c⟩ := LieCastCondition h₀ h x0 e t (mvPolynomialDistBound hvImpl)
  rw [← c] at r
  generalize ad D.L ℂ (comapIdentity _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := mulVecMulVecMulVecSmulMem (subMemSubmoduleMem h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := coeffEqConstantCoeff h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have e3Impl := reLmEqV h (matrixIdentityMatrixMem imLm d')
    rw [xEqComapIdentity x, e2, comapIdentityEqZero_3, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at e3Impl
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun e3Impl i; simp [comapIdentity] at this ⊢; linarith, comapIdentityEqZero_3, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [comapIdentityIdentity_45 d] at z z'
  have z2Impl : matrixInProof_12 (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← addIdentity_2, matrixEqComapIdentity_4, show comapIdentity (y₀ + y) = comapIdentity y₀ + comapIdentity y from map_add (ofRealAmToLinearMap n) _ _, addIdentity_2, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (lEqZero fun φ => by_contra fun c => (add_pos (p₀ _ (matrixIdentityMatrixMem φ d) c) (p _ (matrixIdentityMatrixMem φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← matrixIdentity_441 φ (_ + _), z2Impl, show φ ∘ (0 : MatrixMvPolynomialCondition n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem T2Impl (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (comapIdentity v) *ᵥ (m₀ D y₀ + ξ) = u) :
    subringInProof_7 D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (comapIdentity v) *ᵥ u)) (matrixMvPolynomial_3 D y v s) := by
  obtain ⟨a, -, c⟩ := comapIdentityIdentity_43 (y := y) hvImpl hs
  have q := f ▸ (LieCastCondition h₀ h x0 e t (mvPolynomialDistBound hvImpl)).1
  have z : mapDomainEqDegree D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, valueEqZero_154]
  have := t.map a
  rw [subringInProof_7, ← c, ← mulVec_add] at this
  rw [subringInProof_7, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (comapIdentity v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [addIdentity_354 hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, valueEqZero_108 hs q,
    valueEqZero_90 hs (mulVecMulVecMulVecSmulMem_2 (mvPolynomialDistBound hvImpl) q), mulVecDotProductEq s ξ, mulVecDotProductEq s (m₀ D y₀), coeffIdentity_3 h₀ hs, mulIdentity_77 (minAnalyticAt h) ξ hs, z]
  module
end
end MixedShimura.S
