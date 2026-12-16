import P.MixedShimuraVarieties.MixedShimuraData.MulVecAddMulVecMulVec

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set
open OptimalSubvarieties (matrixInProof_12)
variable {n : ℕ} {D : Datum n} {y v : MatrixMvPolynomialCondition n ℝ} {s μ μ₀ : MatrixMvPolynomialCondition n ℂ} {a c c' : FlipCondition n ℝ} {ι : Type} (ρ : ι → MatrixMvPolynomialCondition n ℂ) {χ : MatrixMvPolynomialCondition n ℚ}

def PbImpl : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem fMembership_24 {f g : ι → ℝ} (h : g ∈ PbImpl ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ PbImpl ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem algebraMapMemSumFnMem (x : ℝ) : (fun _ => x) ∈ PbImpl ρ := (PbImpl ρ).algebraMap_mem x
theorem sumMembership_47 {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ PbImpl ρ) : (fun t => ∑ k, f k t) ∈ PbImpl ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def submonoidInProof_3 : Subalgebra ℝ (ι → FlipCondition n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ PbImpl ρ}
  mul_mem' h h' i j := sumMembership_47 ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := algebraMapMemSumFnMem ρ _
theorem submonoidMembership_9 (A : FlipCondition n ℝ) : (fun _ => A) ∈ submonoidInProof_3 ρ := fun _ _ => algebraMapMemSumFnMem ρ _
theorem sumMembershipMulMemMem {F : ι → FlipCondition n ℝ} (h : F ∈ submonoidInProof_3 ρ) (u v : MatrixMvPolynomialCondition n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ PbImpl ρ :=
  sumMembership_47 ρ fun i => mul_mem (algebraMapMemSumFnMem ρ _) (sumMembership_47 ρ fun j => mul_mem (h i j) (algebraMapMemSumFnMem ρ _))
theorem submonoidMembership_7 (f : ℂ →ₗ[ℝ] ℝ) (P : FlipCondition n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ submonoidInProof_3 ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ matrixInProof_14 D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem submonoidMembership_8 {x : ι → MatrixMvPolynomialCondition n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ submonoidInProof_3 ρ) : (fun t => erImpl D (x t)) ∈ submonoidInProof_3 ρ ∧ (fun t => erImpl D (-x t)) ∈ submonoidInProof_3 ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((submonoidInProof_3 ρ).smul_mem (pow_mem h 2) _), by
    simp only [erImpl, matrixMapNegEq]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((submonoidInProof_3 ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def prodMemF (D : Datum n) (x : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℝ := subgroupEquiv_4 D ℝ *ᵥ x - mapDomainEqDegree D ℝ x • ofRealIdentity_3 ℝ D.w
def atTopElim (D : Datum n) (χ : MatrixMvPolynomialCondition n ℚ) (y x : MatrixMvPolynomialCondition n ℝ) : ℝ := -(prodMemF D x ⬝ᵥ (isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) *ᵥ prodMemF D x) + mapDomainEqDegree D ℝ x ^ 2 +
  ofRealIdentity_3 ℝ χ ⬝ᵥ (ad D.L ℝ (colIdentityMemValuationSubring D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ colIdentityMemValuationSubring D ℝ *ᵥ x + (BinaryPolynomialImpl D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomialImpl D ℝ *ᵥ x
def AddSubgroupEncardCondition (D : Datum n) (χ : MatrixMvPolynomialCondition n ℚ) : FlipCondition n ℝ := isKillingDistinct D.L ℝ + matrixInProof_9 D ℝ χ + (BinaryPolynomialImpl D ℝ)ᵀ * BinaryPolynomialImpl D ℝ
theorem binaryPolynomialIdentity_5 (u z : MatrixMvPolynomialCondition n ℝ) : u ⬝ᵥ AddSubgroupEncardCondition D χ *ᵥ z = u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z - ofRealIdentity_3 ℝ χ ⬝ᵥ ad D.L ℝ (colIdentityMemValuationSubring D ℝ *ᵥ u) *ᵥ colIdentityMemValuationSubring D ℝ *ᵥ z +
    (BinaryPolynomialImpl D ℝ *ᵥ u) ⬝ᵥ BinaryPolynomialImpl D ℝ *ᵥ z := by
  rw [AddSubgroupEncardCondition, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, matrixIdentity_442, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : SubRelCondition D y) (p : addSubmonoidInProof D y (ofRealIdentity_3 ℝ χ))
include h p
theorem valuePos_191 {x : MatrixMvPolynomialCondition n ℝ} (z : x ≠ 0) : 0 < atTopElim D χ y x := by
  have a : prodMemF D x ≠ 0 → prodMemF D x ⬝ᵥ (isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) *ᵥ prodMemF D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (matrixEqZero_4 x) ((G D ℝ 0).smul_mem _ finsuppStrictBound))).2 c (by rw [← existsEndIsPrimitiveRoot]; exact matrixInProof_78 (minAnalyticAt h) _)
  have b := p _ (matrixEqOne_4 x)
  rw [mulVec_mulVec] at b
  have a' : prodMemF D x ⬝ᵥ (isKillingDistinct D.L ℝ * matrixInProof_21 D.L y) *ᵥ prodMemF D x ≤ 0 := (eq_or_ne (prodMemF D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ ofRealIdentity_3 ℝ χ ⬝ᵥ (ad D.L ℝ (colIdentityMemValuationSubring D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ colIdentityMemValuationSubring D ℝ *ᵥ x :=
    (eq_or_ne (colIdentityMemValuationSubring D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (BinaryPolynomialImpl D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomialImpl D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (mapDomainEqDegree D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [atTopElim] at q
  have e0 : prodMemF D x = 0 := by_contra fun e => by linarith [a e]
  rw [prodMemF, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show mapDomainEqDegree D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← mulEqSubring (D := D) x, e0, show colIdentityMemValuationSubring D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (BinaryPolynomialImpl D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomialImpl D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem addBound_691 : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * atTopElim D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : MatrixMvPolynomialCondition n ℝ) 1).exists_forall_le' (f := atTopElim D χ y) (a := 0)
    (Continuous.continuousOn (by unfold atTopElim prodMemF mapDomainEqDegree; fun_prop)) fun x m => valuePos_191 h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [atTopElim, prodMemF, mapDomainEqDegree]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : MatrixMvPolynomialCondition n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : prodMemF D (t • u) = t • prodMemF D u := by simp only [prodMemF, mapDomainEqDegree, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : atTopElim D χ y (t • u) = t ^ 2 * atTopElim D χ y u := by
    simp only [atTopElim, e1, mapDomainEqDegree, mulVec_smul, smul_dotProduct, dotProduct_smul, matrixMapSmulEq, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem isUnitDet_19 : IsUnit (AddSubgroupEncardCondition D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (AddSubgroupEncardCondition D χ).mulVecLin).2 fun z e => by_contra fun c => (valuePos_191 h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (binaryPolynomialIdentity_5 u z).symm.trans (by rw [show AddSubgroupEncardCondition D χ *ᵥ z = 0 from e, dotProduct_zero])
  have mvPolynomialInProof : ∀ u, isKillingDistinct D.L ℝ *ᵥ subgroupEquiv_4 D ℝ *ᵥ u = isKillingDistinct D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← mulEqSubring (D := D) u, mulVec_add, mulVec_add, valueEqZero_700 (matrixEqOne_4 u), valueEqZero_700 (prodEqMul u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ z = 0 := fun u => by
    rw [traceIdentityTraceMulCommEq, ← mvPolynomialInProof, traceIdentityTraceMulCommEq]; simpa [subgroupEquivEqBinaryPolynomial_2 (matrixEqZero_4 u), valueEqZero, -mulVec_mulVec] using f (subgroupEquiv_4 D ℝ *ᵥ u)
  have t : mapDomainEqDegree D ℝ z = 0 := by rw [tailIdentity, traceIdentityTraceMulCommEq z, k, mul_zero]
  have m := mulVecMulVecMulVecSmulMem h.1 (matrixEqOne_4 z)
  have f1 := f (ad D.L ℝ y *ᵥ colIdentityMemValuationSubring D ℝ *ᵥ z)
  have f2 := f (BinaryPolynomialImpl D ℝ *ᵥ z)
  rw [k, (subgroupEquivEqBinaryPolynomial m).2.1, (subgroupEquivEqBinaryPolynomial m).2.2, mulVecDotProductEq] at f1
  rw [k, (mulEqE (prodEqMul z)).2.1, (mulEqE (prodEqMul z)).2.2, valueEqZero] at f2
  rw [atTopElim, prodMemF, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, traceIdentityTraceMulCommEq, mvPolynomialInProof, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem completionEqU (h : SubRelCondition D y) (hc : MvPolynomialIsHomogeneousCondition D.L c) (e : c * c' = 1) (w : c *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, atTopElim D χ (c *ᵥ y) (c *ᵥ x) = atTopElim D χ y x) ∧ cᵀ * AddSubgroupEncardCondition D χ * c = AddSubgroupEncardCondition D χ := by
  have p : ∀ x, subgroupEquiv_4 D ℝ *ᵥ c *ᵥ x = c *ᵥ subgroupEquiv_4 D ℝ *ᵥ x ∧ colIdentityMemValuationSubring D ℝ *ᵥ c *ᵥ x = c *ᵥ colIdentityMemValuationSubring D ℝ *ᵥ x ∧ BinaryPolynomialImpl D ℝ *ᵥ c *ᵥ x = BinaryPolynomialImpl D ℝ *ᵥ x := fun x => by
    have := toPIdentity (lieInProof_4 hc w (matrixEqZero_4 x)) (lieInProof_4 hc w (matrixEqOne_4 x)) (lieInProof_4 hc w (prodEqMul x))
    rwa [← mulVec_add, ← mulVec_add, mulEqSubring, f _ (prodEqMul x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.isKillingDistinct e]
  refine ⟨fun x => ?_, mvPolynomialIdentity_4 fun u z => ?_⟩
  · have t : mapDomainEqDegree D ℝ (c *ᵥ x) = mapDomainEqDegree D ℝ x := by rw [tailIdentity, tailIdentity, ← k x, w]
    have g : prodMemF D (c *ᵥ x) = c *ᵥ prodMemF D x := by rw [prodMemF, prodMemF, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [atTopElim, t, g, p, hc.matrixInProof_21 e, ← mulVec_mulVec, ← hc.colIdentity, k, f _ (mulVecMulVecMulVecSmulMem_2 (matrixEqOne_4 x) (mulVecMulVecMulVecSmulMem h.1 (matrixEqOne_4 x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [binaryPolynomialIdentity_5, p, k, ← hc.colIdentity, f _ (mulVecMulVecMulVecSmulMem_2 (matrixEqOne_4 u) (matrixEqOne_4 z))]
theorem imLmEqReLm (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (subgroupEquiv_4 D ℂ *ᵥ matrixMvPolynomial_3 D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (colIdentityMemValuationSubring D ℂ *ᵥ matrixMvPolynomial_3 D y v s) = v ∧ reLm ∘ (BinaryPolynomialImpl D ℂ *ᵥ matrixMvPolynomial_3 D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := subgroupEquivEqComapIdentity h hvImpl hs
  rw [a, b, c, comapIdentityIdentity_24, comapIdentityIdentity_24]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [comapIdentity, ofRealIdentity_3]
theorem adjoinLeSubmodule {y' : MatrixMvPolynomialCondition n ℝ} {s' : MatrixMvPolynomialCondition n ℂ} (h : SubRelCondition D y) (h' : SubRelCondition D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : ArithmeticActionCondition_2 D μ₀ a)
    (e : matrixInProof_12 a *ᵥ matrixMvPolynomial_3 D y 0 s = matrixMvPolynomial_3 D y' 0 s') : (erImpl D (reLm ∘ s - reLm ∘ s') * a) *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w ∧
      (erImpl D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [addIdentity_282 h hs, addIdentity_282 h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← comapIdentityIdentity_41, matrixEqComapIdentity, matrixEqComapIdentity, isCartanSubalgebraEqC b.2.2.1 hs] at e
  have m := sub_mem (matrixIdentityMatrixMem reLm hs) (matrixIdentityMatrixMem reLm hs')
  have m' := sub_mem (matrixIdentityMatrixMem imLm hs) (matrixIdentityMatrixMem imLm hs')
  have e1 : a *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [comapIdentity] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [comapIdentity] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have e3Impl := MvPolynomialIsHomogeneousCondition.colIdentity b.2.1 y (ofRealIdentity_3 ℝ D.w)
  rw [e1, e2] at e3Impl
  simp only [toPIdentitySubgroupEquivEq (k := 0) h.1, toPIdentitySubgroupEquivEq (k := 0) h'.1, toPIdentitySubgroupEquivEq m', addIdentity_2, add_mulVec, mulVec_add, mulVec_smul, valueEqZero_90 m' m, h'.2.2.2 t m] at e3Impl
  have e4 : u = 0 := by simpa using e3Impl
  simp only [← mulVec_mulVec, e1, e2, e4, erImpl, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, toPIdentitySubgroupEquivEq m,
    valueEqZero_90 m m, mulVecDotProductEq t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ pts D) (q : μ ∈ hermitianDomain D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, ArithmeticActionCondition_2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖matrixInProof_12 a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, hvImpl, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (normLeExp h hvImpl hs).1 q
  have hy := affineHeightIdeal.appIdentity_4 m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (addSubmonoidInProof_5 (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := addBound_691 (χ := χ) hy p
  have u := isUnitDet_19 (χ := χ) hy p
  let ρ := fun a : {a // ArithmeticActionCondition_2 D (matrixMvPolynomial_3 D y₀ v₀ s₀) a} => matrixInProof_12 a.1 *ᵥ matrixMvPolynomial_3 D y v s
  have k : ∀ a, ∃ c c' : FlipCondition n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * atTopElim D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (subgroupEquiv_4 D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (AddSubgroupEncardCondition D χ)⁻¹ * (c'ᵀ * AddSubgroupEncardCondition D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (colIdentityMemValuationSubring D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (BinaryPolynomialImpl D ℂ *ᵥ ρ a) → a.1 = erImpl D v' * erImpl D (-t) * c * erImpl D (-v) ∧
          a.1⁻¹ = erImpl D v * c' * erImpl D t * erImpl D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (normLeExp h hvImpl hs).1 (matrixMembership_13 a.2 q)
    obtain ⟨c0, c1, c2⟩ := imLmEqReLm (affineHeightIdeal.appIdentity_4 m') b' d'
    have A := mulAssocMulNonsingInvCancelLeft (matrixAddMem_2 h hvImpl hs (neg_mem b')) (mulAssocMulNonsingInvCancelLeft a.2 (matrixAddMem_2 h hvImpl hs b))
    have T := sub_mem (matrixIdentityMatrixMem reLm d) (matrixIdentityMatrixMem reLm d')
    have C := mulAssocMulNonsingInvCancelLeft (mulIdentityAddIdentity h hvImpl hs T) A
    obtain ⟨w, z⟩ := adjoinLeSubmodule hy (affineHeightIdeal.appIdentity_4 m') d d' A (by
      rw [matrixIdentity_25, matrixIdentity_25, ← mulVec_mulVec, ← mulVec_mulVec, existsMatrixFinrank hy b d, e, inlLeExp (affineHeightIdeal.appIdentity_4 m') b' d'])
    generalize hc : erImpl D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', i1Impl⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := completionEqU (χ := χ) hy C.2.1 i1Impl w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, i1Impl, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * AddSubgroupEncardCondition D χ = AddSubgroupEncardCondition D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, i1Impl, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have i2Impl := mul_eq_one_comm.1 i1Impl
    have j1Impl := (mulIdentity_752 b).2.1
    have j2Impl := (mulIdentity_752 b').2.1
    have hValuationSubringGtPowerSeries := mul_eq_one_comm.1 (mulIdentity_752 T).2.1
    subst hc
    generalize erImpl D v = X, erImpl D (-v) = X', erImpl D v' = Y, erImpl D (-v') = Y', erImpl D (-(_ - _)) = Z', erImpl D (_ - _) = Z at i2Impl j1Impl j2Impl hValuationSubringGtPowerSeries ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * j1Impl) - j2Impl * a.1 * X * X' - Y * hValuationSubringGtPowerSeries * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * i2Impl * X' + j1Impl - X * c' * Z * Y' * a.1 * j1Impl)⟩
  choose c c' k1Impl k2Impl k3 using k
  have Y := submonoidMembership_7 (D := D) ρ (-imLm) (subgroupEquiv_4 D ℂ)
  have V := submonoidMembership_8 ρ (submonoidMembership_7 (D := D) ρ ((2 : ℝ) • reLm) (colIdentityMemValuationSubring D ℂ))
  have T := submonoidMembership_8 (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (BinaryPolynomialImpl D ℂ *ᵥ ρ a)) (by
    simp only [subIdentity]; exact sub_mem (submonoidMembership_9 ρ _) (submonoidMembership_7 ρ _ _))
  have n1 : c' ∈ submonoidInProof_3 ρ := fun i j => fMembership_24 ρ (add_mem (one_mem _) (mul_mem (algebraMapMemSumFnMem ρ ε) (add_mem (add_mem (add_mem (neg_mem (sumMembershipMulMemMem ρ
    (mul_mem (submonoidMembership_9 ρ _) (add_mem (one_mem _) ((submonoidInProof_3 ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (algebraMapMemSumFnMem ρ _))
      (sumMembershipMulMemMem ρ (mul_mem (submonoidMembership_9 ρ _) Y) _ _)) (algebraMapMemSumFnMem ρ _)))) fun a => k1Impl a i j
  have n2Impl : c ∈ submonoidInProof_3 ρ := (congrArg (· ∈ submonoidInProof_3 ρ) (funext k2Impl)).mpr
    (mul_mem (submonoidMembership_9 ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ submonoidInProof_3 ρ from fun i j => n1 j i) (submonoidMembership_9 ρ _)))
  have toNNRealSubmodule := (congrArg (· ∈ submonoidInProof_3 ρ) (funext fun a => (k3 a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) n2Impl) (submonoidMembership_9 ρ _))
  have powBoundInProof_3 := (congrArg (· ∈ submonoidInProof_3 ρ) (funext fun a => (k3 a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (submonoidMembership_9 ρ _) n1) T.1) V.2)
  have differentiableOnIdentity : ∀ f ∈ PbImpl ρ, (fun a => |f a|) ∈ PbImpl ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := sumMembership_47 ρ fun p : Fin n × Fin n => add_mem (differentiableOnIdentity _ (toNNRealSubmodule p.1 p.2)) (differentiableOnIdentity _ (powBoundInProof_3 p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def subringInProof_15 (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) : Subgroup (memPts n) where
  carrier := {γ | ArithmeticActionCondition_2 D μ₀ (idealIdentity ℝ γ)}
  mul_mem' a b := (congrArg (ArithmeticActionCondition_2 D μ₀) (idealIdentityIdentity_2 _ _)).mpr (mulAssocMulNonsingInvCancelLeft a b)
  one_mem' := (congrArg (ArithmeticActionCondition_2 D μ₀) idealIdentityEqOne).mpr mulOneOneMulVec
  inv_mem' a := (congrArg (ArithmeticActionCondition_2 D μ₀) (inv_eq_right_inv (idealIdentityIdentity _).1)).mp (mulEqLie a)
theorem subringIff_33 {Γ : Subgroup (memPts n)} : DimCondition D μ₀ Γ ↔ Γ ≤ subringInProof_15 D μ₀ ∧ (Γ.subgroupOf (subringInProof_15 D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (subringInProof_15 D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (subringInProof_15 D μ₀ ⧸ Γ.subgroupOf (subringInProof_15 D μ₀)) := .of_surjective
      (fun t : (subringInProof_15 D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (subringInProof_15 D μ₀).mul_mem γ.2 ((subringInProof_15 D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : subringInProof_15 D μ₀ ⧸ Γ.subgroupOf (subringInProof_15 D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (subringInProof_15 D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem subgroupEquiv_2 : SubfieldCountableCondition := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨mulAssocMulNonsingInvCancelLeft a b, mulEqLie a⟩, fun μ q => ⟨fun s m => ?_, matrixIdentity_606 h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, hvImpl, hs, rfl⟩ := h₀
    exact addMembership_8 h hvImpl hs m q
  obtain ⟨-, a⟩ := subringIff_33.1 a
  obtain ⟨-, b⟩ := subringIff_33.1 b
  refine ⟨(Γ.subgroupOf (subringInProof_15 D μ₀) ⊓ Γ'.subgroupOf (subringInProof_15 D μ₀)).normalCore.map (subringInProof_15 D μ₀).subtype, ?_,
    subringIff_33.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (subringInProof_15 D μ₀) ⊓ Γ'.subgroupOf (subringInProof_15 D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (subringInProof_15 D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end MixedShimura.S
