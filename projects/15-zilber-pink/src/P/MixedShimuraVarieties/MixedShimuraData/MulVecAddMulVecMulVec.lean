import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set
open OptimalSubvarieties (matrixInProof_12)
open NormedSpace (exp)
variable {n k : ℕ} {D : Datum n} {y y₀ v v' v₀ t Y : MatrixMvPolynomialCondition n ℝ} {s s' s₀ μ μ₀ : MatrixMvPolynomialCondition n ℂ} {a a' b : FlipCondition n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : MatrixMvPolynomialCondition n R}
theorem mEqN_4 {M N : FlipCondition n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := aEqB_2 fun u => by
  rw [← mulEqSubring (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (matrixEqZero_4 u), h _ _ (matrixEqOne_4 u), h _ _ (prodEqMul u)]
theorem powEqZero_7 (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := mEqN_4 (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact differentiableAtGtIntegral (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact addMembership_2 h (addMembership_2 h (addMembership_2 h m)))
theorem mulEqZero_35 (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := mEqN_4 (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact differentiableAtGtIntegral (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact addMembership_2 h (addMembership_2 h' m))
theorem mulVecMulVecMulVecSmulMem (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using addMembership_2 h h'
theorem mulVecMulVecMulVecSmulMem_2 (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := addMembership_2 (j := 1) (k := 1) h h'
theorem valueEqZero_700 (h : x ∈ G D R (k + 1)) : isKillingDistinct D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (valueEqZero_52 (D := D) (R := R))
  simp only [← mulVec_mulVec, iffSubmoduleMemIInf.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem matrixEqComapIdentity {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : MatrixMvPolynomialCondition n ℝ) : matrixInProof_12 A *ᵥ comapIdentity x = comapIdentity (A *ᵥ x) := (comapIdentityEqOfReal A x).symm
theorem matrixEqComapIdentity_4 (x : MatrixMvPolynomialCondition n ℝ) : matrixInProof_12 (ad D.L ℝ x) = ad D.L ℂ (comapIdentity x) := (comapIdentityEqOfRealHom x).symm
theorem comapIdentityIdentity_24 (x u : MatrixMvPolynomialCondition n ℝ) : ad D.L ℂ (comapIdentity x) *ᵥ comapIdentity u = comapIdentity (ad D.L ℝ x *ᵥ u) := by rw [← matrixEqComapIdentity_4, matrixEqComapIdentity]
theorem comapIdentityIdentity_41 : comapIdentity (ofRealIdentity_3 ℝ D.w) = ofRealIdentity_3 ℂ D.w := mapRatCastMatrixEq_2 ofRealHom _
theorem matrixEqOne_18 : matrixInProof_12 (1 : FlipCondition n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem matrixIdentity_441 {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : MatrixMvPolynomialCondition n ℂ) : f ∘ (matrixInProof_12 A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [matrixInProof_12, mulVec, dotProduct, ← real_smul]
theorem matrixIdentityMatrixMem (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [iffSubmoduleMemIInf, ← matrixIdentity_441, show matrixInProof_12 (W D ℝ) = W D ℂ from mapMatrixIdentity_15 ofRealHom, iffSubmoduleMemIInf.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem xEqComapIdentity (x : MatrixMvPolynomialCondition n ℂ) : x = comapIdentity (reLm ∘ x) + I • comapIdentity (imLm ∘ x) := funext fun i => by simp [comapIdentity, mul_comm I]
theorem matrixIff_19 : MvPolynomialIsHomogeneousCondition D.L a ↔ MvPolynomialIsHomogeneousCondition D.L (matrixInProof_12 a) := ⟨fun h x => by
    have : ∀ u, matrixInProof_12 a * ad D.L ℂ (comapIdentity u) = ad D.L ℂ (matrixInProof_12 a *ᵥ comapIdentity u) * matrixInProof_12 a := fun u => by rw [matrixEqComapIdentity, ← matrixEqComapIdentity_4, ← matrixEqComapIdentity_4, ← matrixIdentity_25, h, matrixIdentity_25]
    rw [xEqComapIdentity x, mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => injectiveMatrix_5 (by rw [matrixIdentity_25, matrixIdentity_25, matrixEqComapIdentity_4, matrixEqComapIdentity_4, h, matrixEqComapIdentity])⟩
theorem isCartanSubalgebraEqC (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : matrixInProof_12 a *ᵥ s = s := by
  rw [xEqComapIdentity s, mulVec_add, mulVec_smul, matrixEqComapIdentity, matrixEqComapIdentity, f _ (matrixIdentityMatrixMem _ h), f _ (matrixIdentityMatrixMem _ h)]
def erImpl (D : Datum n) (v : MatrixMvPolynomialCondition n ℝ) : FlipCondition n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem matrixEqComapIdentity_5 (v : MatrixMvPolynomialCondition n ℝ) : matrixInProof_12 (erImpl D v) = e2 D (comapIdentity v) := by
  change ofRealHom.mapMatrix _ = _
  rw [erImpl, map_add, map_add, map_one, mapMatrixIdentity_17, map_pow, e2, comapIdentityEqOfRealHom]; rfl
theorem mulEqOne_55 (h : ad D.L ℂ s ^ 3 = 0) : MvPolynomialIsHomogeneousCondition D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨powThreeMulVecMulVec h, by rw [e2, e2, matrixMapNegEq]; exact mulEqOne_20 h⟩
theorem comapIdentityIdentity_11 (v : MatrixMvPolynomialCondition n ℝ) : comapIdentity (-v) = -comapIdentity v := map_neg (ofRealAmToLinearMap n) v
theorem comapIdentityEqZero_3 : comapIdentity (0 : MatrixMvPolynomialCondition n ℝ) = 0 := map_zero (ofRealAmToLinearMap n)
theorem mulIdentity_752 (h : v ∈ G D ℝ (k + 1)) : MvPolynomialIsHomogeneousCondition D.L (erImpl D v) ∧ erImpl D v * erImpl D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, erImpl D v *ᵥ s = s :=
  ⟨matrixIff_19.2 (matrixEqComapIdentity_5 (D := D) v ▸ (mulEqOne_55 (powEqZero_7 (mvPolynomialDistBound h))).1), injectiveMatrix_5 (by rw [matrixIdentity_25, matrixEqComapIdentity_5, matrixEqComapIdentity_5, comapIdentityIdentity_11, (mulEqOne_55 (powEqZero_7 (mvPolynomialDistBound h))).2, matrixEqOne_18]),
    fun s m => by simp [erImpl, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, differentiableAtGtIntegral (show _ ∈ G D ℝ (k + 3) from addMembership_2 (k := 2) h m)]⟩
theorem addIdentity_354 (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, mulEqZero_35 h h, smul_zero, add_zero]
def m₀ (D : Datum n) (y : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℂ := -I • comapIdentity y - (2 : ℂ)⁻¹ • ofRealIdentity_3 ℂ D.w
theorem comapIdentityIdentity_20 (y v : MatrixMvPolynomialCondition n ℝ) (s : MatrixMvPolynomialCondition n ℂ) : matrixMvPolynomial_3 D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (comapIdentity v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← matrixEqComapIdentity_5]
  exact congrArg (((1 + ad D.L ℂ s) * matrixInProof_12 (erImpl D v)) *ᵥ ·) (funext fun i => by simp [m₀, comapIdentity, ofRealIdentity_3, div_eq_inv_mul])
theorem comapIdentityIdentity_26 (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : matrixMvPolynomial_3 D y v s = m₀ D y + (I • ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity v + (2 : ℂ)⁻¹ • comapIdentity v) +
    ((I / 2) • ad D.L ℂ (comapIdentity v) *ᵥ ad D.L ℂ (comapIdentity y) *ᵥ comapIdentity v + s) := by
  obtain ⟨a, b, c⟩ := subgroupEquivEqComapIdentity h hvImpl hs
  rw [m₀, ← a, ← b, ← c, mulEqSubring]
theorem addIdentity_282 (h : SubRelCondition D y) (hs : s ∈ G D ℂ 2) : matrixMvPolynomial_3 D y 0 s = m₀ D y + s := by simp [comapIdentityIdentity_26 h (zero_mem _) hs, comapIdentityEqZero_3]
theorem addIdentity_529 (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ matrixMvPolynomial_3 D y v s = matrixMvPolynomial_3 D y v (s' + s) := by
  rw [comapIdentityIdentity_20, comapIdentityIdentity_20, mulVec_mulVec, add_mul, mul_add, mul_add, mulEqZero_35 hs' hs, addIdentity_2]
  congr 1; noncomm_ring
theorem comapIdentityIdentity_69 (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (comapIdentity v') *ᵥ matrixMvPolynomial_3 D y v s = matrixMvPolynomial_3 D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (comapIdentity v') *ᵥ comapIdentity v) := by
  have a := mvPolynomialDistBound (k := 0) h.1
  have b := mvPolynomialDistBound hvImpl
  have c := mvPolynomialDistBound hv'
  have j := (arithmeticEqMvPolynomial _ _ _).symm.trans (mulIdentity_77 (minAnalyticAt h) (comapIdentity y) (mulVecMulVecMulVecSmulMem_2 c b))
  rw [comapIdentityEqZero_2 h, mulVecDotProductEq (_ *ᵥ _)] at j
  rw [comapIdentityIdentity_26 h hvImpl hs, comapIdentityIdentity_26 h (add_mem hv' hvImpl) (add_mem hs (Submodule.smul_mem _ _ (mulVecMulVecMulVecSmulMem_2 c b))), show comapIdentity (v' + v) = comapIdentity v' + comapIdentity v from
    map_add (ofRealAmToLinearMap n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, toPIdentitySubgroupEquivEq c,
    mulVecDotProductEq (comapIdentity v') (comapIdentity y), valueEqZero_5, addIdentity_2, valueEqZero_94 c hs, valueEqZero_94 c (mulVecMulVecMulVecSmulMem_2 b (mulVecMulVecMulVecSmulMem a b)), valueEqZero_94 c (mulVecMulVecMulVecSmulMem_2 c (mulVecMulVecMulVecSmulMem a b)), valueEqZero_94 c (mulVecMulVecMulVecSmulMem_2 c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem matrixIdentity_742 (ha : MvPolynomialIsHomogeneousCondition D.L a) (w : a *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    matrixInProof_12 a *ᵥ matrixMvPolynomial_3 D y v s = matrixMvPolynomial_3 D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [comapIdentityIdentity_20, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (matrixInProof_12 a), mulVec_sub (matrixInProof_12 a),
    mulVec_smul (matrixInProof_12 a), (matrixIff_19.1 ha).colIdentity, ← comapIdentityIdentity_41, matrixEqComapIdentity, w, isCartanSubalgebraEqC f hs]
theorem lieInProof_4 (ha : MvPolynomialIsHomogeneousCondition D.L a) (w : a *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [iffSubmoduleMemIInf, ← mulVec_smul, ← iffSubmoduleMemIInf.1 m, W, ha.colIdentity, w]
theorem isUnitDetOfRightInverseNeZero (ha : MvPolynomialIsHomogeneousCondition D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ hermitianDomain D μ₀, matrixInProof_12 a *ᵥ μ ∈ hermitianDomain D μ₀)
    (m' : ∀ μ ∈ hermitianDomain D μ₀, matrixInProof_12 a' *ᵥ μ ∈ hermitianDomain D μ₀) : ArithmeticActionCondition_2 D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show matrixInProof_12 a *ᵥ _ = μ by rw [mulVec_mulVec, ← matrixIdentity_25, e, matrixEqOne_18, one_mulVec]⟩⟩
theorem matrixMembership_13 (h : ArithmeticActionCondition_2 D μ₀ a) (m : μ ∈ hermitianDomain D μ₀) : matrixInProof_12 a *ᵥ μ ∈ hermitianDomain D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem mulEqLie (h : ArithmeticActionCondition_2 D μ₀ a) : ArithmeticActionCondition_2 D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine isUnitDetOfRightInverseNeZero (MvPolynomialIsHomogeneousCondition.fderivIdentity h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => matrixMembership_13 h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change matrixInProof_12 _ *ᵥ matrixInProof_12 a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← matrixIdentity_25, e, matrixEqOne_18, one_mulVec]
theorem mulAssocMulNonsingInvCancelLeft (h : ArithmeticActionCondition_2 D μ₀ a) (h' : ArithmeticActionCondition_2 D μ₀ b) : ArithmeticActionCondition_2 D μ₀ (a * b) :=
  isUnitDetOfRightInverseNeZero (a' := b⁻¹ * a⁻¹) (MvPolynomialIsHomogeneousCondition.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [matrixIdentity_25, ← mulVec_mulVec]; exact matrixMembership_13 h (matrixMembership_13 h' q))
    fun μ q => by rw [matrixIdentity_25, ← mulVec_mulVec]; exact matrixMembership_13 (mulEqLie h') (matrixMembership_13 (mulEqLie h) q)
theorem mulOneOneMulVec : ArithmeticActionCondition_2 D μ₀ 1 :=
  isUnitDetOfRightInverseNeZero (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [matrixEqOne_18]) (by simp [matrixEqOne_18])
theorem expIdentity_210 (w : rangeFilter D) (ContainsSpecialLinearPtsCondition : Y ∈ G D ℝ 0) (hMap_4 : mapDomainEqDegree D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨expEqV (by rw [toPIdentitySubgroupEquivEq ContainsSpecialLinearPtsCondition]; simp), fun s m => expEqV (by rw [mulIdentity_77 w _ m, hMap_4]; simp)⟩
theorem expMembership_8 (ContainsSpecialLinearPtsCondition : Y ∈ G D ℝ 0) (hMap_4 : mapDomainEqDegree D ℝ Y = 0) (m : y ∈ affineHeightIdeal D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ affineHeightIdeal D y₀ := by
  rw [affineHeightIdeal, connectedComponentIn_eq m]
  refine (isPreconnected_range ((continuousGtExp (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := expIdentity_210 (minAnalyticAt (affineHeightIdeal.appIdentity_4 m)) ((G D ℝ 0).smul_mem t ContainsSpecialLinearPtsCondition) (by rw [mapDomainEqDegree, smul_dotProduct, ← mapDomainEqDegree, hMap_4, smul_zero])
  exact matrixMapSmulEq (L := D.L) t Y ▸ (matrixEqExp (rangeEqExp _) (expEqOne_2 _) this.1 this.2 (affineHeightIdeal.appIdentity_4 m)).1
theorem expIdentity_127 (h : SubRelCondition D y₀) (m : y ∈ affineHeightIdeal D y₀) : ∃ Y ∈ G D ℝ 0, mapDomainEqDegree D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := countableLeIntermediateField D
  obtain ⟨Z, -, -, e⟩ := (lieInProof_3 k L' _ (A.pts h)).2.2.2.2.2.1 _ (A.algebraMapIdentity_18 h m)
  obtain ⟨Y, ContainsSpecialLinearPtsCondition, hMap_4, rfl⟩ : ∃ Y ∈ G D ℝ 0, mapDomainEqDegree D ℝ Y = 0 ∧ mvPolynomialInProof_5 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.mvPolynomialMembership_19 Z) ((G D ℝ 0).smul_mem _ finsuppStrictBound),
    by rw [tailIdentity, matrixInProof_78 (minAnalyticAt h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.subringInProof_25, A.mvPolynomialEqU, smul_zero, sub_zero]⟩
  exact ⟨Y, ContainsSpecialLinearPtsCondition, hMap_4, (A.bijectiveGtSmoothCurve h).injOn m (expMembership_8 ContainsSpecialLinearPtsCondition hMap_4 (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.expIdentity_16 (A.mvPolynomialInProof_76 Y)]))⟩
section
variable (h : SubRelCondition D y₀) (hvImpl : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h hvImpl hs
theorem addMembership_8 (m : s ∈ G D ℂ 2) (q : μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (normLeExp h hvImpl hs).1 q
  exact (normLeExp h hvImpl hs).2 ⟨y, a, v, b, _, add_mem m c, addIdentity_529 c m⟩
theorem matrixAddMem_2 (m : v ∈ G D ℝ 1) : ArithmeticActionCondition_2 D (matrixMvPolynomial_3 D y₀ v₀ s₀) (erImpl D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀), matrixInProof_12 (erImpl D v) *ᵥ μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (normLeExp h hvImpl hs).1 q
    exact (normLeExp h hvImpl hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (mulVecMulVecMulVecSmulMem_2 (mvPolynomialDistBound m) (mvPolynomialDistBound b))),
      by rw [matrixEqComapIdentity_5, comapIdentityIdentity_69 (affineHeightIdeal.appIdentity_4 a) b c m]⟩
  exact isUnitDetOfRightInverseNeZero (mulIdentity_752 m).1 (mulIdentity_752 m).2.1 (mulIdentity_752 m).2.2 (this _ m) (this _ (neg_mem m))
theorem mulIdentityAddIdentity (m : t ∈ G D ℝ 2) : ArithmeticActionCondition_2 D (matrixMvPolynomial_3 D y₀ v₀ s₀) (erImpl D t) :=
  isUnitDetOfRightInverseNeZero (mulIdentity_752 m).1 (mulIdentity_752 m).2.1 (mulIdentity_752 m).2.2 (fun _ q => by rw [matrixEqComapIdentity_5, addIdentity_354 (mvPolynomialDistBound m)]; exact addMembership_8 h hvImpl hs (mvPolynomialDistBound m) q)
    fun _ q => by rw [matrixEqComapIdentity_5, addIdentity_354 (mvPolynomialDistBound (neg_mem m))]; exact addMembership_8 h hvImpl hs (mvPolynomialDistBound (neg_mem m)) q
theorem expInProof_86 (ContainsSpecialLinearPtsCondition : Y ∈ G D ℝ 0) (hMap_4 : mapDomainEqDegree D ℝ Y = 0) : ArithmeticActionCondition_2 D (matrixMvPolynomial_3 D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, mapDomainEqDegree D ℝ Y = 0 → ∀ μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀), matrixInProof_12 (exp (ad D.L ℝ Y)) *ᵥ μ ∈ hermitianDomain D (matrixMvPolynomial_3 D y₀ v₀ s₀) :=
    fun Y ContainsSpecialLinearPtsCondition hMap_4 μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (normLeExp h hvImpl hs).1 q
      have := expIdentity_210 (minAnalyticAt h) ContainsSpecialLinearPtsCondition hMap_4
      exact (normLeExp h hvImpl hs).2 ⟨_, expMembership_8 ContainsSpecialLinearPtsCondition hMap_4 a, _, lieInProof_4 (rangeEqExp _) this.1 b, s, c, matrixIdentity_742 (rangeEqExp _) this.1 this.2 c⟩
  exact isUnitDetOfRightInverseNeZero (rangeEqExp _) (expEqOne_2 _) (expIdentity_210 (minAnalyticAt h) ContainsSpecialLinearPtsCondition hMap_4).2 (this Y ContainsSpecialLinearPtsCondition hMap_4)
    (matrixMapNegEq (L := D.L) Y ▸ this _ (neg_mem ContainsSpecialLinearPtsCondition) (by rw [mapDomainEqDegree, neg_dotProduct, ← mapDomainEqDegree, hMap_4, neg_zero]))
end
theorem existsMatrixFinrank (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : matrixInProof_12 (erImpl D v) *ᵥ matrixMvPolynomial_3 D y 0 s = matrixMvPolynomial_3 D y v s := by
  rw [matrixEqComapIdentity_5, comapIdentityIdentity_69 h (zero_mem _) hs hvImpl]; simp [comapIdentityEqZero_3]
theorem inlLeExp (h : SubRelCondition D y) (hvImpl : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : matrixInProof_12 (erImpl D (-v)) *ᵥ matrixMvPolynomial_3 D y v s = matrixMvPolynomial_3 D y 0 s := by
  rw [← existsMatrixFinrank h hvImpl hs, mulVec_mulVec, ← matrixIdentity_25, mul_eq_one_comm.1 (mulIdentity_752 hvImpl).2.1, matrixEqOne_18, one_mulVec]
theorem matrixIdentity_606 (h₀ : μ₀ ∈ pts D) (q : μ ∈ hermitianDomain D μ₀) :
    ∃ a s, ArithmeticActionCondition_2 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (matrixInProof_12 a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, hvImpl, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (normLeExp h hvImpl hs).1 q
  obtain ⟨Y, ContainsSpecialLinearPtsCondition, hMap_4, rfl⟩ := expIdentity_127 h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := expIdentity_210 (minAnalyticAt h) ContainsSpecialLinearPtsCondition hMap_4
  refine ⟨_, s - s₀, mulAssocMulNonsingInvCancelLeft (matrixAddMem_2 h hvImpl hs b) (mulAssocMulNonsingInvCancelLeft (expInProof_86 h hvImpl hs ContainsSpecialLinearPtsCondition hMap_4) (matrixAddMem_2 h hvImpl hs (neg_mem (s := G D ℝ 1) hvImpl))), m, ?_⟩
  change _ = _ *ᵥ matrixMvPolynomial_3 D y₀ v₀ s₀
  rw [← mulVec_mulVec, addIdentity_529 hs m, sub_add_cancel, matrixIdentity_25, matrixIdentity_25, ← mulVec_mulVec, ← mulVec_mulVec, inlLeExp h hvImpl c,
    matrixIdentity_742 (rangeEqExp _) this.1 this.2 c, mulVec_zero, existsMatrixFinrank (affineHeightIdeal.appIdentity_4 a) b c]
end MixedShimura.S
