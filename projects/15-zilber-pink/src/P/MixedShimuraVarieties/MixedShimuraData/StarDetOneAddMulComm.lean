import P.MixedShimuraVarieties.MixedShimuraData.Forms
import P.MixedShimuraVarieties.MixedShimuraData.CenterInvariant

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SeparatingForms
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (eeImpl matrixInProof_12)
variable {n : ℕ} {D : Datum n} {J χ : MatrixMvPolynomialCondition n ℝ} {x y z s : MatrixMvPolynomialCondition n ℂ} {a b : FlipCondition n ℝ} {k : ℕ}

def comapIdentityMvPolynomial (D : Datum n) (J : MatrixMvPolynomialCondition n ℝ) : MatrixMvPolynomialCondition n ℂ := -I • comapIdentity J - (2 : ℂ)⁻¹ • ofRealIdentity_3 ℂ D.w
def transLeExpLeExpLe (D : Datum n) (J : MatrixMvPolynomialCondition n ℝ) (x : MatrixMvPolynomialCondition n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = -x
def mvPolynomialInProof_274 (D : Datum n) (J : MatrixMvPolynomialCondition n ℝ) (x : MatrixMvPolynomialCondition n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = 0
def rangeInProof_4 (D : Datum n) (χ : MatrixMvPolynomialCondition n ℝ) (x : MatrixMvPolynomialCondition n ℂ) : ℝ := (comapIdentity χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure valuationSubringArithmeticAction (D : Datum n) (a : FlipCondition n ℝ) : Prop where
  hm : MvPolynomialIsHomogeneousCondition D.L a
  fix : ∀ s ∈ G D ℂ 2, matrixInProof_12 a *ᵥ s = s
  w : subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w = ofRealIdentity_3 ℂ D.w
theorem addMembershipMatrixMem_2 {R : Type} [Field R] [CharZero R] {x y : MatrixMvPolynomialCondition n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using addMembership_2 h h'
theorem addMembershipMatrixMem (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := addMembership_2 (j := 1) (k := 1) h h'
theorem starEqMatrix_2 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : MatrixMvPolynomialCondition n ℂ) : star (matrixInProof_12 A *ᵥ x) = matrixInProof_12 A *ᵥ star x :=
  funext fun i => by simp [matrixInProof_12, mulVec, dotProduct]
theorem starIdentity_27 (x y : MatrixMvPolynomialCondition n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem starEqComapIdentity_3 (v : MatrixMvPolynomialCondition n ℝ) : star (comapIdentity v) = comapIdentity v := funext fun _ => conj_ofReal _
theorem starMembership_2 (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := generalLinearGroupMembership (starRingEnd ℂ) h
theorem matrixEqSubgroupEquiv : matrixInProof_12 (subgroupEquiv_4 D ℝ) = subgroupEquiv_4 D ℂ ∧ matrixInProof_12 (colIdentityMemValuationSubring D ℝ) = colIdentityMemValuationSubring D ℂ ∧ matrixInProof_12 (BinaryPolynomialImpl D ℝ) = BinaryPolynomialImpl D ℂ := ⟨subgroupEquivIdentity_5 ofRealHom, mapMatrixMapMulEq ofRealHom, binaryPolynomialIdentity ofRealHom⟩
theorem comapIdentityIdentity_30 : comapIdentity (ofRealIdentity_3 ℝ D.w) = ofRealIdentity_3 ℂ D.w := mapRatCastMatrixEq_2 ofRealHom _
theorem comapIdentityIdentity_18 (u v : MatrixMvPolynomialCondition n ℝ) : ad D.L ℂ (comapIdentity u) *ᵥ comapIdentity v = comapIdentity (ad D.L ℝ u *ᵥ v) := by rw [comapIdentityEqOfRealHom, comapIdentityEqOfReal]
theorem comapIdentityIdentity_15 (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = comapIdentity p + I • comapIdentity q := by
  have := iffSubmoduleMemIInf.1 h
  rw [← mapMatrixIdentity_15 ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -algebraMapIdentity_2] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -algebraMapIdentity_2] using congrArg im (congrFun this i), existsComapIdentityOfReal x⟩
theorem comapIdentityIdentity_64 (u : x ∈ G D ℂ k) : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = -I • ad D.L ℂ (comapIdentity J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [comapIdentityMvPolynomial, subIdentity, matrixMapSmulEq, matrixMapSmulEq, sub_mulVec, smul_mulVec, smul_mulVec, ← W, iffSubmoduleMemIInf.1 u, smul_smul]
theorem starEqSub_2 : star (comapIdentityMvPolynomial D J) = -ofRealIdentity_3 ℂ D.w - comapIdentityMvPolynomial D J := funext fun i => by simp [comapIdentityMvPolynomial, comapIdentity, ofRealIdentity_3]; ring
theorem transLeExpLeExpLe.mulEqDiagonal (u : transLeExpLeExpLe D J x) : mvPolynomialInProof_274 D J (star x) := ⟨starMembership_2 u.1, by
  have := congrArg star u.2
  rw [starIdentity_27, starEqSub_2, subIdentity, matrixMapNegEq, sub_mulVec, neg_mulVec, ← W, iffSubmoduleMemIInf.1 (starMembership_2 u.1), star_neg] at this
  simpa using this⟩
theorem mvPolynomialInProof_274.mulEqDiagonal (u : mvPolynomialInProof_274 D J x) : transLeExpLeExpLe D J (star x) := ⟨starMembership_2 u.1, by
  have := congrArg star u.2
  rw [starIdentity_27, starEqSub_2, subIdentity, matrixMapNegEq, sub_mulVec, neg_mulVec, ← W, iffSubmoduleMemIInf.1 (starMembership_2 u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem topEqAlg {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := arithmeticEqMvPolynomial (L := D.L) y x z
  rw [h _ (addMembershipMatrixMem u v), e, e', matrixMapSmulEq, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem rangeEqMul_19 (p q : MatrixMvPolynomialCondition n ℝ) : rangeInProof_4 D χ (comapIdentity p + I • comapIdentity q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (comapIdentity p + I • comapIdentity q) *ᵥ star (comapIdentity p + I • comapIdentity q) = (-2 * I) • comapIdentity (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, starEqComapIdentity_3, starEqComapIdentity_3, star_def, conj_I, addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, valueEqZero_5, valueEqZero_5, mulVecDotProductEq (comapIdentity q), comapIdentityIdentity_18]
    module
  rw [rangeInProof_4, this]; simp [comapIdentity, dotProduct, Finset.mul_sum, mul_left_comm]
theorem rangeIdentity_273 (x : MatrixMvPolynomialCondition n ℂ) : rangeInProof_4 D χ (star x) = -rangeInProof_4 D χ x := by rw [rangeInProof_4, star_star, mulVecDotProductEq, dotProduct_neg, neg_im, rangeInProof_4]
theorem rangeIdentity_118 (c : ℂ) (x : MatrixMvPolynomialCondition n ℂ) : rangeInProof_4 D χ (c • x) = ‖c‖ ^ 2 * rangeInProof_4 D χ x := by
  rw [rangeInProof_4, star_smul, matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, rangeInProof_4]
theorem transLeExpLeExpLe.existsCharZeroIsAlgClosed (P : addSubmonoidInProof D J χ) (u : transLeExpLeExpLe D J x) (v : 0 ≤ rangeInProof_4 D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := comapIdentityIdentity_15 u.1
  have e := u.2
  rw [comapIdentityIdentity_64 u.1, mulVec_add, mulVec_smul, comapIdentityIdentity_18, comapIdentityIdentity_18] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [comapIdentity] at this ⊢
    linarith
  rw [rangeEqMul_19, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [comapIdentity]
theorem transLeExpLeExpLe.le (P : addSubmonoidInProof D J χ) (u : transLeExpLeExpLe D J x) : rangeInProof_4 D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.existsCharZeroIsAlgClosed P v, rangeInProof_4]
theorem mvPolynomialInProof_274.oneLeFinrank (P : addSubmonoidInProof D J χ) (u : mvPolynomialInProof_274 D J x) : 0 ≤ rangeInProof_4 D χ x := by simpa [rangeIdentity_273] using u.mulEqDiagonal.le P
theorem valuationSubringArithmeticAction.colIdentity (A : valuationSubringArithmeticAction D a) (x y : MatrixMvPolynomialCondition n ℂ) : matrixInProof_12 a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (matrixInProof_12 a *ᵥ x) *ᵥ matrixInProof_12 a *ᵥ y := (ofRealHomInProof A.hm).colIdentity x y
theorem valuationSubringArithmeticAction.valuationBound_7 (A : valuationSubringArithmeticAction D a) (u : x ∈ G D ℂ 1) : subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ x = 0 := by
  have := congrArg (subgroupEquiv_4 D ℂ *ᵥ ·) (A.colIdentity (ofRealIdentity_3 ℂ D.w) x)
  simpa only [(singleIdentity_5 _ _).1, A.w, ← W.eq_1, iffSubmoduleMemIInf.1 u, iffSubmoduleMemIInf.1 (matrixEqZero_4 _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem valuationSubringArithmeticAction.valuationEqOne_3 (A : valuationSubringArithmeticAction D a) (y) (u : x ∈ G D ℂ 1) :
    colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ y) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ x := by
  rw [A.colIdentity, (singleIdentity_5 _ _).2.1, A.valuationBound_7 u, mulVec_zero, add_zero]
theorem valuationSubringArithmeticAction.relIndexIdentity (A : valuationSubringArithmeticAction D a) (u : x ∈ G D ℂ 1) : rangeInProof_4 D χ (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ x) = rangeInProof_4 D χ x := by
  have := congrArg (BinaryPolynomialImpl D ℂ *ᵥ ·) (A.colIdentity x (star x))
  simp only [A.fix _ (addMembershipMatrixMem u (starMembership_2 u)), (mulEqE (addMembershipMatrixMem u (starMembership_2 u))).2.2, (singleIdentity_5 (matrixInProof_12 a *ᵥ x) _).2.2, A.valuationBound_7 u, A.valuationBound_7 (starMembership_2 u), valueEqZero, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [rangeInProof_4, rangeInProof_4, this, ← matrixEqSubgroupEquiv.2.1, starEqMatrix_2, starEqMatrix_2]
theorem valuationSubringArithmeticAction.topInProof (A : valuationSubringArithmeticAction D a) (P : addSubmonoidInProof D J χ) (u : mvPolynomialInProof_274 D J x) (v : transLeExpLeExpLe D J (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.mulEqDiagonal.existsCharZeroIsAlgClosed P (by rw [rangeIdentity_273, ← A.relIndexIdentity u.1]; exact neg_nonneg.2 (v.le P)))
theorem valuationSubringArithmeticAction.subgroupEquivIdentity_3 (A : valuationSubringArithmeticAction D a) (x) : subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ subgroupEquiv_4 D ℂ *ᵥ x = subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ x := by
  conv_rhs => rw [← mulEqSubring (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.valuationBound_7 (matrixEqOne_4 x), A.fix _ (prodEqMul x), (mulEqE (prodEqMul x)).1, add_zero,
    add_zero]
variable (h : SubRelCondition D J)
include h
theorem subMemSubmoduleMem_2 : comapIdentityMvPolynomial D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (comapIdentityMembership h.1)) (Submodule.smul_mem _ _ finsuppStrictBound)
theorem mulIdentityMvPolynomialEq (u : s ∈ G D ℂ 2) : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ s = -s := by
  rw [comapIdentityIdentity_64 u, mulIdentity_77 (minAnalyticAt h) _ u, comapIdentityEqZero_2 h]; simp
theorem mvPolynomialInProof_469 (u : x ∈ G D ℂ 1) : transLeExpLeExpLe D J (ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x) ∧ mvPolynomialInProof_274 D J (x + ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (comapIdentity J) *ᵥ ad D.L ℂ (comapIdentity J) *ᵥ comapIdentity v = -(4 : ℂ)⁻¹ • comapIdentity v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [comapIdentityIdentity_18, comapIdentityIdentity_18, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [comapIdentity]
  have e' : ad D.L ℂ (comapIdentity J) *ᵥ ad D.L ℂ (comapIdentity J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, q1Impl, rfl⟩ := comapIdentityIdentity_15 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q q1Impl]; module
  have : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = -(ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x) := by
    rw [comapIdentityIdentity_64 (addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) u), comapIdentityIdentity_64 u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) u, this⟩, add_mem u (addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem comapIdentityPowThreeEq (u : x ∈ G D ℂ 0) : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (comapIdentity J) *ᵥ ad D.L ℂ (comapIdentity J) *ᵥ ad D.L ℂ (comapIdentity J) *ᵥ comapIdentity v = -(ad D.L ℂ (comapIdentity J) *ᵥ comapIdentity v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [comapIdentityIdentity_18, comapIdentityIdentity_18, comapIdentityIdentity_18, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (comapIdentity J) *ᵥ ad D.L ℂ (comapIdentity J) *ᵥ ad D.L ℂ (comapIdentity J) *ᵥ x = -(ad D.L ℂ (comapIdentity J) *ᵥ x) := by
    obtain ⟨p, p1, q, q1Impl, rfl⟩ := comapIdentityIdentity_15 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q q1Impl]; module
  rw [comapIdentityIdentity_64 (addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) (addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) u)), comapIdentityIdentity_64 (addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) u), comapIdentityIdentity_64 u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (comapIdentity J) *ᵥ x)
theorem endInProof_4 (x : MatrixMvPolynomialCondition n ℂ) : subgroupEquiv_4 D ℂ *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ subgroupEquiv_4 D ℂ *ᵥ x ∧
    colIdentityMemValuationSubring D ℂ *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ x ∧
    BinaryPolynomialImpl D ℂ *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ BinaryPolynomialImpl D ℂ *ᵥ x := by
  simpa only [subgroupEquivEqBinaryPolynomial_2 (subMemSubmoduleMem_2 h), valueEqZero, zero_mulVec, add_zero] using singleIdentity_5 (D := D) (comapIdentityMvPolynomial D J) x
theorem valueEqZero_573 (u : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, matrixMapNegEq, neg_mulVec, mulIdentity_77 (minAnalyticAt h) _ v, valueEqZero_154, mul_zero, zero_smul, neg_zero]
theorem algebraicIndependentIdentity (A : valuationSubringArithmeticAction D a) (B : valuationSubringArithmeticAction D b) (e : a * b = 1) {η : MatrixMvPolynomialCondition n ℂ} (t : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ η = -η)
    (f : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ matrixInProof_12 b *ᵥ (comapIdentityMvPolynomial D J + η) = ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ matrixInProof_12 b *ᵥ (comapIdentityMvPolynomial D J + η)) :
    transLeExpLeExpLe D J (colIdentityMemValuationSubring D ℂ *ᵥ η) ∧ (∀ χ, addSubmonoidInProof D J χ → -rangeInProof_4 D χ (colIdentityMemValuationSubring D ℂ *ᵥ η) ≤ 4 * (comapIdentity χ ⬝ᵥ BinaryPolynomialImpl D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ comapIdentityMvPolynomial D J) *ᵥ (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w + colIdentityMemValuationSubring D ℂ *ᵥ η) = 0 := by
  have P : addSubmonoidInProof D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have differentiableOnIdentity : ∀ x, matrixInProof_12 a *ᵥ matrixInProof_12 b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← matrixIdentity_185, e, matrixEqOne_18, one_mulVec]
  have t0 : ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ subgroupEquiv_4 D ℂ *ᵥ η = -(subgroupEquiv_4 D ℂ *ᵥ η) := by rw [← (endInProof_4 h η).1, t, mulVec_neg]
  have t1 : transLeExpLeExpLe D J (colIdentityMemValuationSubring D ℂ *ᵥ η) := ⟨matrixEqOne_4 η, by rw [← (endInProof_4 h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : subgroupEquiv_4 D ℂ *ᵥ (comapIdentityMvPolynomial D J + η) = comapIdentityMvPolynomial D J + subgroupEquiv_4 D ℂ *ᵥ η ∧ colIdentityMemValuationSubring D ℂ *ᵥ (comapIdentityMvPolynomial D J + η) = colIdentityMemValuationSubring D ℂ *ᵥ η ∧
    BinaryPolynomialImpl D ℂ *ᵥ (comapIdentityMvPolynomial D J + η) = BinaryPolynomialImpl D ℂ *ᵥ η := by simp only [mulVec_add, subgroupEquivEqBinaryPolynomial_2 (subMemSubmoduleMem_2 h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (comapIdentityMvPolynomial D J + η) *ᵥ s = -s ∧ ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ (comapIdentityMvPolynomial D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, addIdentity_2, addIdentity_2, add_mulVec, add_mulVec, mulIdentityMvPolynomialEq h u, valueEqZero_573 h t u, valueEqZero_573 h t0 u, add_zero, and_self]
  have y1Impl : ∀ x ∈ G D ℂ 1, transLeExpLeExpLe D J (ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ (comapIdentityMvPolynomial D J + η)) *ᵥ x) := fun x u => ⟨addMembershipMatrixMem_2 (matrixEqZero_4 _) u, by
    have j : ∀ x, ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ η) *ᵥ ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ x := fun x => by rw [arithmeticEqMvPolynomial, t0, matrixMapNegEq, neg_mulVec]
    have r := (mvPolynomialInProof_469 h (addMembershipMatrixMem_2 (matrixEqZero_4 η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (mvPolynomialInProof_469 h u).1.2, mulVec_neg] at r
    rw [c0, addIdentity_2, add_mulVec, mulVec_add, j, (mvPolynomialInProof_469 h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize comapIdentityMvPolynomial D J + η = y at f c0 c1 c2 y2 y1Impl
  have z2Impl : BinaryPolynomialImpl D ℂ *ᵥ matrixInProof_12 b *ᵥ y = 0 := by
    have := congrArg (BinaryPolynomialImpl D ℂ *ᵥ ·) f
    simp only [(endInProof_4 h _).2.2, mulIdentityMvPolynomialEq h (prodEqMul _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have z1Impl : mvPolynomialInProof_274 D J (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ y) := ⟨matrixEqOne_4 _, by
    have := congrArg (colIdentityMemValuationSubring D ℂ *ᵥ ·) f
    simp only [(endInProof_4 h _).2.1, (mvPolynomialInProof_469 h (matrixEqOne_4 _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.colIdentity (ofRealIdentity_3 ℂ D.w) (matrixInProof_12 b *ᵥ y)
  rw [differentiableOnIdentity, ← mulEqSubring (D := D) (matrixInProof_12 b *ᵥ y), z2Impl, add_zero, ← W, mulVec_add, iffSubmoduleMemIInf.1 (matrixEqZero_4 _), iffSubmoduleMemIInf.1 (matrixEqOne_4 _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have k1Impl := congrArg (colIdentityMemValuationSubring D ℂ *ᵥ ·) k
  have k2Impl := congrArg (BinaryPolynomialImpl D ℂ *ᵥ ·) k
  simp only [(singleIdentity_5 (matrixInProof_12 a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, iffSubmoduleMemIInf.1 (matrixEqOne_4 _), iffSubmoduleMemIInf.1 (prodEqMul _), Nat.cast_one, one_smul,
    mulVecDotProductEq _ (subgroupEquiv_4 D ℂ *ᵥ y), (y2 _ (prodEqMul _)).2, neg_neg] at k1Impl k2Impl
  have hTopIdentity_15 := A.topInProof P z1Impl (k1Impl ▸ ⟨add_mem (matrixEqOne_4 _) (neg_mem (y1Impl _ (matrixEqOne_4 _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (y1Impl _ (matrixEqOne_4 _)).2, neg_add]⟩)
  have z0 : subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 b *ᵥ y = matrixInProof_12 b *ᵥ y := by simpa only [z2Impl, hTopIdentity_15, add_zero] using mulEqSubring (D := D) (matrixInProof_12 b *ᵥ y)
  rw [hTopIdentity_15, mulVec_zero, mulVec_zero] at k1Impl k2Impl
  have tt : ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ η) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ η = 0 := by
    have r := (y1Impl _ t1.1).2
    rw [c0, addIdentity_2, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, arithmeticEqMvPolynomial, t0, t1.2, matrixMapNegEq, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (matrixEqOne_4 (D := D) (matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w)) (matrixEqOne_4 η)
  have u0 : ad D.L ℂ (subgroupEquiv_4 D ℂ *ᵥ y) *ᵥ (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w + colIdentityMemValuationSubring D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 k1Impl.symm, c0, addIdentity_2, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have hvImpl : ∀ χ, rangeInProof_4 D χ (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w + colIdentityMemValuationSubring D ℂ *ᵥ η) - rangeInProof_4 D χ (colIdentityMemValuationSubring D ℂ *ᵥ η) = 4 * (comapIdentity χ ⬝ᵥ BinaryPolynomialImpl D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : FlipCondition n ℝ, matrixInProof_12 M *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w = comapIdentity (M *ᵥ a *ᵥ ofRealIdentity_3 ℝ D.w) := fun M => by rw [comapIdentityEqOfReal, comapIdentityEqOfReal, comapIdentityIdentity_30]; rfl
    obtain ⟨p, -, q, -, o⟩ := comapIdentityIdentity_15 (matrixEqOne_4 (D := D) η)
    have k3 := congrArg (fun v => (comapIdentity χ ⬝ᵥ v).im) k2Impl
    generalize BinaryPolynomialImpl D ℂ *ᵥ η = ζ at k3 ⊢
    rw [o, ← matrixEqSubgroupEquiv.2.1, r] at k3 ⊢
    rw [← add_assoc, show comapIdentity _ + comapIdentity _ = comapIdentity (_ + _) from funext fun _ => (ofReal_add _ _).symm, rangeEqMul_19, rangeEqMul_19, addIdentity_2, add_mulVec, dotProduct_add]
    simp only [← matrixEqSubgroupEquiv.2.2, r, mulVec_add, mulVec_smul, comapIdentityIdentity_18, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, comapIdentity χ ⬝ᵥ comapIdentity v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [comapIdentity, dotProduct]] at k3
    simp [-mulVec_mulVec] at k3
    linarith
  generalize colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 a *ᵥ ofRealIdentity_3 ℂ D.w + colIdentityMemValuationSubring D ℂ *ᵥ η = u at U u0 hvImpl
  have g0Impl : matrixInProof_12 b *ᵥ y ∈ G D ℂ 0 := z0 ▸ matrixEqZero_4 _
  have mvPolynomialIff : ∀ x, mvPolynomialInProof_274 D J x → ad D.L ℂ (matrixInProof_12 b *ᵥ y) *ᵥ x = 0 := fun x v => A.topInProof P ⟨addMembershipMatrixMem_2 g0Impl v.1, by
    have r := (mvPolynomialInProof_469 h (addMembershipMatrixMem_2 g0Impl v.1)).1.2
    rw [arithmeticEqMvPolynomial _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [arithmeticEqMvPolynomial, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.valuationEqOne_3 _ v.1, differentiableOnIdentity]; exact y1Impl _ (matrixEqOne_4 _))
  have isUnitDet_3 : ad D.L ℂ (matrixInProof_12 b *ᵥ y) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ u = 0 := by rw [← z0, ← B.subgroupEquivIdentity_3, ← B.valuationEqOne_3 _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨q1Impl, q2Impl⟩ := mvPolynomialInProof_469 h (matrixEqOne_4 (D := D) (matrixInProof_12 b *ᵥ u))
  have up : mvPolynomialInProof_274 D J (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ u) := ⟨matrixEqOne_4 _, q1Impl.existsCharZeroIsAlgClosed P (by
    have := mvPolynomialIff _ q2Impl
    rw [mulVec_add, isUnitDet_3, zero_add] at this
    rw [rangeInProof_4, topEqAlg (y := matrixInProof_12 b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.colIdentity, (y2 s v).1, mulVec_neg]) q1Impl.1 q1Impl.mulEqDiagonal.1
      (by rw [this, zero_smul]) (by rw [mvPolynomialIff _ q1Impl.mulEqDiagonal, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [hvImpl χ, up.oneLeFinrank v, B.relIndexIdentity (χ := χ) U], ?_⟩
  have := A.valuationEqOne_3 (comapIdentityMvPolynomial D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ u + _ = _ by
    simpa only [B.valuationBound_7 U, zero_add] using mulEqSubring (D := D) (matrixInProof_12 b *ᵥ u)), mulVec_sub, differentiableOnIdentity, A.fix _ (prodEqMul _), mulVec_sub, (subgroupEquivEqBinaryPolynomial U).2.1,
    (mulEqE (prodEqMul _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem detBound_5 {X : FlipCondition n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def matrixEqZero_15 (D : Datum n) (J : MatrixMvPolynomialCondition n ℝ) : FlipCondition n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (comapIdentityMvPolynomial D J) - 1) * ad D.L ℂ (comapIdentityMvPolynomial D J) * subgroupEquiv_4 D ℂ
def q1Impl (D : Datum n) (J : MatrixMvPolynomialCondition n ℝ) : FlipCondition n ℂ := -(ad D.L ℂ (comapIdentityMvPolynomial D J) * colIdentityMemValuationSubring D ℂ)
theorem matrixEqOne_11 (B : valuationSubringArithmeticAction D b) : 1 ≤ ‖(1 + q1Impl D J * (matrixInProof_12 b - 1)).det‖ := detBound_5 fun c x x0 e => by
  have P : addSubmonoidInProof D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have smImpl : ∀ (c : ℂ) x, transLeExpLeExpLe D J x → transLeExpLeExpLe D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, q1Impl, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : transLeExpLeExpLe D J x := by
    have := smImpl (1 - c)⁻¹ _ (mvPolynomialInProof_469 h (matrixEqOne_4 ((matrixInProof_12 b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (subgroupEquivEqBinaryPolynomial u.1).2.1, mulVec_sub, u.2] at e
  have v := (mvPolynomialInProof_469 h (matrixEqOne_4 (matrixInProof_12 b *ᵥ x))).2
  have k := B.relIndexIdentity (χ := h.2.2.1.choose) u.1
  rw [show colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ x = (colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ x + ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ colIdentityMemValuationSubring D ℂ *ᵥ matrixInProof_12 b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := smImpl c x u
  generalize _ + ad D.L ℂ (comapIdentityMvPolynomial D J) *ᵥ _ = z at v k
  rw [rangeInProof_4, star_add, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, topEqAlg (c := 0) (fun _ => mulIdentityMvPolynomialEq h) v.1 u'.mulEqDiagonal.1 (by rw [v.2, zero_smul])
    (by rw [u'.mulEqDiagonal.2, zero_smul]) (by simp), topEqAlg (c := -1) (fun _ => mulIdentityMvPolynomialEq h) u'.1 v.mulEqDiagonal.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.mulEqDiagonal.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← rangeInProof_4, ← rangeInProof_4, rangeIdentity_118] at k
  have := v.oneLeFinrank P
  have := lt_of_not_ge (mt (u.existsCharZeroIsAlgClosed P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem binaryPolynomialEqMatrix (B : valuationSubringArithmeticAction D b) : (1 + (matrixEqZero_15 D J + q1Impl D J + BinaryPolynomialImpl D ℂ) * (matrixInProof_12 b - 1)).det = (1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det * (1 + q1Impl D J * (matrixInProof_12 b - 1)).det := by
  have z1Impl : matrixEqZero_15 D J * (matrixInProof_12 b - 1) * q1Impl D J = 0 := aEqB_2 fun v => by
    have u := neg_mem (addMembershipMatrixMem_2 (subMemSubmoduleMem_2 h) (matrixEqOne_4 v))
    simp only [matrixEqZero_15, q1Impl, ← mulVec_mulVec, neg_mulVec, sub_mulVec (matrixInProof_12 b), one_mulVec, mulVec_sub (subgroupEquiv_4 D ℂ), B.valuationBound_7 u, (subgroupEquivEqBinaryPolynomial u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have z2Impl : (matrixInProof_12 b - 1) * BinaryPolynomialImpl D ℂ = 0 := aEqB_2 fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (prodEqMul v), one_mulVec, sub_self, zero_mulVec]
  generalize matrixInProof_12 b - 1 = c at z1Impl z2Impl
  rw [show 1 + (matrixEqZero_15 D J + q1Impl D J + BinaryPolynomialImpl D ℂ) * c = (1 + matrixEqZero_15 D J * c) * (1 + q1Impl D J * c) * (1 + BinaryPolynomialImpl D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(z1Impl * c * (1 + BinaryPolynomialImpl D ℂ * c)) - (matrixEqZero_15 D J + q1Impl D J) * z2Impl * c, det_mul, det_mul,
    det_one_add_mul_comm (BinaryPolynomialImpl D ℂ), z2Impl, add_zero, det_one, mul_one]
theorem matrixNeZero_6 (cone : AutomorphicForms.BasisAevalIdentityCondition) : ∃ C : ℝ, ∀ a b J', valuationSubringArithmeticAction D a → valuationSubringArithmeticAction D b → a * b = 1 → J' ∈ affineHeightIdeal D J → subgroupEquiv_4 D ℂ *ᵥ matrixInProof_12 a *ᵥ comapIdentityMvPolynomial D J = comapIdentityMvPolynomial D J' →
    1 ≤ ‖(1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := countableLeIntermediateField D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.pts h⟩
  obtain ⟨K, -, k⟩ := ((mvPolynomialInProof_5 ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | mvPolynomialInProof_5 ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (isKillingDistinct D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.zeroLocusGt h d0 q (d1 _ ⟨finsuppStrictBound, A.subringInProof_25⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖mvPolynomialInProof_5 ℝ α *ᵥ J‖), fun a b J' PrimeValuationSubringCondition Ab e p f => ?_⟩
  have differentiableOnIdentity : mvPolynomialInProof_5 ℂ α * mvPolynomialInProof_5 ℂ β = 1 := by rw [← mvPolynomialIdentity_15, A.inv, mvPolynomialEqOne]
  have mvPolynomialInProof : ∀ v, subgroupEquiv_4 D ℂ * ad D.L ℂ (mvPolynomialInProof_5 ℂ β *ᵥ mvPolynomialInProof_5 ℂ α *ᵥ v - v) = 0 := fun v => A.yEqToCols.1 (by rw [mulVec_sub, A.mvPolynomialEqU, sub_self])
  have t : ∀ a b, valuationSubringArithmeticAction D a → a * b = 1 → mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β * mvPolynomialInProof_5 ℂ α = mvPolynomialInProof_5 ℂ α * matrixInProof_12 a := fun a b u e => aEqB_2 fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.yEqToCols, (ofRealHomInProof u.hm).singleIdentity_3 (g' := matrixInProof_12 b) (by rw [← matrixIdentity_185, e, matrixEqOne_18])]
    refine aEqB_2 fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.subgroupEquivIdentity_3, mulVec_mulVec _ (subgroupEquiv_4 D ℂ) (ad D.L ℂ _), mvPolynomialInProof, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b PrimeValuationSubringCondition e
  have st : (mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β).map star = mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β := by ext; simp [mul_apply, mvPolynomialInProof_5, matrixInProof_12]
  have lieLeNorm : mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β * (mvPolynomialInProof_5 ℂ α * matrixInProof_12 b * mvPolynomialInProof_5 ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (matrixInProof_12 a), ← matrixIdentity_185, e, matrixEqOne_18, Matrix.mul_one, differentiableOnIdentity]
  have am : ∀ J, mvPolynomialInProof_5 ℂ α *ᵥ comapIdentityMvPolynomial D J = -I • comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J) := fun J => by
    rw [comapIdentityMvPolynomial, mulVec_sub, mulVec_smul, mulVec_smul, A.subringInProof_25, smul_zero, sub_zero, comapIdentityEqOfReal, ← mapMatrixEqMvPolynomial ofRealHom]; rfl
  have d1 : (1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det = (1 + (mvPolynomialInProof_5 ℂ α * matrixInProof_12 b * mvPolynomialInProof_5 ℂ β - 1) * Dt.pm ⟨m, L', _, A.pts h⟩ (mvPolynomialInProof_5 ℝ α *ᵥ J)).det := by
    have e1 : matrixEqZero_15 D J = matrixEqZero_15 D J * mvPolynomialInProof_5 ℂ β * mvPolynomialInProof_5 ℂ α := aEqB_2 fun v => by
      have := congrArg (· *ᵥ comapIdentityMvPolynomial D J) (mvPolynomialInProof v)
      simp only [← mulVec_mulVec, mulVecDotProductEq _ (comapIdentityMvPolynomial D J), mulVec_neg, (endInProof_4 h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [matrixEqZero_15, ← mulVec_mulVec, this]
    have e2 : mvPolynomialInProof_5 ℂ α * matrixEqZero_15 D J = Dt.pm ⟨m, L', _, A.pts h⟩ (mvPolynomialInProof_5 ℝ α *ᵥ J) * mvPolynomialInProof_5 ℂ α := aEqB_2 fun v => by
      simp only [matrixEqZero_15, Dt.pm, Dt.ofRealIdentity_2, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.mvPolynomialIdentity_40, am, matrixMapSmulEq]
      rw [mulVec_mulVec v, A.mvPolynomialIdentity_75]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J)) *ᵥ ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J)) *ᵥ mvPolynomialInProof_5 ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize mvPolynomialInProof_5 ℂ α * matrixInProof_12 b * mvPolynomialInProof_5 ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (mvPolynomialInProof_5 ℂ α), e2, Matrix.mul_assoc _ (mvPolynomialInProof_5 ℂ α), differentiableOnIdentity, Matrix.mul_one, sub_mul, one_mul]
  have ay : (mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β) *ᵥ comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J) = comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (subgroupEquiv_4 D ℂ), A.mvPolynomialIdentity_75, mulVec_mulVec])
  have hm : MvPolynomialIsHomogeneousCondition L' (mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β) := fun u => aEqB_2 fun v => by
    rw [← mulVec_mulVec, ← A.mvPolynomialEqU u, ← A.mvPolynomialEqU v, ← A.mvPolynomialIdentity_40, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β) (mvPolynomialInProof_5 ℂ α), t1]
    simp only [← mulVec_mulVec, PrimeValuationSubringCondition.colIdentity, A.mvPolynomialIdentity_40]
  generalize mvPolynomialInProof_5 ℂ α * matrixInProof_12 a * mvPolynomialInProof_5 ℂ β = a' at st lieLeNorm ay hm
  generalize mvPolynomialInProof_5 ℂ α * matrixInProof_12 b * mvPolynomialInProof_5 ℂ β = b' at lieLeNorm d1
  have y0Impl := A.algebraMapIdentity_18 h (mem_connectedComponentIn h)
  have y1Impl := A.algebraMapIdentity_18 h p
  have u := isUnit_det_of_right_inverse lieLeNorm
  have g := (c1 a' ⟨u, hm⟩ _ y0Impl _ ⟨y1Impl, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, continuousLinearMapInProof, -⟩ := c2 _ y1Impl
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (affineHeightIdeal.appIdentity_4 p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.prodEqZero h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖mvPolynomialInProof_5 ℝ α *ᵥ J' - mvPolynomialInProof_5 ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (mvPolynomialInProof_5 ℝ α) J' J))
  have isUnitComap : ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J)) * (ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J)) * ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J))) = -ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.pts h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [comapIdentityEqOfRealHom]; exact this
  clear c1 c2 k
  have detBound := detNeZero (R := ℂ) (A.pts h)
  have isNonarchimedeanFactorial := mulIdentity_13 (L := L') (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J))
  have cardFactorial : isKillingDistinct L' ℂ * b' = a'ᵀ * isKillingDistinct L' ℂ := by rw [← mul_one (a'ᵀ * _), ← lieLeNorm, ← mul_assoc, hm.isKillingDistinct lieLeNorm]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [AutomorphicForms.kroneckerMapEqTrace, Dt.castGt, Dt.co, Dt.e2, Dt.pm, Dt.natDegreeNeEval_2, Dt.ofRealIdentity_2, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, valueEqZero_5, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, valueEqZero, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (comapIdentity (mvPolynomialInProof_5 ℝ α *ᵥ J)) = Y at g d1 isUnitComap isNonarchimedeanFactorial
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, isUnitComap, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have mvPolynomialIff : isKillingDistinct L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * isKillingDistinct L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, isNonarchimedeanFactorial, mul_neg, ← mul_assoc Yᵀ (isKillingDistinct L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp mvPolynomialIff
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 mvPolynomialIff
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ detBound (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) cardFactorial * pm + (a'ᵀ - 1) * mvPolynomialIff))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det
  generalize ‖(1 + matrixEqZero_15 D J * (matrixInProof_12 b - 1)).det‖ = δ at g δ0
  have naturalInProof_38 : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖mvPolynomialInProof_5 ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right continuousLinearMapInProof (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (mvPolynomialInProof_5 ℝ α *ᵥ J)) naturalInProof_38))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) naturalInProof_38, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end MixedShimura.SeparatingForms
