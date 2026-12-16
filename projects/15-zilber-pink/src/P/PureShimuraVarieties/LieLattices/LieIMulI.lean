import P.PureShimuraVarieties.LieLattices.LieSubalgebraLieAlgebra
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.MatrixMulTraceMulCycle
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.OneFinThreeSumUnivThree

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyFramework.AlgImpl
open Matrix Complex SymplecticEmbeddingZilberPink.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma w1Impl (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma w2Impl (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := w1Impl hs h3 hw (W x)
  have b := congrArg W (w1Impl hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma submoduleExpSym (x : V) : W (W (W x)) = 0 := by
  have a := w2Impl hs h3 hw (W x)
  have b := congrArg W (w2Impl hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma submoduleInProof_20 {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := w1Impl hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma finsuppStrictBound {x : V} (h : E x = s • x) : W x = 0 := by
  have a := submoduleInProof_20 hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma k1Impl {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, w1Impl hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [submoduleInProof_20 hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma k2Impl {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [submoduleInProof_20 hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [finsuppStrictBound hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma normLeSingle {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have e3Impl : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, e3Impl] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : LieLattice n}
def reLmCompLeft (n : ℕ) : MatrixMvPolynomialCondition n ℂ →ₗ[ℝ] MatrixMvPolynomialCondition n ℝ := reLm.compLeft (Fin n)
def sublatticeSub_3 (n : ℕ) : MatrixMvPolynomialCondition n ℂ →ₗ[ℝ] MatrixMvPolynomialCondition n ℝ := imLm.compLeft (Fin n)
def ofRealAmToLinearMap (n : ℕ) : MatrixMvPolynomialCondition n ℝ →ₗ[ℝ] MatrixMvPolynomialCondition n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma comapIdentityIdentity_25 (x : MatrixMvPolynomialCondition n ℝ) : comapIdentity x = ofRealAmToLinearMap n x := rfl
lemma xEqComapIdentity (ξ : MatrixMvPolynomialCondition n ℂ) : ξ = comapIdentity (reLmCompLeft n ξ) + I • comapIdentity (sublatticeSub_3 n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma comapIdentityEqA (a b : MatrixMvPolynomialCondition n ℝ) : reLmCompLeft n (comapIdentity a + I • comapIdentity b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma sublatticeSubEqB (a b : MatrixMvPolynomialCondition n ℝ) : sublatticeSub_3 n (comapIdentity a + I • comapIdentity b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma comapIdentityEqOfRealHom_2 (y : MatrixMvPolynomialCondition n ℝ) : ad L ℂ (comapIdentity y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, comapIdentity, Matrix.sum_apply]
lemma comapIdentityIdentity_10 (y x : MatrixMvPolynomialCondition n ℝ) : ad L ℂ (comapIdentity y) *ᵥ comapIdentity x = comapIdentity (ad L ℝ y *ᵥ x) := by
  rw [comapIdentityEqOfRealHom_2]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma expIdentity {y : MatrixMvPolynomialCondition n ℝ} (h : y ∈ pts L) (x : MatrixMvPolynomialCondition n ℂ) :
    ad L ℂ (comapIdentity y) *ᵥ ad L ℂ (comapIdentity y) *ᵥ ad L ℂ (comapIdentity y) *ᵥ x = -(ad L ℂ (comapIdentity y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', comapIdentityEqOfRealHom_2, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : MatrixMvPolynomialCondition n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : MatrixMvPolynomialCondition n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (mulIdentity_3 (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [matrixIdentity_13, map_smul, smul_mulVec, ← matrixIdentity_13] at this
  rw [this, add_sub_cancel]
lemma idealIffPow {J b : MatrixMvPolynomialCondition n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma comapIdentityEqLie {J b : MatrixMvPolynomialCondition n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (comapIdentity J) *ᵥ Lie.xiImpl L J b = -I • Lie.xiImpl L J b := by
  rw [Lie.xiImpl, Lie.colIdentity, mulVec_add, mulVec_smul, comapIdentityIdentity_10, comapIdentityIdentity_10, idealIffPow.1 h, comapIdentityIdentity_25 (-b), map_neg, ← comapIdentityIdentity_25]
  linear_combination (norm := module) I_mul_I • comapIdentity (ad L ℝ J *ᵥ b)
lemma lieIdentity_3 {J : MatrixMvPolynomialCondition n ℝ} {ξ : MatrixMvPolynomialCondition n ℂ} (h : ad L ℂ (comapIdentity J) *ᵥ ξ = -I • ξ) :
    reLmCompLeft n ξ ∈ Lie.pp L J ∧ Lie.xiImpl L J (reLmCompLeft n ξ) = ξ := by
  have e : comapIdentity (ad L ℝ J *ᵥ reLmCompLeft n ξ) + I • comapIdentity (ad L ℝ J *ᵥ sublatticeSub_3 n ξ) = comapIdentity (sublatticeSub_3 n ξ) + I • comapIdentity (-reLmCompLeft n ξ) := by
    rw [← comapIdentityIdentity_10, ← comapIdentityIdentity_10, ← mulVec_smul, ← mulVec_add, ← xEqComapIdentity, h, comapIdentityIdentity_25 (-_), map_neg, ← comapIdentityIdentity_25]
    conv_lhs => rw [xEqComapIdentity ξ]
    linear_combination (norm := module) -(I_mul_I • comapIdentity (sublatticeSub_3 n ξ))
  have a := congrArg (reLmCompLeft n) e
  have b := congrArg (sublatticeSub_3 n) e
  rw [comapIdentityEqA, comapIdentityEqA] at a
  rw [sublatticeSubEqB, sublatticeSubEqB] at b
  exact ⟨idealIffPow.2 (by rw [a, b]), by rw [Lie.xiImpl, Lie.colIdentity, a, ← xEqComapIdentity]⟩
lemma powIdentity_189 {J b : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  normLeSingle hJImpl.1 (by rw [← mulIdentity_3, ← mulIdentity_3, idealIffPow.1 h, matrixIdentity_13, map_neg, ← matrixIdentity_13])
lemma sym {J b : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.matrixInProof_17 L J = Lie.matrixInProof_17 L J * ad L ℝ b := by
  rw [Lie.matrixInProof_17, mul_neg, neg_mul, mul_assoc, powIdentity_189 hJImpl h, ← mul_assoc, eq_neg_of_add_eq_zero_left (addEqZero b), neg_mul, mul_neg,
    mul_assoc]
lemma mvPolynomialIdentity {J b : MatrixMvPolynomialCondition n ℝ} (h : b ∈ Lie.tailGt L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : Dt}
lemma yMemPts_2 {y : MatrixMvPolynomialCondition D.n ℝ} (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
lemma memConnectedComponentInMemMem : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma canonicalHeightsMulNonneg {M : ℕ} {γ : memPts D.n} (h : γ ∈ D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ :=
  (Subgroup.closure_le (SymplecticEmbeddingZilberPink.matrixInProof_7.submoduleMembership_2 D.L D.y₀)).2 (fun _ h => h.1) h
lemma arithmeticActionMembership {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma ofRealIdentity_9 (y : MatrixMvPolynomialCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.ofRealIdentity_2 y *ᵥ x - D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ x) := by
  rw [Dt.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma addIdentity_116 (y : MatrixMvPolynomialCondition D.n ℝ) (x : MatrixMvPolynomialCondition D.n ℂ) : D.natDegreeNeEval_2 y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.ofRealIdentity_2 y *ᵥ x + D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ x)) := by
  rw [Dt.natDegreeNeEval_2, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : MatrixMvPolynomialCondition D.n ℝ}
lemma mulVecSmulMulVecSubEq (h : y ∈ pts D.L) (x : MatrixMvPolynomialCondition D.n ℂ) : D.ofRealIdentity_2 y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [ofRealIdentity_9, mulVec_smul, mulVec_sub, mulVec_smul, show D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ x = -(D.ofRealIdentity_2 y *ᵥ x) from expIdentity h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.ofRealIdentity_2 y *ᵥ x
lemma addIdentityMulVecNegEq (h : y ∈ pts D.L) (x : MatrixMvPolynomialCondition D.n ℂ) : D.ofRealIdentity_2 y *ᵥ D.natDegreeNeEval_2 y *ᵥ x = I • D.natDegreeNeEval_2 y *ᵥ x := by
  rw [addIdentity_116, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ D.ofRealIdentity_2 y *ᵥ x = -(D.ofRealIdentity_2 y *ᵥ x) from expIdentity h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.ofRealIdentity_2 y *ᵥ x
lemma xIdentity_16 {x : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [ofRealIdentity_9, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma vIdentity_6 {x : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 y *ᵥ x = I • x) : D.natDegreeNeEval_2 y *ᵥ x = x := by
  rw [addIdentity_116, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma mulIdentity_73 (h : y ∈ pts D.L) : D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y := mvPolynomialIdentity_4 fun u v => by rw [← mulVec_mulVec, vIdentity_6 (addIdentityMulVecNegEq h v)]
lemma memOfValuationLeOne_2 : -I * -I = -1 := by simp
lemma mulEqOne_11 (h : y ∈ pts D.L) {ξ : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (submoduleExpSym (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) memOfValuationLeOne_2 (expIdentity h) (shift e) v)
  rw [Dt.e2, Dt.e2, matrixIdentity_13 (-ξ), map_neg, ← matrixIdentity_13]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition)
include hc ce
lemma evalIffAeval (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.tailGt D.L y₁, y = Lie.polynomialInProof_2 D.L y₁ b ∧ D.co y₁ y = Lie.xiImpl D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (yMemPts_2 h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.ofRealIdentity_2 y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.ofRealIdentity_2 y *ᵥ (comapIdentity y - (comapIdentity y₁ + I • D.co y₁ y)) = I • (comapIdentity y - (comapIdentity y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := evalIffAeval hc ce h₁ h
  have a : D.ofRealIdentity_2 y₁ *ᵥ Lie.xiImpl D.L y₁ b = -I • Lie.xiImpl D.L y₁ b := comapIdentityEqLie hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.xiImpl D.L y₁ b) *ᵥ comapIdentity y₁ = I • Lie.xiImpl D.L y₁ b := by
    rw [mulVecDotProductEq, comapIdentityEqLie hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.xiImpl D.L y₁ b) *ᵥ Lie.xiImpl D.L y₁ b = 0 :=
    finsuppStrictBound (E := (D.ofRealIdentity_2 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) memOfValuationLeOne_2 (expIdentity (yMemPts_2 h₁)) (shift a) a
  rw [Dt.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact addIdentityMulVecNegEq (yMemPts_2 h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : MatrixMvPolynomialCondition D.n ℂ} (a : D.ofRealIdentity_2 y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    finsuppStrictBound (E := (D.ofRealIdentity_2 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) memOfValuationLeOne_2 (expIdentity (yMemPts_2 h₁)) (shift r1) a
  rw [ofRealIdentity_9] at b
  refine k2Impl (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (expIdentity (yMemPts_2 h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, matrixIdentity_13, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← matrixIdentity_13,
    ← matrixIdentity_13, ← matrixIdentity_13, z, show ad D.L ℂ (comapIdentity y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem matrixNeZero_3 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, xIdentity_16 (mulVecSmulMulVecSubEq (yMemPts_2 h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (mulVecSmulMulVecSubEq (yMemPts_2 h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact mulVecSmulMulVecSubEq (yMemPts_2 h) x) a)
end

end PureShimura.MonodromyFramework.AlgImpl
