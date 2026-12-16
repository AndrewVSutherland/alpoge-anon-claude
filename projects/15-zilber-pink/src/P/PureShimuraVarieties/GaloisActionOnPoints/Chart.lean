import P.PureShimuraVarieties.LieLattices.AtTopIsCompact
import P.PureShimuraVarieties.LieLattices.BallX
import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.ProductSubmodules

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.P
open Matrix Complex SymplecticEmbeddingZilberPink.B SymplecticEmbeddingZilberPink.RankConjTransposeMulSelfMatrixConjTheory
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition EqvSymCondition SubfieldCountableCondition)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem mulIdentity_62 (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def renameEqCoeff (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem mulEqLinearMap (h : P * P = P) (M N : Matrix κ κ ℂ) : renameEqCoeff P (M * P * N) = renameEqCoeff P M * renameEqCoeff P N := by
  simp only [renameEqCoeff, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, mulIdentity_62 h, mul_one, one_mul]
  abel
theorem addSubCancelAevalElimEq (h : P * M * P = P * N * P) : renameEqCoeff P M = renameEqCoeff P N := by rw [renameEqCoeff, h, renameEqCoeff]
theorem oneIdentity_57 (h : P * M * P = P) : renameEqCoeff P M = 1 := by rw [renameEqCoeff, h, add_sub_cancel]
theorem aevalElim (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure SubgroupEquivSubmoduleCondition (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem SubgroupEquivSubmoduleCondition.det (h : SubgroupEquivSubmoduleCondition P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (renameEqCoeff P (g' * M * g)).det = (renameEqCoeff P (g' * g)).det * (renameEqCoeff Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : renameEqCoeff P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [renameEqCoeff, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : renameEqCoeff Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, renameEqCoeff, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← mulEqLinearMap h.p]
  refine congrArg _ (addSubCancelAevalElimEq ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem SubgroupEquivSubmoduleCondition.fderivIdentity (h : SubgroupEquivSubmoduleCondition P Q g) (e : P * g' * Q = P * g') : renameEqCoeff P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [renameEqCoeff, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem SubgroupEquivSubmoduleCondition.countableLeIntermediateField (h : SubgroupEquivSubmoduleCondition P Q g) (e : P * g' * Q = P * g') :
    (renameEqCoeff P (g' * g)).det • Q = g * (adjugate (renameEqCoeff P (g' * g)) * (P * g')) := by
  have := h.fderivIdentity e
  generalize renameEqCoeff P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : Dt} {x y y' : MatrixMvPolynomialCondition D.n ℝ} {g g' : FlipCondition D.n ℂ}

theorem comapIdentityEqOfRealHom_2 (y : MatrixMvPolynomialCondition D.n ℝ) : D.ofRealIdentity_2 y = matrixInProof_8 (ad D.L ℝ y) := by
  ext p q; simp [Dt.ofRealIdentity_2, comapIdentity, ad, Matrix.sum_apply]
theorem mulIdentity_99 (y : MatrixMvPolynomialCondition D.n ℝ) : D.natDegreeNeEval_2 y = degreeOfEqMinpoly (D.ofRealIdentity_2 y) := by rw [Dt.natDegreeNeEval_2, degreeOfEqMinpoly, sq]; module
theorem mvPolynomialEqAeval (h : y ∈ D.X) : y ∈ pts D.L := connectedComponentIn_subset _ _ h
theorem mvPolynomialEqSum : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem cbImpl (h : y ∈ D.X) : D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := by rw [comapIdentityEqOfRealHom_2]; exact expIdentity (mvPolynomialEqAeval h)
theorem mulIdentity_232 (h : y ∈ D.X) : D.ofRealIdentity_2 y * D.natDegreeNeEval_2 y = I • D.natDegreeNeEval_2 y := by rw [mulIdentity_99]; exact mulIdentity_502 (cbImpl h)
theorem mulIdentity_934 (h : y ∈ D.X) : D.natDegreeNeEval_2 y * D.ofRealIdentity_2 y = I • D.natDegreeNeEval_2 y := by
  rw [← mulIdentity_232 h, mulIdentity_99, degreeOfEqMinpoly]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem mulEqW_3 {W : FlipCondition D.n ℂ} (e : D.ofRealIdentity_2 y * W = I • W) : D.natDegreeNeEval_2 y * W = W := by rw [mulIdentity_99]; exact mulEqInter e
theorem interIdentity (h : y ∈ D.X) : D.natDegreeNeEval_2 y * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 y := mulEqW_3 (mulIdentity_232 h)
theorem differentiableOnIdentity (h : y ∈ D.X) {w : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 y *ᵥ w = I • w) : ad D.L ℂ w * D.natDegreeNeEval_2 y = 0 := aevalElim (cbImpl h) (Or.inl (by
  have := mulIdentity_3 (L := D.L) (comapIdentity y) w
  rw [← Dt.ofRealIdentity_2, e, matrixIdentity_13, map_smul, ← matrixIdentity_13] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, mulIdentity_232 h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem boundedDegreePolynomial (h : y ∈ D.X) {w : MatrixMvPolynomialCondition D.n ℂ} (e : D.pm y *ᵥ w = w) : D.natDegreeNeEval_2 y * D.e2 w = D.natDegreeNeEval_2 y := by
  have c := cbImpl h
  rw [pow_three] at c
  have a : D.ofRealIdentity_2 y * D.pm y = -I • D.pm y := by
    simp only [Dt.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := mulIdentity_3 (L := D.L) (comapIdentity y) w
  rw [← Dt.ofRealIdentity_2, show D.ofRealIdentity_2 y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], matrixIdentity_13, map_smul, ← matrixIdentity_13] at this
  have z : D.natDegreeNeEval_2 y * ad D.L ℂ w = 0 := aevalElim (cbImpl h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, mulIdentity_934 h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [Dt.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem valuationStrictBound (hx : x ∈ D.X) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g x y) : SubgroupEquivSubmoduleCondition (D.natDegreeNeEval_2 x) (D.natDegreeNeEval_2 y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.ofRealIdentity_2 y = ad D.L ℂ (comapIdentity y - g *ᵥ comapIdentity x) + ad D.L ℂ (g *ᵥ comapIdentity x) := by
    rw [matrixIdentity_13, matrixIdentity_13, ← map_add, sub_add_cancel]; rfl
  generalize comapIdentity y - g *ᵥ comapIdentity x = w at e s
  have z := differentiableOnIdentity hy (w := w) (by rw [← e, mulVec_mulVec, mulIdentity_232 hy, smul_mulVec])
  have b : D.ofRealIdentity_2 x * (g⁻¹ * D.natDegreeNeEval_2 y) = I • (g⁻¹ * D.natDegreeNeEval_2 y) := by
    rw [← Matrix.mul_smul, ← mulIdentity_232 hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.ofRealIdentity_2 x * _) a.1,
      ← mul_assoc g, Dt.ofRealIdentity_2, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := differentiableOnIdentity hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, interIdentity hx, interIdentity hy, mulEqW_3 ?_, mulEqW_3 b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← Dt.ofRealIdentity_2, mulIdentity_232 hx,
    Matrix.mul_smul]

variable (D) in
def ringHomEqSupport (M : FlipCondition D.n ℂ) : FlipCondition D.n ℂ := (isKillingDistinct D.L ℂ)⁻¹ * (Mᴴ * isKillingDistinct D.L ℂ)
theorem isUnitDet_3 : IsUnit (isKillingDistinct D.L ℂ).det := (detNeZero D.mem).isUnit
theorem totalDegreeLeC (M N : FlipCondition D.n ℂ) : ringHomEqSupport D (M * N) = ringHomEqSupport D N * ringHomEqSupport D M := by
  simp only [ringHomEqSupport, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ isUnitDet_3]
theorem totalDegreeLeA (M N : FlipCondition D.n ℂ) : ringHomEqSupport D (M + N) = ringHomEqSupport D M + ringHomEqSupport D N := by simp only [ringHomEqSupport, conjTranspose_add, mul_add, add_mul]
theorem starIdentity_5 (c : ℂ) (M : FlipCondition D.n ℂ) : ringHomEqSupport D (c • M) = star c • ringHomEqSupport D M := by
  simp only [ringHomEqSupport, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem conjTransposeNegMulNegEq (M : FlipCondition D.n ℂ) : ringHomEqSupport D (-M) = -ringHomEqSupport D M := by simp only [ringHomEqSupport, conjTranspose_neg, mul_neg, neg_mul]
theorem singleEqDiagonal_2 : ringHomEqSupport D 1 = 1 := by rw [ringHomEqSupport, conjTranspose_one, one_mul, nonsing_inv_mul _ isUnitDet_3]
theorem detLeMul (M : FlipCondition D.n ℂ) : ‖(ringHomEqSupport D M).det‖ = ‖M.det‖ := by
  rw [ringHomEqSupport, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ isUnitDet_3, mul_one, det_conjTranspose, norm_star]
theorem starIdentity_54 (Z : MatrixMvPolynomialCondition D.n ℂ) : ringHomEqSupport D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [ringHomEqSupport, e, eq_neg_of_add_eq_zero_left (addEqZero (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ isUnitDet_3, matrixIdentity_13, matrixIdentity_13, map_neg]
theorem starEqComapIdentity (y : MatrixMvPolynomialCondition D.n ℝ) : star (comapIdentity y) = comapIdentity y := funext fun _ => conj_ofReal _
theorem starIdentityMatrixIdentityEq (y : MatrixMvPolynomialCondition D.n ℝ) : ringHomEqSupport D (D.natDegreeNeEval_2 y) = D.natDegreeNeEval_2 y := by
  have e : ringHomEqSupport D (D.ofRealIdentity_2 y) = -D.ofRealIdentity_2 y := by rw [Dt.ofRealIdentity_2, starIdentity_54, starEqComapIdentity, matrixIdentity_13, map_neg, matrixIdentity_13]
  simp [Dt.natDegreeNeEval_2, sq, conjTransposeNegMulNegEq, starIdentity_5, totalDegreeLeA, totalDegreeLeC, e]
theorem starIdentity_13 (Z : MatrixMvPolynomialCondition D.n ℂ) : ringHomEqSupport D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [Dt.e2, sq, totalDegreeLeA, starIdentity_5, totalDegreeLeC, singleEqDiagonal_2, starIdentity_54, star_inv₀, star_ofNat]
theorem detIdentity_25 (y : MatrixMvPolynomialCondition D.n ℝ) (M : FlipCondition D.n ℂ) : ‖(renameEqCoeff (D.natDegreeNeEval_2 y) (ringHomEqSupport D M)).det‖ = ‖(renameEqCoeff (D.natDegreeNeEval_2 y) M).det‖ := by
  rw [← detLeMul (renameEqCoeff _ M)]
  simp only [renameEqCoeff, sub_eq_add_neg, totalDegreeLeA, totalDegreeLeC, conjTransposeNegMulNegEq, singleEqDiagonal_2, starIdentityMatrixIdentityEq, mul_assoc]
theorem SubgroupEquivSubmoduleCondition.ringHomEqSupport (h : SubgroupEquivSubmoduleCondition (D.natDegreeNeEval_2 x) (D.natDegreeNeEval_2 y) g) : D.natDegreeNeEval_2 x * ringHomEqSupport D g * D.natDegreeNeEval_2 y = D.natDegreeNeEval_2 x * ringHomEqSupport D g := by
  simpa only [totalDegreeLeC, starIdentityMatrixIdentityEq] using congrArg (P.ringHomEqSupport D) h.a

variable (D) in
abbrev E (y : MatrixMvPolynomialCondition D.n ℝ) : FlipCondition D.n ℂ := D.e2 (D.co D.y₀ y)
theorem castGtEqDet (g : FlipCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : D.castGt g y = (renameEqCoeff (D.natDegreeNeEval_2 D.y₀) (g * E D y)).det := by
  rw [renameEqCoeff, ← mul_assoc]; rfl
theorem ofApplyEqRange (y : MatrixMvPolynomialCondition D.n ℝ) : cardEqT D y = ‖(renameEqCoeff (D.natDegreeNeEval_2 D.y₀) (ringHomEqSupport D (E D y) * E D y)).det‖ := by
  rw [← castGtEqDet, starIdentity_13]; rfl
theorem mulEqArithmeticAction {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) : IsUnitCondition D (adjoinEqA D γ) ∧ ringHomEqSupport D (adjoinEqA D γ) * adjoinEqA D γ = 1 ∧
    ∀ y ∈ D.X, ComapIdentitySubmoduleCondition D (adjoinEqA D γ) y (arithmeticAction γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (idealIdentityIdentity γ).1, idealIdentityIdentity_3 h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [ringHomEqSupport, show (adjoinEqA D γ)ᴴ = (idealIdentity ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (idealIdentityIdentity_4 h)).trans (nonsing_inv_mul _ isUnitDet_3)
  · rw [show comapIdentity (arithmeticAction γ y) = adjoinEqA D γ *ᵥ comapIdentity y from funext fun i => by simp [comapIdentity, arithmeticAction, adjoinEqA, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition)
include ch auImpl
theorem chartImpl (hy : y ∈ D.X) : IsUnitCondition D (E D y) ∧ ComapIdentitySubmoduleCondition D (E D y) D.y₀ y ∧ D.natDegreeNeEval_2 D.y₀ * E D y = D.natDegreeNeEval_2 D.y₀ :=
  have h := ((ch D).1 _ mvPolynomialEqSum).2 y hy
  ⟨(auImpl D).1 _ (((auImpl D).2.2 _ mvPolynomialEqSum).2.1 _ h.1), h.2.1, boundedDegreePolynomial mvPolynomialEqSum h.1⟩
theorem chartMulIdentity (hy : y ∈ D.X) : SubgroupEquivSubmoduleCondition (D.natDegreeNeEval_2 D.y₀) (D.natDegreeNeEval_2 y) (E D y) := valuationStrictBound mvPolynomialEqSum (chartImpl ch auImpl hy).1 (chartImpl ch auImpl hy).2.1
theorem natDegreeEqEval (hy : y ∈ D.X) : D.natDegreeNeEval_2 D.y₀ * D.natDegreeNeEval_2 y = (E D y)⁻¹ * D.natDegreeNeEval_2 y := by
  rw [← (chartMulIdentity ch auImpl hy).b, ← mulIdentity_62 (chartImpl ch auImpl hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (chartMulIdentity ch auImpl hy).u]
theorem famEqConstantCoeff (hy : y ∈ D.X) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g y y') :
    g * E D y * D.natDegreeNeEval_2 D.y₀ = E D y' * D.natDegreeNeEval_2 D.y₀ * (g * E D y) * D.natDegreeNeEval_2 D.y₀ := by
  have e : D.natDegreeNeEval_2 y' * (g * E D y * D.natDegreeNeEval_2 D.y₀) = g * E D y * D.natDegreeNeEval_2 D.y₀ := by
    rw [mul_assoc, ← (chartMulIdentity ch auImpl hy).a, ← mul_assoc g, mulIdentity_62 (valuationStrictBound hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.natDegreeNeEval_2 D.y₀), mul_assoc (E D y'), natDegreeEqEval ch auImpl t.1,
    mul_nonsing_inv_cancel_left _ _ (chartMulIdentity ch auImpl t.1).u]
theorem castGtIdentity (hy : y ∈ D.X) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g y y') (g' : FlipCondition D.n ℂ) :
    D.castGt (g' * g) y = D.castGt g' y' * D.castGt g y := by
  rw [castGtEqDet, castGtEqDet, castGtEqDet, ← det_mul, ← mulEqLinearMap (interIdentity mvPolynomialEqSum)]
  refine congrArg _ (addSubCancelAevalElimEq ?_)
  simpa only [mul_assoc] using congrArg (D.natDegreeNeEval_2 D.y₀ * g' * ·) (famEqConstantCoeff ch auImpl hy a t)
theorem castGtIdentity_9 (hy : y ∈ D.X) (a : IsUnitCondition D g) (t : ComapIdentitySubmoduleCondition D g y y') :
    ‖D.castGt (ringHomEqSupport D (E D y) * ringHomEqSupport D g * g) y‖ = cardEqT D y' * ‖D.castGt g y‖ ^ 2 := by
  have e := congrArg (ringHomEqSupport D) (famEqConstantCoeff ch auImpl hy a t)
  rw [totalDegreeLeC _ (D.natDegreeNeEval_2 _), totalDegreeLeC _ (D.natDegreeNeEval_2 _), totalDegreeLeC (_ * D.natDegreeNeEval_2 _), totalDegreeLeC _ (D.natDegreeNeEval_2 _), starIdentityMatrixIdentityEq] at e
  rw [castGtIdentity ch auImpl hy a t, norm_mul, sq, ← mul_assoc, ofApplyEqRange, castGtEqDet g y, castGtEqDet, ← totalDegreeLeC]
  congr 1
  rw [← detIdentity_25 _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← mulEqLinearMap (interIdentity mvPolynomialEqSum)]
  refine congrArg _ (congrArg _ (addSubCancelAevalElimEq ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.natDegreeNeEval_2 D.y₀) e
theorem detEqOne_5 (hy : y ∈ D.X) : cardEqT D y * ‖(renameEqCoeff (D.natDegreeNeEval_2 D.y₀) (D.natDegreeNeEval_2 y)).det‖ = 1 := by
  have e := congrArg (ringHomEqSupport D) (chartImpl ch auImpl hy).2.2
  have i := (chartMulIdentity ch auImpl hy).fderivIdentity (chartMulIdentity ch auImpl hy).ringHomEqSupport
  rw [totalDegreeLeC, starIdentityMatrixIdentityEq] at e
  rw [← natDegreeEqEval ch auImpl hy, renameEqCoeff, add_mul, sub_mul, mulIdentity_62 (interIdentity mvPolynomialEqSum), one_mul, sub_self, add_zero, mul_assoc, mulIdentity_62 (interIdentity mvPolynomialEqSum)] at i
  rw [ofApplyEqRange, ← norm_mul, ← det_mul, ← mulEqLinearMap (interIdentity mvPolynomialEqSum), oneIdentity_57, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.natDegreeNeEval_2 _), i, mul_assoc, e, interIdentity mvPolynomialEqSum]
theorem valuePos_30 (hy : y ∈ D.X) : 0 < cardEqT D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((detEqOne_5 ch auImpl hy).trans_ne one_ne_zero))
theorem idealIdentityEqMul {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (hy : y ∈ D.X) :
    cardEqT D (arithmeticAction γ y) * ‖D.castGt (adjoinEqA D γ) y‖ ^ 2 = cardEqT D y := by
  rw [← castGtIdentity_9 ch auImpl hy (mulEqArithmeticAction h).1 ((mulEqArithmeticAction h).2.2 y hy), mul_assoc, (mulEqArithmeticAction h).2.1, mul_one, castGtEqDet, ofApplyEqRange]

end PureShimura.AutomorphicForms.P
