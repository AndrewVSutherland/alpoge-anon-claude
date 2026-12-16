import P.PureShimuraVarieties.GaloisActionOnPoints.BijVectorField

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura PureShimura.L Matrix Complex
open PureShimura.MonodromyFramework.AlgImpl (ofRealIdentity_9 addIdentity_116 mulVecSmulMulVecSubEq addIdentityMulVecNegEq xIdentity_16 vIdentity_6)
variable {D : Dt} {N : ℕ}

abbrev IntermediateFieldBaseSubmoduleSum (D : Dt) (ι : Type) := Matrix (Fin D.n) ι ℂ
abbrev CsImpl (N : ℕ) := (Fin N ⊕ Fin N) ⊕ Fin N × Fin N
theorem k1Impl : isKillingDistinct D.L ℂ * (isKillingDistinct D.L ℂ)⁻¹ = 1 := mul_nonsing_inv _ (detNeZero D.mem).isUnit
theorem k2Impl : (isKillingDistinct D.L ℂ)⁻¹ * isKillingDistinct D.L ℂ = 1 := nonsing_inv_mul _ (detNeZero D.mem).isUnit
theorem mulIdentity_62 {a b c d : Type} [Fintype b] [Fintype c] {X : Matrix a b ℂ} {Y : Matrix b c ℂ} {Z : Matrix a c ℂ} (h : X * Y = Z)
    (W : Matrix c d ℂ) : X * (Y * W) = Z * W := by rw [← Matrix.mul_assoc, h]
theorem scalarColumnImage {a b c : Type} [Fintype b] (X : Matrix a b ℂ) (Y : Matrix b c ℂ) (j : c) : (X * Y)ᵀ j = X *ᵥ Yᵀ j := rfl
theorem aIdentity {M : FlipCondition N ℝ} (h : M.PosDef) {x : MatrixMvPolynomialCondition N ℂ} (e : star x ⬝ᵥ M.map ofReal *ᵥ x = 0) : x = 0 := by
  have r : (star x ⬝ᵥ M.map ofReal *ᵥ x).re = star (fun i => (x i).re) ⬝ᵥ M *ᵥ (fun i => (x i).re) +
      star (fun i => (x i).im) ⬝ᵥ M *ᵥ fun i => (x i).im := by
    simp [dotProduct, mulVec, Finset.sum_add_distrib]
  rw [e, zero_re] at r
  have a := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).re
  have b := h.posSemidef.dotProduct_mulVec_nonneg fun i => (x i).im
  have a' : (fun i => (x i).re) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  have b' : (fun i => (x i).im) = 0 := by_contra fun n => by linarith [h.dotProduct_mulVec_pos n]
  exact funext fun i => Complex.ext (congrFun a' i) (congrFun b' i)
section
variable (s τ : IntermediateFieldBaseSubmoduleSum D (Fin N))
def evalGtIdentity : IntermediateFieldBaseSubmoduleSum D (Fin N × Fin N) := (of fun p => ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2)ᵀ
def R : IntermediateFieldBaseSubmoduleSum D (CsImpl N) := fromCols (fromCols s τ) (evalGtIdentity s τ)
def R' : IntermediateFieldBaseSubmoduleSum D (CsImpl N) := fromCols (fromCols ((-2⁻¹ : ℂ) • τ) ((-2⁻¹ : ℂ) • s)) ((evalGtIdentity s τ).submatrix id Prod.swap)
def S' : FlipCondition D.n ℂ := R s τ * ((R' s τ)ᵀ * isKillingDistinct D.L ℂ)
variable {s τ} {z z' e : FlipCondition D.n ℂ}
theorem submatrixIdentity_36 (M : IntermediateFieldBaseSubmoduleSum D (Fin N × Fin N)) : z * M.submatrix id Prod.swap = (z * M).submatrix id Prod.swap := rfl
theorem mulIdentity_939 (h : MvPolynomialIsHomogeneousCondition D.L z) : evalGtIdentity (z * s) (z * τ) = z * evalGtIdentity s τ :=
  Matrix.ext fun i p => (congrFun (h.colIdentity (τᵀ p.1) (sᵀ p.2)) i).symm
theorem mulIdentity_725 (h : MvPolynomialIsHomogeneousCondition D.L z) : R (z * s) (z * τ) = z * R s τ ∧ R' (z * s) (z * τ) = z * R' s τ := by
  simp only [R, R', mul_fromCols, mulIdentity_939 h, submatrixIdentity_36, Matrix.mul_smul, and_self]
theorem mulIdentity_561 (h : MvPolynomialIsHomogeneousCondition D.L z) (u : z * z' = 1) : S' (z * s) (z * τ) * z = z * S' s τ := by
  have := h.isKillingDistinct u
  simp only [S', mulIdentity_725 h, transpose_mul, Matrix.mul_assoc] at this ⊢
  rw [this]
variable (c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e)
include c
theorem mulIdentity_615 : eᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * e := mvPolynomialIdentity_4 fun u v => by
  have a : ∀ x, ad D.L ℂ (e *ᵥ x) = e * ad D.L ℂ x := fun x => mvPolynomialIdentity_4 fun p q => by
    rw [mulVecDotProductEq, mulVec_mulVec, ← c, ← mulVec_mulVec, mulVecDotProductEq, mulVec_neg, neg_neg, mulVec_mulVec]
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, traceIdentity, traceIdentity, a, a, c, mul_assoc]
theorem mulIdentity_560 (h1 : e * s = 0) (h2 : e * τ = 0) : e * R s τ = 0 ∧ (R' s τ)ᵀ * isKillingDistinct D.L ℂ * e = 0 := by
  have m : e * evalGtIdentity s τ = 0 := Matrix.ext fun i p => congrFun (show e *ᵥ ad D.L ℂ (τᵀ p.1) *ᵥ sᵀ p.2 = 0 by
    rw [mulVec_mulVec, c, ← mulVec_mulVec, ← scalarColumnImage, h1]; exact mulVec_zero _) i
  refine ⟨by simp only [R, mul_fromCols, h1, h2, m, fromCols_zero], ?_⟩
  rw [Matrix.mul_assoc, ← mulIdentity_615 c, ← Matrix.mul_assoc, ← transpose_mul]
  simp only [R', mul_fromCols, Matrix.mul_smul, submatrixIdentity_36, h1, h2, m, smul_zero, submatrix_zero, Pi.zero_apply, fromCols_zero,
    transpose_zero, Matrix.zero_mul]
theorem mulEqE_3 (y0Impl : e * D.ofRealIdentity_2 D.y₀ = 0) {r : FlipCondition D.n ℝ} (hz : z = r.map ofReal) (k : zᵀ * isKillingDistinct D.L ℂ * z = isKillingDistinct D.L ℂ)
    (ez : e * z = z * e) (u : (z - 1) ^ 3 = 0) : z * e = e := by
  have st : ∀ M : FlipCondition D.n ℂ, D.ofRealIdentity_2 D.y₀ * ((z - 1) * M) = 0 → (z - 1) * ((z - 1) * M) = 0 → (z - 1) * M = 0 := fun M h1 h2 => by
    obtain ⟨P, hP⟩ : ∃ P, P = (z - 1) * M := ⟨_, rfl⟩
    rw [← hP] at h1 h2 ⊢
    have aevalIdentityAeval : z * P = P := by rwa [sub_mul, one_mul, sub_eq_zero] at h2
    have logDetEqMax : zᴴ = zᵀ := by rw [hz]; ext i j; simp
    have q : Pᴴ * isKillingDistinct D.L ℂ * P = 0 := by
      have : Pᴴ * isKillingDistinct D.L ℂ * z = Pᴴ * isKillingDistinct D.L ℂ := by
        conv_lhs => rw [← aevalIdentityAeval, conjTranspose_mul, logDetEqMax, mul_assoc Pᴴ, mul_assoc Pᴴ, k]
      conv_lhs => rw [hP, ← mul_assoc, ← hP, mul_sub, this, mul_one, sub_self, zero_mul]
    have m : (D.summableGtExp D.y₀).map ofReal = -(isKillingDistinct D.L ℂ * (1 + (2 : ℂ) • D.ofRealIdentity_2 D.y₀ ^ 2)) := by
      rw [Dt.ofRealIdentity_2, comapIdentityEqOfRealHom, ofRealIdentity_10, two_smul, Dt.summableGtExp, two_smul]
      show ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
      simp only [map_neg, map_mul, map_add, map_one, map_pow]
    have q2Impl : Pᴴ * ((D.summableGtExp D.y₀).map ofReal * P) = 0 := by
      rw [m, neg_mul, mul_assoc, add_mul, one_mul, smul_mul_assoc, sq, mul_assoc, h1, mul_zero, smul_zero, add_zero, mul_neg,
        ← mul_assoc, q, neg_zero]
    ext i j
    exact congrFun (aIdentity (x := Pᵀ j) D.mem.2 (congrFun (congrFun q2Impl j) j)) i
  have cm : (z - 1) * e = e * (z - 1) := by rw [sub_mul, mul_sub, ez, one_mul, mul_one]
  have a0 : D.ofRealIdentity_2 D.y₀ * e = 0 := (c _).symm.trans y0Impl
  have := st e (by rw [cm, mulIdentity_62 a0, zero_mul]) (st _ (by rw [cm, mulIdentity_62 cm, mul_assoc, mulIdentity_62 a0, zero_mul])
    (by rw [← mul_assoc, ← mul_assoc, ← pow_three', u, zero_mul]))
  rwa [sub_mul, one_mul, sub_eq_zero] at this
end

variable (K : GaloisActionOnPoints.HasDerivAtCondition D) {J J' : FlipCondition K.N ℂ}
def epImpl : IntermediateFieldBaseSubmoduleSum D (Fin K.N) := (isKillingDistinct D.L ℂ)⁻¹ * K.Aᵀ
theorem mulIdentity_503 : (epImpl K)ᵀ * isKillingDistinct D.L ℂ = K.A := by
  rw [epImpl, transpose_mul, transpose_nonsing_inv, matrixCastEq, Matrix.mul_assoc, k2Impl, Matrix.mul_one, transpose_transpose]
theorem mulIdentity_485 : K.A * D.pm D.y₀ = K.A := by rw [← K.differentiableOnIdentity.2, mulIdentity_62 K.differentiableOnIdentity.1, Matrix.one_mul]
theorem mulIdentity_845 : (D.pm D.y₀)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * D.natDegreeNeEval_2 D.y₀ := by
  have := congrArg transpose (GaloisActionOnPoints.UnivMemAnalyticAtTheory.mulIdentity_319 (D := D) D.y₀)
  rw [transpose_mul, transpose_mul, matrixCastEq, transpose_transpose] at this; exact this.symm
theorem mulIdentity_542 : epImpl K * (K.Bᵀ * isKillingDistinct D.L ℂ) = D.natDegreeNeEval_2 D.y₀ := by
  rw [epImpl, Matrix.mul_assoc, ← Matrix.mul_assoc K.Aᵀ, ← transpose_mul, K.differentiableOnIdentity.2, mulIdentity_845, mulIdentity_62 k2Impl, Matrix.one_mul]
theorem mulEqOne_85 : K.Bᵀ * isKillingDistinct D.L ℂ * epImpl K = 1 := by
  rw [epImpl, Matrix.mul_assoc, mulIdentity_62 k1Impl, Matrix.one_mul, ← transpose_mul, K.differentiableOnIdentity.1, transpose_one]
theorem mulIdentity_431 : D.natDegreeNeEval_2 D.y₀ * epImpl K = epImpl K := by rw [← mulIdentity_542 K, Matrix.mul_assoc, mulEqOne_85, Matrix.mul_one]
theorem mulIdentityMulVecMulVecEq (u : Fin K.N → ℂ) : D.ofRealIdentity_2 D.y₀ *ᵥ epImpl K *ᵥ u = I • epImpl K *ᵥ u := by
  rw [← mulIdentity_431, ← mulVec_mulVec]; exact addIdentityMulVecNegEq D.mem _
theorem mulVecMulVecMemEq (u : Fin K.N → ℂ) : D.ofRealIdentity_2 D.y₀ *ᵥ K.B *ᵥ u = -I • K.B *ᵥ u := by
  rw [← K.op.2.2.2.2, ← mulVec_mulVec]; exact mulVecSmulMulVecSubEq D.mem _
theorem valueEqZero_1455 {x : MatrixMvPolynomialCondition D.n ℂ} (h : D.ofRealIdentity_2 D.y₀ *ᵥ D.ofRealIdentity_2 D.y₀ *ᵥ x = I • D.ofRealIdentity_2 D.y₀ *ᵥ x) : K.A *ᵥ x = 0 := by
  rw [← mulIdentity_485, ← mulVec_mulVec, ofRealIdentity_9, h, sub_self, smul_zero, mulVec_zero]
theorem mulEqFromCols : K.A * R (epImpl K * Jᵀ) (K.B * J') = fromCols (fromCols 0 J') 0 := by
  have a : K.A * (epImpl K * Jᵀ) = 0 := Matrix.ext fun i j => congrFun (valueEqZero_1455 K (x := epImpl K *ᵥ J j) (by
    rw [mulIdentityMulVecMulVecEq, mulVec_smul, mulIdentityMulVecMulVecEq])) i
  have m : K.A * evalGtIdentity (epImpl K * Jᵀ) (K.B * J') = 0 := Matrix.ext fun i p => congrFun (valueEqZero_1455 K
    (x := ad D.L ℂ (K.B *ᵥ J'ᵀ p.1) *ᵥ epImpl K *ᵥ J p.2) (by
      have := congrArg (· *ᵥ epImpl K *ᵥ J p.2) (mulIdentity_3 (L := D.L) (comapIdentity D.y₀) (K.B *ᵥ J'ᵀ p.1))
      simp only [← Dt.ofRealIdentity_2.eq_1, mulVecMulVecMemEq, matrixMapSmulEq, sub_mulVec, ← mulVec_mulVec, mulIdentityMulVecMulVecEq, mulVec_smul, smul_mulVec, neg_smul, matrixMapNegEq,
        neg_mulVec, eq_sub_iff_add_eq, neg_add_cancel] at this
      rw [← this, mulVec_zero, smul_zero])) i
  rw [R, mul_fromCols, mul_fromCols, a, m, mulIdentity_62 K.differentiableOnIdentity.1, Matrix.one_mul]
theorem mulIdentity_1018 (x : MatrixMvPolynomialCondition D.n ℂ) (i b : Fin K.N) : x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ (evalGtIdentity (epImpl K * Jᵀ) (K.B * J'))ᵀ (i, b) =
    (J * (K.A * ad D.L ℂ x * K.B) * J') b i := by
  show x ⬝ᵥ isKillingDistinct D.L ℂ *ᵥ ad D.L ℂ (K.B *ᵥ J'ᵀ i) *ᵥ epImpl K *ᵥ J b = (J b ᵥ* (K.A * ad D.L ℂ x * K.B)) ⬝ᵥ J'ᵀ i
  rw [← neg_neg (x ⬝ᵥ _), ← vecMulTransposeDotProductMulVecEq, mulVecDotProductEq, neg_dotProduct, neg_neg, traceIdentityTraceMulCommEq, ← dotProduct_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulIdentity_503, ← mulVec_mulVec, dotProduct_mulVec (J b), vecMul_transpose]
variable (j : J' * J = 1)
include j
theorem sumEqComapIdentity : ∑ i, (evalGtIdentity (epImpl K * Jᵀ) (K.B * J'))ᵀ (i, i) = (I / 2) • comapIdentity D.y₀ := by
  rw [← one_mulVec (∑ _, _), ← one_mulVec (_ • _), ← k2Impl, ← mulVec_mulVec, ← mulVec_mulVec]
  refine congrArg _ (dotProduct_eq _ _ fun x => ?_)
  have t : (D.ofRealIdentity_2 D.y₀ * D.ofRealIdentity_2 D.y₀ * ad D.L ℂ x).trace = 0 := by
    have a : ∀ u, (ad D.L ℂ u)ᵀ = -(isKillingDistinct D.L ℂ * (ad D.L ℂ u * (isKillingDistinct D.L ℂ)⁻¹)) := fun u => by
      rw [← mul_assoc, ← neg_mul, ← mulIdentity_13, mul_assoc, k1Impl, mul_one]
    have := trace_transpose (D.ofRealIdentity_2 D.y₀ * D.ofRealIdentity_2 D.y₀ * ad D.L ℂ x)
    simp only [transpose_mul, Dt.ofRealIdentity_2, a, neg_mul, mul_neg, neg_neg, mul_assoc, mulIdentity_62 k2Impl, one_mul, trace_neg] at this
    rw [trace_mul_comm] at this
    simp only [mul_assoc, k2Impl, mul_one] at this
    rw [trace_mul_comm, mul_assoc] at this
    rw [mul_assoc]; exact self_eq_neg.1 this.symm
  rw [dotProduct_comm, dotProduct_comm _ x, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, traceIdentityTraceMulCommEq, traceIdentity]
  simp only [mulIdentity_1018]
  show (J * (K.A * ad D.L ℂ x * K.B) * J').trace = _
  rw [trace_mul_comm, mulIdentity_62 j, one_mul, trace_mul_comm, ← Matrix.mul_assoc, K.differentiableOnIdentity.2, Dt.pm, smul_mul_assoc, sub_mul, sq, trace_smul,
    trace_sub, t, smul_mul_assoc, trace_smul, Dt.ofRealIdentity_2]
  simp only [smul_eq_mul]; ring
theorem mulEqSingle_2 : S' (epImpl K * Jᵀ) (K.B * J') = (isKillingDistinct D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ *
    ad D.L ℂ (Pi.single j 1)).trace) - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.natDegreeNeEval_2 D.y₀) := by
  have m : isKillingDistinct D.L ℂ * (evalGtIdentity (epImpl K * Jᵀ) (K.B * J') * (((evalGtIdentity (epImpl K * Jᵀ) (K.B * J')).submatrix id Prod.swap)ᵀ * isKillingDistinct D.L ℂ)) =
      of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace := by
    have c : ∀ a p, (isKillingDistinct D.L ℂ * evalGtIdentity (epImpl K * Jᵀ) (K.B * J') : IntermediateFieldBaseSubmoduleSum D _) a p =
        (J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') p.2 p.1 := fun a p => by
      rw [← mulIdentity_1018, single_one_dotProduct]; rfl
    conv_lhs => rw [← Matrix.mul_assoc]; rhs; rw [← matrixCastEq, ← transpose_mul, submatrixIdentity_36]
    ext a a'
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
    simp only [transpose_apply, submatrix_apply, id, c, Prod.swap]
    show ((J * (K.A * ad D.L ℂ (Pi.single a 1) * K.B) * J') * (J * (K.A * ad D.L ℂ (Pi.single a' 1) * K.B) * J')).trace = _
    rw [← mul_assoc, trace_mul_comm, of_apply, ← K.differentiableOnIdentity.2]
    simp only [Matrix.mul_assoc, mulIdentity_62 j, Matrix.one_mul]
    rw [trace_mul_comm K.B]
    simp only [Matrix.mul_assoc]
  have t : Jᵀ * J'ᵀ = 1 := by rw [← transpose_mul, j, transpose_one]
  rw [← m, mulIdentity_62 k2Impl, one_mul, S', R, R', transpose_fromCols, transpose_fromCols, fromRows_mul, fromRows_mul, fromCols_mul_fromRows,
    fromCols_mul_fromRows]
  simp only [transpose_smul, transpose_mul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, mulIdentity_62 t, mulIdentity_62 j,
    Matrix.one_mul, mulIdentity_542, mulIdentity_503, K.differentiableOnIdentity.2]
  module
omit j

structure SubmoduleSubmoduleConditionCondition (e Ψ : FlipCondition D.n ℂ) : Prop where
  eeImpl : e * e = e
  c : ∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e
  y0Impl : e * D.ofRealIdentity_2 D.y₀ = 0
  psImpl : Ψ * ((isKillingDistinct D.L ℂ)⁻¹ * (of fun i j => (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) +
    e - (2 : ℂ)⁻¹ • (D.pm D.y₀ + D.natDegreeNeEval_2 D.y₀)) = 1
structure Pt (e g g' : FlipCondition D.n ℂ) (J J' : FlipCondition N ℂ) : Prop where
  hm : MvPolynomialIsHomogeneousCondition D.L g
  gg : g * g' = 1
  jjImpl : J' * J = 1
  eg : e * g = e ∧ g * e = e
def subgroupEquiv (e g : FlipCondition D.n ℂ) (J J' : FlipCondition K.N ℂ) : IntermediateFieldBaseSubmoduleSum D (CsImpl K.N ⊕ Fin D.n) := fromCols (R (g * (epImpl K * Jᵀ)) (g * (K.B * J'))) e
def matrixInProof_466 (e Ψ g g' : FlipCondition D.n ℂ) (J J' : FlipCondition K.N ℂ) : Matrix (CsImpl K.N ⊕ Fin D.n) (Fin D.n) ℂ :=
  fromRows ((R' (g * (epImpl K * Jᵀ)) (g * (K.B * J')))ᵀ * isKillingDistinct D.L ℂ * (g * Ψ * g')) e
def matrixInProof_121 : Matrix (CsImpl K.N ⊕ Fin D.n) (CsImpl K.N ⊕ Fin D.n) ℂ := diagonal (Sum.elim (Sum.elim (Sum.elim 1 0) 1) 1)
def matrixInProof_59 : Matrix (CsImpl K.N ⊕ Fin D.n) (Fin D.n) ℂ := fromRows (fromRows (fromRows (K.Bᵀ * isKillingDistinct D.L ℂ) 0) 0) 0
theorem matrixIdentity_700 : matrixInProof_59 K * D.natDegreeNeEval_2 D.y₀ = matrixInProof_59 K := by
  simp only [matrixInProof_59, fromRows_mul, Matrix.zero_mul, ← mulIdentity_542 K, mulIdentity_62 (mulEqOne_85 K), Matrix.one_mul]

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
