import P.InvariantKernelsAndNorms.InvariantDistanceBounds.InfDistIsBounded
import P.SiegelModularVarieties.AnalyticZeroLoci.MulCommLinearMap
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix
import P.PureShimuraVarieties.HermitianSymmetricDomains.HasStrictFDerivAtHasStrictFDerivAt

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.A
open Matrix Complex PureShimura.L
open W (idealMvPolynomial_8 subgroupInProof_4)
open AutomorphicForms (StarCastGtCondition cardEqT kroneckerMapEqTrace BasisAevalIdentityCondition)
open AutomorphicForms.P (ringHomEqSupport renameEqCoeff E mvPolynomialEqSum normLeC connectedComponentInEqCastGtEq)
open Z.submonoidCondition (ofRealIdentity_16 ofRealEqOne_2 ofRealInProof ofRealInProof_2 detMulMulVecMulVec mulIdentity_64)

section
variable {n : ℕ} {L L' : LieLattice n} {g g' : FlipCondition n ℝ} {a a' x : MatrixMvPolynomialCondition n ℝ} {m : a ∈ pts L} {m' : a' ∈ pts L'}
structure Is (L L' : LieLattice n) (g g' : FlipCondition n ℝ) : Prop where
  e : g * g' = 1
  h : ∀ x, g * ad L ℝ x = ad L' ℝ (g *ᵥ x) * g
variable (i : Is L L' g g')
include i
lemma Is.e' : g' * g = 1 := mul_eq_one_comm.1 i.e
lemma Is.submatrixIdentity (x : MatrixMvPolynomialCondition n ℝ) : g' *ᵥ g *ᵥ x = x := by rw [mulVec_mulVec, i.e', one_mulVec]
lemma Is.ad (x : MatrixMvPolynomialCondition n ℝ) : ad L' ℝ (g *ᵥ x) = g * ad L ℝ x * g' := by rw [i.h, mul_assoc, i.e, mul_one]
lemma Is.symm : Is L' L g' g := ⟨i.e', fun x => by
  have := i.ad (g' *ᵥ x)
  rw [mulVec_mulVec, i.e, one_mulVec] at this
  rw [this, ← mul_assoc, ← mul_assoc, i.e', one_mul]⟩
lemma Is.mul {L'' : LieLattice n} {k k' : FlipCondition n ℝ} (j : Is L' L'' k k') : Is L L'' (k * g) (g' * k') :=
  ⟨by rw [mul_assoc, ← mul_assoc g, i.e, one_mul, j.e], fun x => by
    rw [mul_assoc, i.h, ← mul_assoc, j.h, mulVec_mulVec, mul_assoc]⟩
lemma Is.mvPolynomialEqAdjoin (h : g *ᵥ a ∈ hermitianDomain L' a') (m : a ∈ pts L) (k : x ∈ hermitianDomain L a) : g *ᵥ x ∈ hermitianDomain L' a' := by
  rw [PureShimura.hermitianDomain, connectedComponentIn_eq h]
  exact (isPreconnected_connectedComponentIn.image (g *ᵥ ·) (continuous_const.matrix_mulVec
    continuous_id).continuousOn).subset_connectedComponentIn ⟨a, mem_connectedComponentIn m, rfl⟩ (by
      rintro _ ⟨z, b, rfl⟩
      exact xMemPts_2 i.e' i.symm.h ((i.submatrixIdentity z).symm ▸ connectedComponentIn_subset _ _ b :)) ⟨x, k, rfl⟩
lemma Is.pNeNatDegree_2 (h : g *ᵥ a ∈ PureShimura.hermitianDomain L' a') (m : a ∈ pts L) (m' : a' ∈ pts L') : g' *ᵥ a' ∈ PureShimura.hermitianDomain L a :=
  i.symm.mvPolynomialEqAdjoin (a := g *ᵥ a) (by rw [i.submatrixIdentity]; exact mem_connectedComponentIn m) (connectedComponentIn_subset _ _ h)
    ((connectedComponentIn_eq h).subset (mem_connectedComponentIn m'))
lemma Is.isKillingDistinct : gᵀ * isKillingDistinct L' ℝ * g = isKillingDistinct L ℝ := mvPolynomialIdentity_4 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, traceIdentity, traceIdentity, ← mul_one (_ * _), ← i.e,
    ← mul_assoc, trace_mul_comm, mul_assoc, ← i.h, ← mul_assoc _ g, ← i.h, mul_assoc g, ← mul_assoc g', i.e', one_mul]
lemma Is.instValuationSubringMax (y v : MatrixMvPolynomialCondition n ℝ) : instValuationSubringMax ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ v) = instValuationSubringMax ⟨n, L, a, m⟩ y v := by
  have p := (SemiconjBy.pow_right (i.h y) 2).eq
  unfold InvariantKernel.instValuationSubringMax Dt.summableGtExp
  dsimp only
  rw [mulVec_mulVec, ← vecMul_transpose g v, ← dotProduct_mulVec, mulVec_mulVec, ← i.isKillingDistinct]
  simp only [mul_neg, neg_mul, mul_assoc, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, p, mul_one, one_mul]
lemma Is.polynomialEqMvPolynomial : g.map ofReal * g'.map ofReal = 1 :=
  (Matrix.map_mul (f := ofRealHom)).symm.trans (by rw [i.e, Matrix.map_one _ (map_zero _) (map_one _)])
def Is.cjImpl : FlipCondition n ℂ →ₐ[ℂ] FlipCondition n ℂ where
  toFun M := g.map ofReal * M * g'.map ofReal
  map_one' := by rw [mul_one, i.polynomialEqMvPolynomial]
  map_mul' M N := by simp only [mul_assoc, AutomorphicForms.P.mulIdentity_62 i.symm.polynomialEqMvPolynomial, one_mul]
  map_zero' := by simp
  map_add' M N := by rw [mul_add, add_mul]
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, i.polynomialEqMvPolynomial]
lemma Is.ofRealIdentity_8 (M : FlipCondition n ℂ) : i.cjImpl M = g.map ofReal * M * g'.map ofReal := rfl
lemma Is.ofRealIdentity_24 (M : FlipCondition n ℂ) (v : MatrixMvPolynomialCondition n ℂ) : i.cjImpl M *ᵥ g.map ofReal *ᵥ v = g.map ofReal *ᵥ M *ᵥ v := by
  rw [mulVec_mulVec, mulVec_mulVec, i.ofRealIdentity_8, mul_assoc, i.symm.polynomialEqMvPolynomial, mul_one]
lemma Is.detIdentity_72 (M : FlipCondition n ℂ) : (i.cjImpl M).det = M.det := by
  rw [i.ofRealIdentity_8, det_mul_comm, ← mul_assoc, i.symm.polynomialEqMvPolynomial, one_mul]
lemma Is.starEqAeval (M : FlipCondition n ℂ) : (i.cjImpl M)⁻¹ = i.cjImpl M⁻¹ := by
  rw [i.ofRealIdentity_8, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i.polynomialEqMvPolynomial, inv_eq_left_inv i.polynomialEqMvPolynomial, i.ofRealIdentity_8, mul_assoc]
lemma Is.ofRealIdentity_17 (h : FlipCondition n ℝ) : (g * h * g').map ofReal = i.cjImpl (h.map ofReal) := by
  rw [i.ofRealIdentity_8]
  exact (Matrix.map_mul (f := ofRealHom)).trans (congrArg (· * _) (Matrix.map_mul (f := ofRealHom)))
lemma Is.continuousInProof_2 (Z : MatrixMvPolynomialCondition n ℂ) : PureShimura.ad L' ℂ (g.map ofReal *ᵥ Z) = i.cjImpl (PureShimura.ad L ℂ Z) := by
  have r : ∀ x, PureShimura.ad L' ℂ (g.map ofReal *ᵥ comapIdentity x) = i.cjImpl (PureShimura.ad L ℂ (comapIdentity x)) := fun x => by
    rw [← comapIdentityEqOfReal, comapIdentityEqOfRealHom, comapIdentityEqOfRealHom, i.ad, i.ofRealIdentity_17]
  rw [show Z = comapIdentity (fun j => (Z j).re) + I • comapIdentity fun j => (Z j).im from funext fun j =>
    (re_add_im (Z j)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add, mulVec_smul, addIdentity_2, addIdentity_2, matrixMapSmulEq, matrixMapSmulEq, r, r,
    map_add, map_smul]
lemma Is.pm (y : MatrixMvPolynomialCondition n ℝ) : Dt.pm ⟨n, L', a', m'⟩ (g *ᵥ y) = i.cjImpl (Dt.pm ⟨n, L, a, m⟩ y) := by
  simp only [Dt.pm, Dt.ofRealIdentity_2, comapIdentityEqOfReal, i.continuousInProof_2, map_smul, map_sub, map_pow]
lemma Is.natDegreeNeEval_2 (y : MatrixMvPolynomialCondition n ℝ) : Dt.natDegreeNeEval_2 ⟨n, L', a', m'⟩ (g *ᵥ y) = i.cjImpl (Dt.natDegreeNeEval_2 ⟨n, L, a, m⟩ y) := by
  simp only [Dt.natDegreeNeEval_2, Dt.ofRealIdentity_2, comapIdentityEqOfReal, i.continuousInProof_2, map_smul, map_add, map_pow, map_neg]
lemma Is.e2 (Z : MatrixMvPolynomialCondition n ℂ) : Dt.e2 ⟨n, L', a', m'⟩ (g.map ofReal *ᵥ Z) = i.cjImpl (Dt.e2 ⟨n, L, a, m⟩ Z) := by
  simp only [Dt.e2, i.continuousInProof_2, map_smul, map_add, map_pow, map_one]
lemma Is.co (y x : MatrixMvPolynomialCondition n ℝ) : Dt.co ⟨n, L', a', m'⟩ (g *ᵥ y) (g *ᵥ x) = g.map ofReal *ᵥ Dt.co ⟨n, L, a, m⟩ y x := by
  unfold Dt.co
  rw [i.pm (m := m), i.pm (m := m), comapIdentityEqOfReal, i.ofRealIdentity_24, ← map_one i.cjImpl, ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add,
    i.starEqAeval, i.ofRealIdentity_24, mulVec_smul, map_one]
variable (b : a' = g *ᵥ a)
include b
lemma Is.castGt (M : FlipCondition n ℂ) (x : MatrixMvPolynomialCondition n ℝ) : Dt.castGt ⟨n, L', a', m'⟩ (i.cjImpl M) (g *ᵥ x) = Dt.castGt ⟨n, L, a, m⟩ M x := by
  subst b
  unfold Dt.castGt
  rw [i.co (m := m), i.e2 (m := m), i.natDegreeNeEval_2 (m := m), ← map_one i.cjImpl, ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, i.detIdentity_72,
    map_one]
lemma Is.kroneckerMapEqTrace (y : MatrixMvPolynomialCondition n ℝ) : kroneckerMapEqTrace ⟨n, L', a', m'⟩ (g *ᵥ y) = i.cjImpl (kroneckerMapEqTrace ⟨n, L, a, m⟩ y) := by
  subst b
  unfold AutomorphicForms.kroneckerMapEqTrace
  rw [i.co (m := m), ← i.e2 (m' := m'), mulVec_neg]
  refine congrArg (fun v => Dt.e2 _ (-v)) (funext fun j => ?_)
  simp [mulVec, dotProduct]
lemma Is.differentiableAtGtTop {f : MatrixMvPolynomialCondition n ℝ → ℂ} (h : Dt.OpensDifferentiableAtToMulData ⟨n, L', a', m'⟩ f) : Dt.OpensDifferentiableAtToMulData ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  subst b
  obtain ⟨φ, p, q⟩ := h
  have k := fun x => i.mvPolynomialEqAdjoin (x := x) (mem_connectedComponentIn m') m
  exact ⟨fun ξ => φ (g.map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap (g.map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, k x hx, i.co a x⟩), fun x hx => (q _ (k x hx)).trans (congrArg φ (i.co a x))⟩
end

variable {D : Dt} {g g' : FlipCondition D.n ℝ} {x y : MatrixMvPolynomialCondition D.n ℝ} {f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
lemma mulNonsingInvAddBound (a : StarCastGtCondition D g) : Is D.L D.L g g⁻¹ := ⟨mul_nonsing_inv g a.1.1, a.1.2⟩
lemma differentiableOnGt_3 (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (a : StarCastGtCondition D g) (h : D.OpensDifferentiableAtToMulData f) : D.OpensDifferentiableAtToMulData fun x => f (g *ᵥ x) := by
  obtain ⟨c, -⟩ := addBound_2 D
  rw [AutomorphicForms.P.pullIff c] at h ⊢
  have k := fun v hvImpl => c.bij.2 _ (a.2 _ (c.bij.1 v hvImpl).1)
  exact (h.comp (fun v hvImpl => (Z.submonoidCondition.analyticAtGt_13 c a hvImpl).differentiableAt.differentiableWithinAt) fun v hvImpl => (k v hvImpl).1).congr
    fun v hvImpl => congrArg f (k v hvImpl).2.1.symm
lemma mIdentity_11 (M : FlipCondition D.n ℂ) : ringHomEqSupport D (ringHomEqSupport D M) = M := by
  have k : (isKillingDistinct D.L ℂ)ᴴ = isKillingDistinct D.L ℂ := Matrix.ext fun i j => (star_intCast _).trans (congrFun (congrFun matrixCastEq i) j)
  simp only [ringHomEqSupport, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, k, mul_assoc,
    nonsing_inv_mul _ AutomorphicForms.P.isUnitDet_3, mul_one, nonsing_inv_mul_cancel_left _ _ AutomorphicForms.P.isUnitDet_3]
lemma castGtEqStar_3 (M : FlipCondition D.n ℂ) (x y : MatrixMvPolynomialCondition D.n ℝ) : D.castGt (ringHomEqSupport D (E D y) * ringHomEqSupport D M) x = star (D.castGt (ringHomEqSupport D (E D x) * M) y) := by
  have d : ∀ M, (ringHomEqSupport D M).det = star M.det := fun M => by
    rw [ringHomEqSupport, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ AutomorphicForms.P.isUnitDet_3, mul_one, det_conjTranspose]
  rw [AutomorphicForms.P.castGtEqDet, AutomorphicForms.P.castGtEqDet, ← d]
  simp only [renameEqCoeff, sub_eq_add_neg, AutomorphicForms.P.totalDegreeLeA, AutomorphicForms.P.totalDegreeLeC, AutomorphicForms.P.conjTransposeNegMulNegEq, AutomorphicForms.P.singleEqDiagonal_2, AutomorphicForms.P.starIdentityMatrixIdentityEq, mul_assoc, mIdentity_11]
lemma subringStarIdentityEq (y : MatrixMvPolynomialCondition D.n ℝ) : kroneckerMapEqTrace D y = ringHomEqSupport D (E D y) := (AutomorphicForms.P.starIdentity_13 _).symm
lemma castGtEqStar_2 (x y : MatrixMvPolynomialCondition D.n ℝ) : D.castGt (kroneckerMapEqTrace D y) x = star (D.castGt (kroneckerMapEqTrace D x) y) := by
  simpa only [AutomorphicForms.P.singleEqDiagonal_2, mul_one, subringStarIdentityEq] using castGtEqStar_3 1 x y
lemma castGtIdentity_4 (a : StarCastGtCondition D g) (hx : x ∈ D.X) (M : FlipCondition D.n ℂ) : D.castGt (M * g.map ofReal) x = D.castGt M (g *ᵥ x) * mvPolynomialInProof_22 D g x :=
  AutomorphicForms.P.castGtIdentity continuousContinuous comapIdentityConnectedComponentIn hx (ofRealInProof a.1) (ofRealInProof_2 a hx) M
lemma castGtIdentity_6 (a : StarCastGtCondition D g) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    D.castGt (kroneckerMapEqTrace D (g *ᵥ y)) (g *ᵥ x) * mvPolynomialInProof_22 D g x * star (mvPolynomialInProof_22 D g y) = D.castGt (kroneckerMapEqTrace D y) x := by
  have e : ringHomEqSupport D (g.map ofReal) * g.map ofReal = 1 := by
    rw [ringHomEqSupport, show (g.map ofReal)ᴴ = (g.map ofReal)ᵀ from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
      N.AddEqOfEqSubTransposePowTheory.mulIdentity_149 (ofRealInProof a.1), nonsing_inv_mul _ AutomorphicForms.P.isUnitDet_3]
  rw [← mul_one (kroneckerMapEqTrace D y), ← e, ← mul_assoc, castGtIdentity_4 a hx, subringStarIdentityEq y, castGtEqStar_3, castGtIdentity_4 a hy, ← subringStarIdentityEq, star_mul', ← castGtEqStar_2, mul_right_comm]
lemma castGtEqOne_2 (cn : BasisAevalIdentityCondition) (hx : x ∈ D.X) : D.castGt (kroneckerMapEqTrace D D.y₀) x = 1 := by
  rw [kroneckerMapEqTrace, AutomorphicForms.Y.coeffEqZero, star_zero, neg_zero, AutomorphicForms.Y.oneIdentity_12, AutomorphicForms.P.castGtEqOne cn hx]
lemma mvPolynomialIdentity_37 (a : StarCastGtCondition D g) (hx : x ∈ D.X) : ‖mvPolynomialInProof_22 D g x‖ ^ 2 * cardEqT D (g *ᵥ x) = cardEqT D x := by
  rw [AutomorphicForms.cardEqT, AutomorphicForms.cardEqT, ← castGtIdentity_6 a hx hx, norm_mul, norm_mul, norm_star]; ring
open scoped Matrix.Norms.Operator in
lemma normedSpaceEqExp {n : ℕ} {M : FlipCondition n ℂ} {v : MatrixMvPolynomialCondition n ℂ} {a : ℂ} (h : M *ᵥ v = a • v) : NormedSpace.exp M *ᵥ v = exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Complex.exp_eq_exp_ℂ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

end PureShimura.InvariantKernel.A
