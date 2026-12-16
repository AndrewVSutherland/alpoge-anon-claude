import P.MixedShimuraVarieties.MixedShimuraData.CastHomSumMulVec
import P.MixedShimuraVarieties.MixedShimuraData.MulVecAddMulVecMulVec

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.SiegelModel
open Matrix PureShimura PureShimura.L MixedShimura.S
open SiegelModularVarieties (matrixSymplecticGroup SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl Pt)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition subringInProof_9 subalgebraInProof_3)
variable {n g r : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {D : Datum n} {ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ} {τ : Pt g} {x y : MatrixMvPolynomialCondition n ℝ} {a : matrixSymplecticGroup g ℝ}

theorem tracePos_10 {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem aEqZero_16 (h : SubringIsHomogeneousOneData a) (c : ∀ b, SubringIsHomogeneousOneData b → a * b = b * a) : a = 0 := aEqB_2 fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [SubringIsHomogeneousOneData, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [SubringIsHomogeneousOneData] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : SiegelModularVarieties.idealMvPowerSeries_2 g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem inrEqT (c : ℝ) (a : matrixSymplecticGroup g ℝ) : analyticAtIdentity c a (0 : subringInProof_9 g r ℝ) 0 =
    reindex (OptimalSubvarieties.e3Impl g r) (OptimalSubvarieties.e3Impl g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [analyticAtIdentity, OptimalSubvarieties.detEqFromCols]
theorem subringEqReindex {q a' : matrixSymplecticGroup g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (analyticAtIdentity c a (0 : subringInProof_9 g r ℝ) 0)ᵀ * reindex (OptimalSubvarieties.e3Impl g r) (OptimalSubvarieties.e3Impl g r) (fromBlocks q 0 0 1) =
      -(reindex (OptimalSubvarieties.e3Impl g r) (OptimalSubvarieties.e3Impl g r) (fromBlocks q 0 0 1) * analyticAtIdentity (-c) a' 0 0) := by
  simp only [inrEqT, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective j <;> simp [e]
def PosDefCondition (ρ : MatrixMvPolynomialCondition n ℚ →ₗ[ℚ] matrixSymplecticGroup (g + r) ℚ) (τ : Pt g) (y : MatrixMvPolynomialCondition n ℝ) : Prop := τ ∈ pNeEval g ∧ finrankLeMinpoly ρ ℝ y = analyticAtIdentity 0 ((2 : ℝ)⁻¹ • ofRealIdentity τ) 0 0
namespace PbImpl
variable (P : PbImpl 𝔲 D ρ)
include P
theorem natDegreeIdentity {Q : matrixSymplecticGroup (g + r) ℝ} (h : Q.PosDef) : ∃ H : FlipCondition n ℝ, H.PosDef ∧
    ∀ x x', (finrankLeMinpoly ρ ℝ x)ᵀ * Q = -(Q * finrankLeMinpoly ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : FlipCondition n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((finrankLeMinpoly ρ ℝ u)ᵀ * Q * finrankLeMinpoly ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((mvPolynomialInProof_5 ℝ (ρ (Pi.single i 1)))ᵀ * Q * mvPolynomialInProof_5 ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [submoduleIdentity_23, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (mvPolynomialIdentity_4 fun u v => ?_)) fun u z => ?_,
    fun x x' q => mvPolynomialIdentity_4 fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.traceMemSpan (Q := f Q) (A := f (finrankLeMinpoly ρ ℝ u)) (B := f (-(Q⁻¹ * (finrankLeMinpoly ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (finrankLeMinpoly ρ ℝ u))ᵀ = f (finrankLeMinpoly ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.injectiveInProof_85 ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.mulIdentity_480, P.mulIdentity_480,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((finrankLeMinpoly ρ ℝ u)ᵀ * Q * finrankLeMinpoly ρ ℝ v * Q⁻¹) (finrankLeMinpoly ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (finrankLeMinpoly ρ ℝ u)ᵀ = U, (finrankLeMinpoly ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * finrankLeMinpoly ρ ℝ v * Q' - U * Q * finrankLeMinpoly ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * finrankLeMinpoly ρ ℝ x' * Q')
theorem appIdentity_4 (M : SubringSubalgebraCondition) (l : coefficientNormImpl) (h : PosDefCondition ρ τ y) : SubRelCondition D y := by
  obtain ⟨x2Impl, xs, normEqCastGt, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [SiegelModularVarieties.matrixInProof_17] at normEqCastGt
  generalize ofRealIdentity τ = X at x2Impl xs normEqCastGt e
  have matrixLog : ∀ {κ : Type} (B : Matrix (SiegelModularVarieties.idealMvPowerSeries_2 g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, x2Impl, Matrix.neg_mul, Matrix.one_mul]
  have b0Impl : ∀ {x c a v S}, finrankLeMinpoly ρ ℝ x = analyticAtIdentity c a v S →
      finrankLeMinpoly ρ ℝ (ad D.L ℝ y *ᵥ x) = analyticAtIdentity 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.addIdentity_301 M e q]; simp [bkImpl, smul_sub]
  have polynomialMvPolynomial : ∀ {x c a}, finrankLeMinpoly ρ ℝ x = analyticAtIdentity c a 0 0 → finrankLeMinpoly ρ ℝ (matrixInProof_21 D.L y *ᵥ x) = analyticAtIdentity c (-(X * a * X)) 0 0 := fun q => by
    rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, b0Impl (b0Impl q), q, mulIdentity_42 M,
      addIdentity_33 M, bIdentity_2 M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, matrixLog, x2Impl]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have y0Impl := (P.g0Impl M).2 ⟨_, _, e⟩
  refine ⟨y0Impl, fun x m => ?_, ⟨fun i => ∑ j, mvPolynomialInProof_5 ℝ (ρ (Pi.single i 1)) (OptimalSubvarieties.e3Impl g r (.inr (.inl j))) (OptimalSubvarieties.e3Impl g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.injectiveInProof_85 ?_⟩
  · obtain ⟨c, a, q⟩ := (P.g0Impl M).1 m
    refine ⟨P.injectiveInProof_85 ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, b0Impl (b0Impl (b0Impl q)), b0Impl q, mulIdentityInjectiveEq M,
        bIdentity_2 M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, matrixLog, x2Impl, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.natDegreeIdentity (Q := reindex (OptimalSubvarieties.e3Impl g r) (OptimalSubvarieties.e3Impl g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨normEqCastGt.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (normEqCastGt.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (OptimalSubvarieties.e3Impl g r).symm.injective)
    have mulBoundInProof := (P.aevalIdentity_2 M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • ofRealIdentity_3 ℝ D.w ∧ finrankLeMinpoly ρ ℝ z = analyticAtIdentity 0 a 0 0 := ⟨x + c • ofRealIdentity_3 ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.castHomEqIffEq M, mulIdentity_42 M, addIdentity_33 M]; simp⟩
    have a1 := ha z (matrixInProof_21 D.L y *ᵥ z) (by
      rw [q', polynomialMvPolynomial q']
      simpa using subringEqReindex (r := r) (a' := -(X * a * X)) (by
        rw [SubringIsHomogeneousOneData] at mulBoundInProof; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * x2Impl * a * X - mulBoundInProof * X) 0)
    have a2 := ha (ofRealIdentity_3 ℝ D.w) (-ofRealIdentity_3 ℝ D.w) (by
      rw [map_neg, P.castHomEqIffEq M, mulIdentityInjectiveEq M]; simpa using subringEqReindex (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (matrixInProof_21 D.L y *ᵥ u) ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ofRealIdentity_3 ℝ D.w = u ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ofRealIdentity_3 ℝ D.w := fun u => by
      rw [matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, valueEqZero_566, smul_zero, add_zero]
    have k1Impl : z ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ofRealIdentity_3 ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [traceIdentity z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, matrixMapNegEq, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← traceIdentity, traceIdentityTraceMulCommEq (ofRealIdentity_3 ℝ D.w), t] at this
      linarith
    have k2Impl : c * (ofRealIdentity_3 ℝ D.w ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ ofRealIdentity_3 ℝ D.w) = 0 := by simpa [k1Impl] using k
    have mapDomainEqDegree : matrixInProof_21 D.L y *ᵥ ofRealIdentity_3 ℝ D.w = ofRealIdentity_3 ℝ D.w := P.injectiveInProof_85 (by rw [polynomialMvPolynomial (P.castHomEqIffEq M), P.castHomEqIffEq M]; simp)
    have := LT.A.traceMemSpan hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := aEqZero_16 mulBoundInProof fun b hb => by
        obtain ⟨u, p⟩ := P.gEqInl M 0 hb 0 isSymm_zero
        have := P.addIdentity_301 M q' p
        rw [c0, zero_mulVec, map_zero, ← subringEqZero M, bIdentity_2 M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.injectiveInProof_85 (q.trans (.trans ((bIdentity_2 M).2 ⟨(mul_eq_zero.1 k2Impl).symm.imp_left fun k3 => ?_, rfl, rfl, rfl⟩)
        ((subringEqZero M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.gEqInl M (0 : ℝ) spanIdentity_13 0 isSymm_one
      have := P.addIdentity_301 M (P.castHomEqIffEq M) p
      rw [show ad D.L ℝ (ofRealIdentity_3 ℝ D.w) = 0 from by_contra fun c1 => (LT.A.traceMemSpan hp a2 c1).ne (by
        rw [← traceIdentity, mulVec_neg, dotProduct_neg, k3, neg_zero]), zero_mulVec, map_zero, ← subringEqZero M, bIdentity_2 M] at this
      exact by_contra fun tendstoGtAtTop => by simpa [bkImpl] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero tendstoGtAtTop⟩) ⟨0, Nat.pos_of_ne_zero tendstoGtAtTop⟩)
    rw [← traceIdentity] at this
    change _ ⬝ᵥ (_ * matrixInProof_21 D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, mapDomainEqDegree, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, traceIdentityTraceMulCommEq (ofRealIdentity_3 ℝ D.w), t, k1Impl]
    simpa using this
  · obtain ⟨V, q⟩ := (P.cartanMatrixIdentity M).1 m
    refine ⟨P.injectiveInProof_85 ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, b0Impl (b0Impl q), q, mulIdentityInjectiveEq M, mulIdentity_42 M, bIdentity_2 M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, matrixLog]; module, by simp⟩
    have := tracePos_10 normEqCastGt (V := V) fun c => v0 (P.injectiveInProof_85 (by rw [q, c, subringEqZero M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, finrankLeMinpoly ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (OptimalSubvarieties.e3Impl g r (.inr (.inl j)))
      (OptimalSubvarieties.e3Impl g r (.inr (.inr j))) = _))
    · simp only [P.addIdentity_301 M q (b0Impl q), inrIdentity_20]
      refine congrArg trace ?_
      simp only [bkImpl, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [submoduleIdentity_23, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.univIdentity_2 M).1 m
    rw [b0Impl q, map_zero, ← subringEqZero M]; simp
end PbImpl
end MixedShimura.SiegelModel
