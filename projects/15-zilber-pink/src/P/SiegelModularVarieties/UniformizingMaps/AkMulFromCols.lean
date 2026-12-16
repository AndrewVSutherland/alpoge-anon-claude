import P.PureShimuraVarieties.GaloisActionOnPoints.ScalarColumnImage

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura PureShimura.L Matrix Complex
variable {D : Dt} (K : GaloisActionOnPoints.HasDerivAtCondition D) {e Ψ g g' g₂ g₂' z z' : FlipCondition D.n ℂ} {J J' J₂ centerInvariantMatrix : FlipCondition K.N ℂ} (m : SubmoduleSubmoduleConditionCondition e Ψ) (p : Pt e g g' J J')
include m
omit K in
theorem SubmoduleSubmoduleConditionCondition.pp : e * D.natDegreeNeEval_2 D.y₀ = 0 ∧ e * D.pm D.y₀ = 0 ∧ D.pm D.y₀ * e = 0 := by
  have a : D.ofRealIdentity_2 D.y₀ * e = 0 := (m.c _).symm.trans m.y0Impl
  simp only [Dt.natDegreeNeEval_2, Dt.pm, sq, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, sub_mul, mul_assoc, mulIdentity_62 m.y0Impl, m.y0Impl, a,
    zero_mul, mul_zero, smul_zero, add_zero, sub_zero, neg_zero, and_self]
theorem SubmoduleSubmoduleConditionCondition.epImpl : e * epImpl K = 0 ∧ e * K.B = 0 ∧ K.A * e = 0 :=
  ⟨by rw [← mulIdentity_431, mulIdentity_62 m.pp.1, Matrix.zero_mul], by rw [← K.op.2.2.2.2, mulIdentity_62 m.pp.2.1, Matrix.zero_mul],
    by rw [← mulIdentity_485, Matrix.mul_assoc, m.pp.2.2, Matrix.mul_zero]⟩
omit K in
theorem SubmoduleSubmoduleConditionCondition.e2 {x : MatrixMvPolynomialCondition D.n ℂ} (h : e *ᵥ x = 0) : e * D.e2 x = e ∧ D.e2 x * e = e := by
  have a : e * ad D.L ℂ x = 0 := mvPolynomialIdentity_4 fun u v => by
    rw [← mulVec_mulVec, mulVecDotProductEq, mulVec_neg, mulVec_mulVec, m.c, ← mulVec_mulVec, h, mulVec_zero, neg_zero, zero_mulVec]
  have b := (m.c x).symm.trans a
  simp only [Dt.e2, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mulIdentity_62 a, a, b, zero_mul, mul_zero,
    smul_zero, add_zero, and_self]
include p
theorem eRImpl : e * R (g * (epImpl K * Jᵀ)) (g * (K.B * J')) = 0 ∧ (R' (g * (epImpl K * Jᵀ)) (g * (K.B * J')))ᵀ * isKillingDistinct D.L ℂ * e = 0 :=
  mulIdentity_560 m.c (by rw [mulIdentity_62 p.eg.1, mulIdentity_62 (m.epImpl K).1, Matrix.zero_mul]) (by rw [mulIdentity_62 p.eg.1, mulIdentity_62 (m.epImpl K).2.1, Matrix.zero_mul])
theorem mvPolynomialPolynomial_3 : let S := S' (g * (epImpl K * Jᵀ)) (g * (K.B * J')); e * S = 0 ∧ S * e = 0 ∧ e * (g * Ψ * g') = e ∧ g * Ψ * g' * e = e ∧
    S * (g * Ψ * g') = 1 - e ∧ g * Ψ * g' * S = 1 - e := by
  intro S
  have a : e * S = 0 := (mulIdentity_62 (eRImpl K m p).1 _).trans (Matrix.zero_mul _)
  have b : S * e = 0 := (Matrix.mul_assoc _ _ _).trans (by rw [(eRImpl K m p).2, Matrix.mul_zero])
  have u := mul_eq_one_comm.1 p.gg
  have c : g * Ψ * g' * (S + e) = 1 := by
    rw [← mul_one (S + e), ← p.gg, ← mul_assoc (S + e), add_mul, mulIdentity_561 p.hm p.gg, p.eg.1.trans p.eg.2.symm, ← mul_add, mulEqSingle_2 K p.jjImpl,
      sub_add_eq_add_sub, mul_assoc, mul_assoc, mul_assoc, mulIdentity_62 u, one_mul, mulIdentity_62 m.psImpl, one_mul]
  have d := mul_eq_one_comm.1 c
  have f : e * (g * Ψ * g') = e := by
    have := congrArg (e * ·) d
    simpa only [← mul_assoc e (S + e), mul_add, a, m.eeImpl, zero_add, mul_one] using this
  have f' : g * Ψ * g' * e = e := by
    have := congrArg (· * e) c
    simpa only [mul_assoc _ (S + e), add_mul, b, m.eeImpl, zero_add, one_mul] using this
  exact ⟨a, b, f, f', by rw [← d, add_mul, f, add_sub_cancel_right], by rw [← c, mul_add, f', add_sub_cancel_right]⟩
theorem ackMembership : subgroupEquiv K e g J J' * matrixInProof_466 K e Ψ g g' J J' = 1 := by
  rw [subgroupEquiv, matrixInProof_466, fromCols_mul_fromRows, ← Matrix.mul_assoc, m.eeImpl]
  exact (congrArg (· + e) (mvPolynomialPolynomial_3 K m p).2.2.2.2.1).trans (sub_add_cancel _ _)
theorem rel (q : Pt e g₂ g₂' J₂ centerInvariantMatrix) (h : MvPolynomialIsHomogeneousCondition D.L z) (u : z * z' = 1) (hs : g₂ * (epImpl K * J₂ᵀ) = z * (g * (epImpl K * Jᵀ)))
    (hy : g₂ *ᵥ comapIdentity D.y₀ = z *ᵥ g *ᵥ comapIdentity D.y₀) : e * z = z * e ∧ subgroupEquiv K e g₂ J₂ centerInvariantMatrix = (z * (1 - e) + e) * subgroupEquiv K e g J J' ∧
      matrixInProof_466 K e Ψ g₂ g₂' J₂ centerInvariantMatrix * (z * (1 - e) + e) = matrixInProof_466 K e Ψ g g' J J' ∧
        (z * (1 - e) + e)ᵀ * isKillingDistinct D.L ℂ * (z * (1 - e) + e) = isKillingDistinct D.L ℂ := by
  have lamSubmodule := mul_eq_one_comm.1 q.gg
  have ht : g₂ * (K.B * centerInvariantMatrix) = z * (g * (K.B * J')) := by
    obtain ⟨k, hk⟩ : ∃ k, k = g₂' * (z * g) := ⟨_, rfl⟩
    have mvPolynomialInProof : MvPolynomialIsHomogeneousCondition D.L k := hk ▸ (q.hm.fderivIdentity q.gg).mul (h.mul p.hm)
    have kkImpl := mvPolynomialInProof.isKillingDistinct (g' := g' * (z' * g₂)) (by rw [hk]; simp only [mul_assoc, mulIdentity_62 p.gg, mulIdentity_62 u, one_mul, lamSubmodule])
    have isNonarchimedeanFactorial : k * D.ofRealIdentity_2 D.y₀ = D.ofRealIdentity_2 D.y₀ * k := by
      have := mvPolynomialInProof (comapIdentity D.y₀)
      rwa [show k *ᵥ comapIdentity D.y₀ = comapIdentity D.y₀ by rw [hk, ← mulVec_mulVec, ← mulVec_mulVec, ← hy, mulVec_mulVec, lamSubmodule, one_mulVec]] at this
    have mvPolynomialIff : k * D.pm D.y₀ = D.pm D.y₀ * k := by
      simp only [Dt.pm, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, mulIdentity_62 isNonarchimedeanFactorial, isNonarchimedeanFactorial]
    have flipCondition : epImpl K * J₂ᵀ = k * (epImpl K * Jᵀ) := by rw [hk, Matrix.mul_assoc, Matrix.mul_assoc, ← hs, mulIdentity_62 lamSubmodule, Matrix.one_mul]
    have ackBound_6 : J₂ * (K.A * k) = J * K.A := by
      have := congrArg (fun M => Mᵀ * (isKillingDistinct D.L ℂ * k)) flipCondition
      rw [mul_assoc] at kkImpl
      simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc, kkImpl, mulIdentity_62 (mulIdentity_503 K), mulIdentity_503] using this
    have ak' : K.A * k = centerInvariantMatrix * (J * K.A) := by rw [← ackBound_6, mulIdentity_62 q.jjImpl, Matrix.one_mul]
    have : k * (K.B * J') = K.B * centerInvariantMatrix := by
      conv_lhs => rw [← K.op.2.2.2.2, Matrix.mul_assoc, mulIdentity_62 mvPolynomialIff, ← K.differentiableOnIdentity.2]
      simp only [Matrix.mul_assoc, mulIdentity_62 ak', mulIdentity_62 K.differentiableOnIdentity.1, Matrix.one_mul, mul_eq_one_comm.1 p.jjImpl, Matrix.mul_one]
    rw [← this, hk]; simp only [Matrix.mul_assoc, mulIdentity_62 q.gg, Matrix.one_mul]
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3⟩ := mvPolynomialPolynomial_3 K m p
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := mvPolynomialPolynomial_3 K m q
  obtain ⟨c1, c2⟩ := eRImpl K m p
  have c3Impl := (eRImpl K m q).2
  rw [subgroupEquiv, matrixInProof_466, subgroupEquiv, matrixInProof_466]
  rw [hs, ht] at b1Impl b2Impl pointSubmoduleLePow phiInProof c3Impl ⊢
  have s := mulIdentity_561 (s := g * (epImpl K * Jᵀ)) (τ := g * (K.B * J')) h u
  generalize g * Ψ * g' = σ, g₂ * Ψ * g₂' = σ₂, S' (g * (epImpl K * Jᵀ)) (g * (K.B * J')) = S,
    S' (z * (g * (epImpl K * Jᵀ))) (z * (g * (K.B * J'))) = S₂ at *
  have d1 : e * (z * (1 - e)) = 0 := by rw [← ackBound_2, mulIdentity_62 s.symm, mul_assoc, mulIdentity_62 b1Impl, zero_mul]
  have d2 : (1 - e) * (z * e) = 0 := by rw [← phiInProof, mul_assoc, mulIdentity_62 s, mul_assoc, a2, mul_zero, mul_zero]
  have ez : e * z = z * e := by
    rw [mul_sub, mul_sub, mul_one, sub_eq_zero] at d1
    rw [sub_mul, one_mul, sub_eq_zero] at d2
    exact d1.trans d2.symm
  have ringHomEqMatrix : (1 - e) * e = 0 := by rw [sub_mul, one_mul, m.eeImpl, sub_self]
  have valuationSubringValuation : z * (1 - e) = (1 - e) * z := by rw [mul_sub, sub_mul, ez, mul_one, one_mul]
  have mulLeCast := h.isKillingDistinct u
  have finiteTypeEqSpec : (1 - e)ᵀ * isKillingDistinct D.L ℂ = isKillingDistinct D.L ℂ * (1 - e) := by rw [transpose_sub, transpose_one, sub_mul, mulIdentity_615 m.c, mul_sub, one_mul, mul_one]
  refine ⟨ez, ?_, ?_, ?_⟩
  · rw [mul_fromCols, (mulIdentity_725 h).1, Matrix.add_mul, Matrix.mul_assoc z, Matrix.sub_mul, c1, Matrix.one_mul, sub_zero, add_zero, add_mul,
      mul_assoc, ringHomEqMatrix, mul_zero, zero_add, m.eeImpl]
  · have t : σ₂ * (z * (1 - e)) = z * ((1 - e) * σ) := by
      conv_lhs => rw [← ackBound_2, mulIdentity_62 s.symm, mul_assoc, mulIdentity_62 phiInProof, ← mul_assoc, ← valuationSubringValuation, mul_assoc]
    rw [fromRows_mul, mul_add e, d1, zero_add, m.eeImpl, Matrix.mul_assoc _ σ₂, mul_add, t, b4Impl, Matrix.mul_add, c3Impl, add_zero, (mulIdentity_725 h).2,
      transpose_mul, Matrix.mul_assoc _ zᵀ, Matrix.mul_assoc _ (zᵀ * _), mulIdentity_62 mulLeCast, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_sub, c2, Matrix.mul_one, sub_zero]
  · have t : (z * (1 - e))ᵀ * isKillingDistinct D.L ℂ * e = 0 := by rw [valuationSubringValuation, transpose_mul, mul_assoc, mul_assoc, mulIdentity_62 finiteTypeEqSpec, mul_assoc, ringHomEqMatrix, mul_zero, mul_zero]
    rw [transpose_add, add_mul, add_mul, mul_add, t, mulIdentity_615 m.c, mul_assoc _ e, mul_add e, d1, zero_add, m.eeImpl, transpose_mul,
      mul_assoc _ zᵀ, mul_assoc _ (zᵀ * _), mulIdentity_62 mulLeCast, mulIdentity_62 finiteTypeEqSpec, mul_assoc, mul_sub (1 - e), ringHomEqMatrix, add_zero, ← mul_add]
    simp
theorem filterInProof_4 (v : MatrixMvPolynomialCondition D.n ℂ) : ((∃ u, g *ᵥ epImpl K *ᵥ u = v) ↔ ∃ u, (subgroupEquiv K e g J J' * matrixInProof_59 K) *ᵥ u = v) ∧
    (K.A *ᵥ g' *ᵥ v = 0 ↔ ∃ u, (subgroupEquiv K e g J J' * matrixInProof_121 K) *ᵥ u = v) := by
  have u := mul_eq_one_comm.1 p.gg
  have a : subgroupEquiv K e g J J' * matrixInProof_59 K = g * (epImpl K * (Jᵀ * (K.Bᵀ * isKillingDistinct D.L ℂ))) := by
    simp only [subgroupEquiv, R, matrixInProof_59, fromCols_mul_fromRows, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  have t : K.A * (g' * subgroupEquiv K e g J J') = fromCols (fromCols (fromCols 0 J') 0) 0 := by
    rw [subgroupEquiv, (mulIdentity_725 p.hm).1, mul_fromCols, mulIdentity_62 u, Matrix.one_mul, mul_fromCols, mulEqFromCols, ← p.eg.2, mulIdentity_62 u, one_mul, (m.epImpl K).2.2]
  refine ⟨⟨fun ⟨w, h⟩ => ⟨epImpl K *ᵥ J'ᵀ *ᵥ w, ?_⟩, fun ⟨w, h⟩ => ⟨_, by rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec]⟩⟩,
    fun h => ⟨matrixInProof_466 K e Ψ g g' J J' *ᵥ v, ?_⟩, fun ⟨w, h⟩ => ?_⟩
  · rw [← h, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (K.Bᵀ * _) (epImpl K), mulEqOne_85, one_mulVec, mulVec_mulVec w Jᵀ,
      ← transpose_mul, p.jjImpl, transpose_one, one_mulVec]
  · have o : subgroupEquiv K e g J J' *ᵥ matrixInProof_466 K e Ψ g g' J J' *ᵥ v = v := by rw [mulVec_mulVec, ackMembership K m p, one_mulVec]
    generalize matrixInProof_466 K e Ψ g g' J J' *ᵥ v = w at o
    rw [← o, mulVec_mulVec w, mulVec_mulVec w, t, fromCols_mulVec,         fromCols_mulVec, fromCols_mulVec] at h
    simp only [zero_mulVec, add_zero, zero_add] at h
    have := congrArg (J *ᵥ ·) h
    simp only [mulVec_mulVec, mul_eq_one_comm.1 p.jjImpl, one_mulVec,     mulVec_zero] at this
    rw [← mulVec_mulVec, ← o]
    refine congrArg _ (funext fun c => ?_)
    rw [matrixInProof_121, mulVec_diagonal]
    rcases c with ((c | c) | c) | c
    exacts [one_mul _, (zero_mul _).trans (congrFun this c).symm,          one_mul _, one_mul _]
  · rw [← h, mulVec_mulVec w, mulVec_mulVec w, ← Matrix.mul_assoc g', ← Matrix.mul_assoc, t]
    refine (congrArg (· *ᵥ w) (Matrix.ext fun i c => ?_)).trans (zero_mulVec w)
    rw [matrixInProof_121, mul_diagonal]
    rcases c with ((c | c) | c) | c <;> simp

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
