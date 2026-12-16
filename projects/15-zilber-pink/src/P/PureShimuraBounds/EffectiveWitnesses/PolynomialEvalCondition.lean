import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree
import P.SpecialClosureComplexity.HilbertFunctionBounds.EvalLePow
import P.PureShimuraVarieties.HermitianSymmetricDomains.InlGt

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Complex Metric PureShimura.L PureShimura.Z.submonoidCondition
open PureShimura.AutomorphicForms (StarCastGtCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.InvariantKernel (matrixInProof_8)
open SiegelModularVarieties.F (totalDegreeEqAeval)
local notation "artinLSeries_9" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : Dt}
theorem submoduleFderiv {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (c : MatrixIsOpenConvexIsConnectedData D) (_ : D.n ≤ submoduleInProof_30) (_ : c.N ≤ submoduleInProof_30) (rangeLeStar : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.EvalGtCondition D submoduleInProof_30 c) (hS : ∀ g, StarCastGtCondition D g → ∀ i j,
    |g i j| ≤ submoduleInProof_30 * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ submoduleInProof_30 * (1 + ‖g *ᵥ D.y₀‖)) (hB : ∀ i j, ‖c.B i j‖ ≤ submoduleInProof_30) :
    ∃ k ≤ PureShimuraBounds.A 30 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun _ : True => existsMvPolynomialSingle c) k := by
  obtain ⟨Φ, T, ε0, K0, fderivInProof_4, hFderiv_3, hFiniteIUnionIdentity, hFderiv_4⟩ := rangeLeStar
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  obtain ⟨k, k1Impl, hk⟩ := PureShimuraBounds.ValInvImpTheory.aevalLePow (4 * artinLSeries_9 ^ 2 + 2 * (D.n * (submoduleInProof_30 * artinLSeries_9) * (D.n * (D.n * (2 * artinLSeries_9 ^ 2) + 1) ^ D.n * (submoduleInProof_30 * artinLSeries_9))) *
    (4 * artinLSeries_9 ^ 2) * (submoduleInProof_30 + submoduleInProof_30 * artinLSeries_9) + D.n * (D.n.factorial * artinLSeries_9 ^ D.n) * (D.n * (submoduleInProof_30 * artinLSeries_9) * (c.N * submoduleInProof_30 *
      (artinLSeries_9 * (c.N * (c.N.factorial * (6 * artinLSeries_9) ^ c.N) * D.n)))))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hk
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at k1Impl
  refine ⟨k, k1Impl.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun κ _ θ V y E Y m a E2 h y1Impl hMap_4 aevalEqZero ha li sp hu => ?_⟩
  replace hk := hk E E2
  have E1Impl : 1 ≤ E := one_le_two.trans E2
  have subalgebraInProof_4 : 0 < E := one_pos.trans_le E1Impl
  have submoduleInProof_24 : 0 < E ^ k := pow_pos subalgebraInProof_4 k
  generalize E ^ k = W at hk submoduleInProof_24 ⊢
  obtain ⟨g, g', aevalMemSubmodule, ra', e, hg⟩ := mulIdentity_64 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ (submoduleInProof_30 : ℝ) * E ∧ ‖g'.map ofReal i j‖ ≤ (submoduleInProof_30 : ℝ) * E := fun i j => by
    have s := hS g aevalMemSubmodule i j
    have t := mul_le_mul (le_refl (submoduleInProof_30 : ℝ)) y1Impl (by positivity) K0.le
    rw [hg, inv_eq_right_inv e] at s
    exact ⟨(norm_real _).trans_le (s.1.trans t), (norm_real _).trans_le (s.2.trans t)⟩
  choose G q μ hc using fun l => (ha l).2.2
  have hT : ((Y : ℝ) + 1) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by positivity) hMap_4 2
  obtain ⟨P, mvPolynomialPowerSeries, toLocInProof_2⟩ := existsFamCard (V := V) (y := y) (fun l => adjoinMembershipEqCoeffMembership (hc l) hT l) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at mvPolynomialPowerSeries toLocInProof_2
  have frameIsForm := (FamImpl.const (by positivity) fun i j => (gb i j).2).mul ((mvPolynomialPowerSeries.mono (K' := (D.n * (2 * E ^ 2) + 1) ^ D.n)
    ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) m).trans (pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity)) aevalEqZero))).mul (FamImpl.const (by positivity) fun i j => (gb i j).1))
  have eA : ∀ w : Fin m → ℂ, g'.map ofReal * ((∑ l, (w l * μ l) • ad D.L ℂ fun i => (a l i : ℂ)) * g.map ofReal) =
      ad D.L ℂ (g'.map ofReal *ᵥ ∑ l, (w l * μ l) • fun i => (a l i : ℂ)) := fun w => by
    rw [MvPolynomialIsHomogeneousCondition.singleIdentity_3 (ofRealInProof ra'.1).2 (ofRealEqOne_2 e'), sumIdentity_2, mul_assoc]
    simp only [matrixMapSmulEq]
  simp only [one_mul, zero_mul, mul_zero, zero_add, add_zero, ofRealEqOne_2 e', eA] at frameIsForm
  have intermediateFieldFrame := frameIsForm.valuationLePow.1
  generalize D.n * ((submoduleInProof_30 : ℝ) * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * ((submoduleInProof_30 : ℝ) * E)) = R at frameIsForm hk intermediateFieldFrame
  obtain ⟨i₀, I₀, u1, primrecGtUnpair, wittVector⟩ := hu g aevalMemSubmodule hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => totalDegreeEqAeval θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 wittVector
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v hvImpl => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (totalDegreeEqAeval θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (primrecGtUnpair v hvImpl).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * (submoduleInProof_30 : ℝ)⁻¹⁻¹ := by positivity
  have t3Impl : 0 ≤ (submoduleInProof_30 : ℝ) * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, hJImpl⟩ : ∃ J : ℝ, J = D.n * ((submoduleInProof_30 : ℝ) * E) * (c.N * (submoduleInProof_30 : ℝ) * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have J0Impl : 0 ≤ J := by rw [hJImpl]; positivity
  have univPiFinset : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * (submoduleInProof_30 : ℝ)⁻¹⁻¹ + (submoduleInProof_30 : ℝ) * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [hJImpl, inv_inv]; ring) hk
  obtain ⟨c1, c2, c3Impl⟩ := aevalIdentity_5 frameIsForm (by positivity) ε0 K0 fderivInProof_4 hFderiv_3 (inv_pos.2 subalgebraInProof_4) u1.differentiableOn submoduleInProof_24 (by rw [inv_inv]; linarith only [hk, t2, t3Impl, univPiFinset])
    (by rw [div_inv_eq_mul]; linarith only [hk, t1, t3Impl, univPiFinset]) (by rw [div_inv_eq_mul, inv_inv]; linarith only [hk, t1, t2, univPiFinset])
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, ∀ ξ, fderiv ℂ U (c.cd D.y₀) (T (g'.map ofReal *ᵥ ξ)) = Λ ξ :=
    ⟨(fderiv ℂ U (c.cd D.y₀)).toLinearMap ∘ₗ T ∘ₗ (g'.map ofReal).mulVecLin, fun _ => rfl⟩
  simp only [(hFiniteIUnionIdentity _).1, hΛ] at c3Impl
  have lb : ∀ ξ ∈ D.slice V y, ‖ξ‖ ≤ J * ‖Λ ξ‖ := fun ξ ⟨_, x, hx⟩ => by
    have p1 : D.pm y *ᵥ ξ = ξ := by rw [← hx]; exact AdelicGaloisAction.Ab.algOfRealEq h.1 x
    have p2 := AdelicGaloisAction.Ab.ofRealIdentity_15 ra'.1 y
    rw [← hg, mulVec_mulVec, e', one_mulVec, hg] at p2
    have p3Impl : g.map ofReal *ᵥ c.B *ᵥ T (g'.map ofReal *ᵥ ξ) = ξ := by
      rw [(hFiniteIUnionIdentity _).2, mulVec_mulVec ξ, ← p2, ← mulVec_mulVec, p1, mulVec_mulVec, ofRealEqOne_2 e, one_mulVec]
    have b1Impl := normLeCard_2 (by positivity) (fun i j => (gb i j).1) (c.B *ᵥ T (g'.map ofReal *ᵥ ξ))
    have b2Impl := normLeCard_2 K0.le hB (T (g'.map ofReal *ᵥ ξ))
    have b3Impl := normLeFactorial_2 E1Impl u1.differentiableOn ub wittVector (T (g'.map ofReal *ᵥ ξ))
    rw [p3Impl, Fintype.card_fin] at b1Impl
    rw [Fintype.card_fin] at b2Impl
    rw [hΛ] at b3Impl
    exact (b1Impl.trans (mul_le_mul_of_nonneg_left (b2Impl.trans (mul_le_mul_of_nonneg_left b3Impl (by positivity))) (by positivity))).trans_eq
      (by rw [hJImpl]; ring)
  obtain ⟨I', hI⟩ := normIdentity_20 _ (finrankEqMinpolyIdentity_2 h) Λ fun ξ m z => norm_le_zero_iff.1 ((lb ξ m).trans_eq (by rw [z, norm_zero, mul_zero]))
  have en : (D.minpolyIdentity V y : ℝ) ≤ D.n := Nat.cast_le.2 ((finrankEqMinpolyIdentity_2 h).symm.trans_le ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ)))
  refine ⟨m, Fin.cons i₀ (I₀ ∘ I'), fun z => U (Φ (instMulIdentityCard (g'.map ofReal * (P z * g.map ofReal)))) ∘ I', aevalEqZero,
    differentiableOn_pi.2 fun i => differentiableOn_pi.1 c2 (I' i), fun z hz => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i =>
      (norm_le_pi_norm _ (I' i)).trans (ub _ (c1 z hz).2.2), fun τ => ?_, fun ν Q LatticeSubmoduleCondition hz => ?_⟩
  · obtain ⟨ξ, x1, x2Impl, powBoundInProof_2⟩ := hI τ
    obtain ⟨w, w1Impl, w2Impl⟩ := imLmEqReLm E1Impl aevalEqZero (fun l => (ha l).2.1) li sp (fun l => (hc l).sz.1) x1.1
    have d := ((ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (I' i) : (Fin c.N → ℂ) →L[ℂ] ℂ)).hasFDerivAt.comp 0
      (c2.differentiableAt (ball_mem_nhds _ (inv_pos.2 submoduleInProof_24))).hasFDerivAt).fderiv
    refine ⟨w, (congrArg (· w) d).trans ((congrArg (· ∘ I') ((c3Impl w).trans (congrArg Λ w1Impl))).trans x2Impl), w2Impl.trans
      ((mul_le_mul_of_nonneg_left ((lb ξ x1).trans (mul_le_mul_of_nonneg_left (powBoundInProof_2.trans (mul_le_mul_of_nonneg_right en
        (norm_nonneg τ))) J0Impl)) (by positivity)).trans ?_)⟩
    rw [← mul_assoc J, ← mul_assoc _ (J * _)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hk, t1, t2, t3Impl]) (norm_nonneg τ)
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid⟩ := c1 _ hz
  obtain ⟨α, N, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := toLocInProof_2 _ _ fun l => memInsertAevalIdentity (hc l) hT h (ha l).1 (ν l) LatticeSubmoduleCondition
    ((norm_le_pi_norm (fun l => (ν l : ℂ) / Q) l).trans_lt z1Impl)
  have submoduleGt_4 : (g' * (matrixInProof_4 α * g)).map ofReal = g'.map ofReal * (P (fun l => (ν l : ℂ) / Q) * g.map ofReal) := by
    rw [ofRealIdentity_16, ofRealIdentity_16, ← toNNRealSubmodule, show (matrixInProof_4 α).map ofReal = matrixInProof_8 α from Matrix.ext fun i j => ofReal_ratCast _]
  have p := congrArg (g *ᵥ ·) (hFderiv_4 _ (detMulMulVecMulVec ra' (detMulMulVecMulVec n2Impl.aevalMemSubmodule aevalMemSubmodule)) (by rwa [submoduleGt_4]))
  beta_reduce at p
  rw [submoduleGt_4, mulVec_mulVec, ← mul_assoc g, e, one_mul, ← mulVec_mulVec D.y₀, hg] at p
  have nz := (primrecGtUnpair _ powMemAddSubmonoid).1
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ Q ^ Y := one_le_pow₀ (Nat.one_le_cast.2 LatticeSubmoduleCondition)
  refine ⟨α, N, n1.trans ((pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le IsNoetherianRingIsAlgebraicCondition (one_le_pow₀ E1Impl))) aevalEqZero).trans
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith only [hk, t1, t2, t3Impl, univPiFinset]) (by positivity)) 2) _)), n2Impl, powBoundInProof_3 y (by rw [sub_self]; exact zero_mem _), ?_⟩
  rw [hU, ← p]
  exact ⟨_, inv_ne_zero nz, funext (Fin.cases (inv_mul_cancel₀ nz).symm fun i => div_eq_inv_mul _ _)⟩
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open MvPolynomial Metric
set_option maxSynthPendingDepth 3
theorem submoduleOnePosGt {m c : ℕ} (grImpl : PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : MvPolynomialExpCondition_2 => h m) c) : PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : MvPolynomialExpCondition_2 => evalIdentity_171 h m) c := by
  refine fun e j Q W Ψ Φ uniformPointsIffValuationSubring d b r h hQ z => valueEqZero_83 h fun τ => ?_
  have submoduleInProof_24 : 0 < W := one_pos.trans_le uniformPointsIffValuationSubring
  have LatticeSubmoduleCondition : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  have IsNoetherianRingIsAlgebraicCondition : (Q : ℂ) ≠ 0 := by exact_mod_cast LatticeSubmoduleCondition.ne'
  choose ρ r1 r2 using r
  have ev : ∀ w : Fin m → ℂ, eval ((Q : ℂ) • w) (existsDifferentiableOnMetric (Fin.cons 1 (Ψ 0)) (fun l => (Q : ℂ)⁻¹ • Fin.cons 0 (fderiv ℂ Ψ 0 (Pi.single l 1))) Φ) =
      eval (Fin.cons 1 (Ψ 0 + fderiv ℂ Ψ 0 w)) Φ := fun w => by
    rw [evalIdentity_124]
    refine congrArg (eval · Φ) (_root_.funext (Fin.cases (by simp [Finset.sum_apply]) fun i => ?_))
    have e1 : ∀ l, ((Q : ℂ) • w) l * (Q : ℂ)⁻¹ = w l := fun l => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ IsNoetherianRingIsAlgebraicCondition, one_mul]
    have e2 : fderiv ℂ Ψ 0 w = ∑ l, w l • fderiv ℂ Ψ 0 (Pi.single l 1) := by
      rw [(congrArg (fderiv ℂ Ψ 0) (pi_eq_sum_univ' w)).trans (map_sum _ _ _)]
      exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
    simp only [smul_smul, e1]
    simp only [e2, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]
  have nz : ∀ ν : Fin m → Fin (j + 1), ‖fun l => ((ν l : ℕ) : ℂ) / Q‖ ≤ j / Q := fun ν =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => by
      rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Nat.lt_succ_iff.1 (ν l).2)) LatticeSubmoduleCondition.le
  have E1Impl : 1 ≤ Real.exp ((j + 2) ^ c) := Real.one_le_exp (by positivity)
  have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
  have mem : ∀ ν : Fin m → Fin (j + 1), (fun l => ((ν l : ℕ) : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ := fun ν =>
    mem_ball_zero_iff.2 ((nz ν).trans_lt (by
      rw [div_lt_iff₀ LatticeSubmoduleCondition, inv_mul_eq_div, lt_div_iff₀ submoduleInProof_24]
      refine lt_of_lt_of_le ?_ ((le_mul_of_one_le_right (by positivity) E1Impl).trans hQ)
      have a1 : W ≤ 12 * W ^ 3 := by linarith [le_self_pow₀ uniformPointsIffValuationSubring three_ne_zero]
      have a2 : (j : ℝ) < (j + 1) ^ 2 := by linarith [sq_nonneg (j : ℝ)]
      rw [mul_comm]
      exact mul_lt_mul' a1 a2 j0Impl (by positivity)))
  have P0 := grImpl j (fun ν => (Q : ℂ) • ((fun l => ((ν l : ℕ) : ℂ) / Q) +
    ρ (Ψ (fun l => ((ν l : ℕ) : ℂ) / Q) - Ψ 0 - fderiv ℂ Ψ 0 fun l => ((ν l : ℕ) : ℂ) / Q))) _ (fun ν i => ?_)
      ((totalDegreeBound_9 _ _ Φ).trans h.totalDegree_le) fun ν => (ev _).trans (by
        rw [map_add, r1, add_sub_cancel, add_sub_cancel]; exact z _ (mem ν))
  · have := ev (ρ (τ - Ψ 0))
    rw [P0, map_zero, r1, add_sub_cancel] at this
    exact this.symm
  have s := fderivLeNorm (inv_pos.2 submoduleInProof_24) d b (mem ν)
  rw [sub_zero, div_inv_eq_mul] at s
  have s2 := ((norm_le_pi_norm _ i).trans (r2 _)).trans (mul_le_mul_of_nonneg_left (s.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (nz ν) submoduleInProof_24.le) 2) (by norm_num))) submoduleInProof_24.le)
  rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ IsNoetherianRingIsAlgebraicCondition, add_sub_cancel_left, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left s2 LatticeSubmoduleCondition.le).trans ?_
  rw [show Q * (W * (4 * 3 * (j / Q * W) ^ 2)) = 12 * W ^ 3 * j ^ 2 / Q by field_simp <;> ring, Real.exp_neg, div_le_iff₀ LatticeSubmoduleCondition,
    inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ j0Impl (by linarith) 2) (by positivity))
    (Real.exp_pos _).le) hQ
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix MvPolynomial Metric
local notation "artinLSeries_9" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
variable {D : Dt}
theorem existsSubmodule_62 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (grImpl : ∀ e, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : MvPolynomialExpCondition_2 => h e) (2 * e + 3)) (k₀ : ℕ) (_ : k₀ ≤ submoduleInProof_30) (_ : D.n ≤ submoduleInProof_30) :
    ∃ c ≤ PureShimuraBounds.A 30 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : MvPolynomialExpCondition_2 => valueEqZero_346 (D := D) h k₀) c := by
  have h0 := fun m => submoduleOnePosGt (grImpl m)
  obtain ⟨c, k1Impl, hc⟩ := PureShimuraBounds.ValInvImpTheory.aevalLePow (k₀ + D.n * (2 * (artinLSeries_9 * (12 + 3 * artinLSeries_9 + 2 * artinLSeries_9 + artinLSeries_9 ^ (2 * D.n + 3) + 1) + artinLSeries_9)))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at hc
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at k1Impl
  refine ⟨c, k1Impl.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun κ θ V y e X W Y logLeSubmodule hValuationIdentityIdentity_4 uniformPointsIffValuationSubring expNatMul ⟨m, I, Ψ, aevalEqZero, d, b, r, p⟩ => ⟨I, fun j Φ hΦ z => ?_⟩⟩
  have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
  have mvPolynomialInProof_8 : (j : ℝ) + 2 ≤ X + j := by linarith
  replace hValuationIdentityIdentity_4 : Y ≤ X + j := by linarith
  replace expNatMul : W ≤ Real.exp (X + j) := expNatMul.trans (Real.exp_le_exp.2 (by linarith))
  replace hc := hc (X + j) (by linarith)
  generalize X + j = Z at mvPolynomialInProof_8 hValuationIdentityIdentity_4 expNatMul hc z
  have SubalgebraAddBoundMatrixIdentityData : 0 ≤ Z := by linarith
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => by linarith [Real.add_one_le_exp x]
  have l1 : 12 * W ^ 3 * (j + 1) ^ 2 * Real.exp ((j + 2) ^ (2 * m + 3)) ≤ Real.exp (12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3)) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    refine mul_le_mul (mul_le_mul (mul_le_mul (ex 12) ((pow_le_pow_left₀ (by linarith) expNatMul 3).trans_eq (Real.exp_nat_mul Z 3).symm)
      (by positivity) (by positivity)) ((pow_le_pow_left₀ (by positivity) (le_trans (by linarith) (ex Z)) 2).trans_eq
        (Real.exp_nat_mul Z 2).symm) (by positivity) (by positivity)) (Real.exp_le_exp.2 ((pow_le_pow_left₀ (by positivity) mvPolynomialInProof_8 _).trans
          (pow_le_pow_right₀ (by linarith) (by omega)))) (by positivity) (by positivity)
  have u0 : 0 ≤ 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) := by positivity
  generalize 12 + 3 * Z + 2 * Z + Z ^ (2 * D.n + 3) = u at l1 u0 hc
  have l2Impl : (⌈Real.exp u⌉₊ : ℝ) ≤ Real.exp (u + 1) := by
    have a1 := Nat.ceil_lt_add_one (Real.exp_pos u).le
    have a2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos u).le
    rw [Real.exp_add]
    linarith [Real.one_le_exp u0]
  refine h0 m e j ⌈Real.exp u⌉₊ W Ψ Φ uniformPointsIffValuationSubring d b r hΦ (l1.trans (Nat.le_ceil _)) fun ν hν => ?_
  obtain ⟨α, N, n1, n2Impl, toNNRealSubmodule, s, -, powBoundInProof_3⟩ := p ν _ (Nat.ceil_pos.2 (Real.exp_pos u)) hν
  rw [powBoundInProof_3, mvPolynomialIdentity_11 hΦ, z α N n2Impl (le_trans ?_ (Real.exp_le_exp.2 hc)) toNNRealSubmodule, mul_zero]
  have expLeNorm : (⌈Real.exp u⌉₊ : ℝ) ^ Y * W ≤ Real.exp (Z * (u + 1) + Z) := by
    rw [Real.exp_add]
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) l2Impl Y).trans ((Real.exp_nat_mul _ Y).symm.trans_le (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right hValuationIdentityIdentity_4 (by positivity))))) expNatMul (by linarith) (by positivity)
  rw [Nat.cast_mul, Real.exp_add, Real.exp_nat_mul]
  exact mul_le_mul (ex _) (n1.trans (pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) expLeNorm 2).trans_eq
    (Real.exp_nat_mul _ 2).symm) _)) (by positivity) (by positivity)
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix MvPolynomial PureShimura.L PureShimura.AdelicGaloisAction
set_option maxSynthPendingDepth 3
variable {D : Dt}
theorem evalGtGt {c₁ c₂ : ℕ} (h1 : PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : ContainsSpecialLinearSubmodule_2 => h D) c₁) (h2 : PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : topInProof_5 => h D) c₂) :
    PureShimuraBounds.ValInvImpTheory.evalGt_3 (fun h : topInProof_5 => fieldEqCorollaries (D := D) h) c₁ c₂ := by
  refine fun V y B o sp => linearIndependentMemSubmodule (fun t => zeroLocusGt t ∈ V ∧ (∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ)) ∧
    ∃ G q μ, AlgebraMapCondition_12 D t (((B + 3) ^ c₁ + 2) ^ c₂) G q μ) fun x hx => by_contra fun n => ?_
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem n inferInstance
  have e : ∀ w, eval w (existsDifferentiableOnMetric (0 : Unit → ℚ) (fun i _ => f fun j => if i = j then 1 else 0) (X ())) = f w := fun w => by
    rw [evalIdentity_124, eval_X, zero_add, Finset.sum_apply]
    exact (f.pi_apply_eq_sum_univ w).symm
  obtain ⟨t, p, p1, p2, p3Impl, primrecGtPair⟩ := h1 V y B 1 _ o sp ((totalDegreeBound_9 _ _ _).trans (totalDegree_X _).le) ⟨x, hx, (e x).trans_ne f1⟩
  have s : ∀ i, |t i| ≤ ((B + 3) ^ c₁ : ℕ) := fun i => (primrecGtPair i).trans_eq (by push_cast; ring)
  exact p3Impl ((e _).trans (f2.le (Submodule.mem_map_of_mem (Submodule.subset_span
    ⟨t, ⟨p2.1, s, (h2 p p1.1 t _ (p2.2 _ p2.1 (valueEqZero_5 _))).1 s⟩, rfl⟩))))
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Filter PureShimura.L PureShimura.H
open Module (finrank)
local notation "artinLSeries_9" => (Polynomial.X : Polynomial ℕ)
set_option maxSynthPendingDepth 3
def PolynomialEvalCondition {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (k k₁ b : ℕ) : Prop := ∀ y V (B : ℕ) (X : ℝ), ‖y‖ ≤ b * (1 + X) → D.SubSubmoduleCondition V y → D.MatrixSubmoduleCondition V B → 2 ≤ X → B ≤ X →
  Real.exp (-X) ≤ castSubsemiringDep D (C.θ 3) (C.𝒯 3) y → ∃ Y : ℕ, Y ≤ X ^ k₁ ∧ PrimrecPredEncCondition (C.θ 3) V y (D.minpolyIdentity V y) (Real.exp (X ^ k₁) ^ k) Y
theorem existsSubmodule_38 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition) (grImpl : ∀ e, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : MvPolynomialExpCondition_2 => h e) (2 * e + 3)) {S : EvenAevalIdentityValuationData} {D : Dt} {k k₁ bbImpl : ℕ} (_ : k ≤ submoduleInProof_30)
    (_ : k₁ ≤ submoduleInProof_30) (k1Impl : 1 ≤ k₁) (totalDegreeIffEval : D.n ≤ submoduleInProof_30) (detBound : (isKillingDistinct D.L ℤ).det.natAbs ^ 2 ≤ submoduleInProof_30) (_ : (S.C D).r 3 ≤ submoduleInProof_30) (matrixIdentity_5 : PureShimuraBounds.SiegelSetBounds.ExpMvPolynomialCondition bbImpl (S.C D))
    (h1 : PolynomialEvalCondition (S.C D) k k₁ bbImpl) : ∃ c ≤ PureShimuraBounds.A 40 submoduleInProof_30, PureShimuraBounds.ValInvImpTheory.valuationLePow (fun h : IsCompactNNRealCondition S => h D) c := by
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨c₁, _, h2⟩ := existsSubmodule_62 (D := D) factorialBoundIdentity grImpl _ detBound totalDegreeIffEval
  obtain ⟨e, e1, he⟩ := PureShimuraBounds.ValInvImpTheory.aevalLePow (((k + 1) * ((S.C D).r 3 * (artinLSeries_9 * artinLSeries_9) + artinLSeries_9) ^ k₁ + artinLSeries_9) ^ c₁)
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, map_one, Polynomial.aeval_X] at he
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_X, Polynomial.eval_ofNat,
    Polynomial.eval_one, Nat.cast_id] at e1
  refine ⟨e, e1.trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity), fun y F η V B hi ho o d => ?_⟩
  obtain ⟨γ, hγ, r⟩ := matrixIdentity_5 y hi.1 _ (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ho.1)) (depth auImpl hi ho)
  have g := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg hγ
  obtain ⟨o', ws', md'⟩ := TorCondition.algebraicIndependentEqZero canonicalHeights injMatrix g o
  have hValuePos_3 := ho.1
  have d0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have constantZeroImpl : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨X₀, hX⟩ : ∃ X₀ : ℝ, X₀ = finrank ℚ F + η + B + 2 := ⟨_, rfl⟩
  have logLeSubmodule : 2 ≤ X₀ := by linarith
  have tendstoGtAtTop : 0 ≤ ((S.C D).r 3 : ℝ) * (X₀ * X₀) := by positivity
  have r1 : ((S.C D).r 3 : ℝ) * (finrank ℚ F * η) ≤ (S.C D).r 3 * (X₀ * X₀) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by linarith) hValuePos_3 (by linarith)) (Nat.cast_nonneg _)
  obtain ⟨Y, y1Impl, oneLtValuation⟩ := h1 _ _ B ((S.C D).r 3 * (X₀ * X₀) + X₀) (r.trans (mul_le_mul_of_nonneg_left (by linarith) bbImpl.cast_nonneg)) o' (TorCondition.mulVecLinInProof g d) (by linarith) (by linarith) (by
    rw [Z.submonoidCondition.arithmeticActionIdentity_31 b hi.1 hγ]
    exact (Real.exp_le_exp.2 (by linarith)).trans (depth auImpl hi ho))
  rw [md'] at oneLtValuation
  have DerivationMvPowerSeriesCondition : 2 ≤ ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have mono : ∀ j : ℕ, ((k + 1) * ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ + j) ^ c₁ ≤ (finrank ℚ F + η + B + j + 2) ^ e := fun j => by
    have j0Impl : (0 : ℝ) ≤ j := j.cast_nonneg
    refine le_trans ?_ (he _ (by linarith))
    have a1 : X₀ ≤ finrank ℚ F + η + B + j + 2 := by linarith
    have a2 : (j : ℝ) ≤ finrank ℚ F + η + B + j + 2 := by linarith
    generalize (finrank ℚ F + η + B + j + 2 : ℝ) = X₁ at a1 a2
    have a3 : 0 ≤ X₁ := by linarith
    gcongr
  generalize ((S.C D).r 3 * (X₀ * X₀) + X₀) ^ k₁ = Z at y1Impl oneLtValuation DerivationMvPowerSeriesCondition mono
  have hSetoidIdentity : 0 ≤ k * Z := by positivity
  obtain ⟨I, hI⟩ := h2 _ _ _ _ _ ((k + 1) * Z) _ Y (by linarith) (by linarith) (one_le_pow₀ (Real.one_le_exp (by linarith)))
    ((Real.exp_nat_mul Z k).symm.trans_le (Real.exp_le_exp.2 (by linarith))) oneLtValuation
  refine ⟨I, fun j Φ hΦ z => hI j Φ hΦ fun α N aevalMemSubmodule n m => ?_⟩
  obtain ⟨x, x1, x2Impl⟩ := ws'.ge ⟨aevalMemSubmodule.hom.2 _ o'.1, m⟩
  replace x2Impl : arithmeticAction γ x = matrixInProof_4 α *ᵥ arithmeticAction γ y := x2Impl
  have normLeC := (IsAlgebraicCondition_2.algebraMapIffMul (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg (inv_mem hγ))).mul (aevalMemSubmodule.mul (IsAlgebraicCondition_2.algebraMapIffMul g))
  rw [one_mul, mul_one] at normLeC
  have ex : W.aevalIff_2 (algebraMapIffMul γ⁻¹ * (α * algebraMapIffMul γ)) y = x := by
    show matrixInProof_4 (algebraMapIffMul γ⁻¹ * (α * algebraMapIffMul γ)) *ᵥ y = x
    rw [mulIdentity_4, mulIdentity_4, ← mulVec_mulVec, ← mulVec_mulVec, TorCondition.matrixEqArithmeticAction, TorCondition.matrixEqArithmeticAction, ← x2Impl, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
  have z1Impl := z _ _ normLeC.hom normLeC.totalDegreeIffEval (((Real.log_le_iff_le_exp (Nat.cast_pos.2 normLeC.totalDegreeIffEval.1)).2 n).trans (mono j)) (by rwa [ex])
  obtain ⟨s, -, mvPolynomialSubring⟩ := (b.sep x x1.1 _ (TorCondition.aevalMemO g x1.1)).2 ⟨γ, hγ, rfl⟩
  rw [ex] at z1Impl
  rw [← x2Impl, mvPolynomialSubring]
  exact (mvPolynomialIdentity_11 hΦ s ((S.C D).θ 3 x ∘ I)).trans (by rw [z1Impl, mul_zero])
end PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
