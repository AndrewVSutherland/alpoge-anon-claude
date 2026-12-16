import P.PureShimuraVarieties.HermitianSymmetricDomains.RatFuncSubmodule
import P.PureShimuraVarieties.DerivativeEstimates.NormLeFactorial
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.ConnectedComponentInSubsetReplace

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.SpecialClosureComplexity.PrimrecPredEncCondition
open Matrix Complex Metric PureShimura.L PureShimura.Z.submonoidCondition
open PureShimura.AutomorphicForms (StarCastGtCondition)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.InvariantKernel (matrixInProof_8)
open SiegelModularVarieties.F (totalDegreeEqAeval)
variable {D : Dt}

def PrimrecPredEncCondition {κ : Type} (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) (V : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) (e : ℕ) (W : ℝ) (Y : ℕ) : Prop :=
  ∃ (m : ℕ) (I : Fin (e + 1) → κ) (Ψ : (Fin m → ℂ) → Fin e → ℂ), m ≤ D.n ∧ DifferentiableOn ℂ Ψ (ball 0 W⁻¹) ∧
    (∀ z ∈ ball (0 : Fin m → ℂ) W⁻¹, ‖Ψ z‖ ≤ 3) ∧ (∀ τ, ∃ c, fderiv ℂ Ψ 0 c = τ ∧ ‖c‖ ≤ W * ‖τ‖) ∧
    ∀ (ν : Fin m → ℕ) (Q : ℕ), 0 < Q → (fun l => (ν l : ℂ) / Q) ∈ ball (0 : Fin m → ℂ) W⁻¹ → ∃ (α : FlipCondition D.n ℚ) (N : ℕ),
      (N : ℝ) ≤ ((Q ^ Y * W) ^ 2) ^ D.n ∧ IsAlgebraicCondition_2 D N α ∧ matrixInProof_4 α *ᵥ y - y ∈ submoduleInProof_2 V ∧
        SiegelModularVarieties.IdealIndRenameBindData (θ (matrixInProof_4 α *ᵥ y) ∘ I) (Fin.cons 1 (Ψ fun l => (ν l : ℂ) / Q))

theorem IsAlgebraicCondition_2.aevalMemSubmodule {N : ℕ} {α : FlipCondition D.n ℚ} (h : IsAlgebraicCondition_2 D N α) : StarCastGtCondition D (matrixInProof_4 α) := by
  have := h.det.isUnit.map (Rat.castHom ℝ)
  rw [RingHom.map_det] at this
  exact ⟨⟨this, matrixIdentity_14 h.hom⟩, h.hom.2⟩
theorem imLmEqReLm {n m : ℕ} {V : CoeffConstantZeroCondition n} {a : Fin m → MatrixMvPolynomialCondition n ℤ} {E : ℝ} (E1Impl : 1 ≤ E) (aevalEqZero : m ≤ n) (b : ∀ l i, |(a l i : ℝ)| ≤ E)
    (li : LinearIndependent ℚ fun l => zeroLocusGt (a l)) (sp : V ≤ Submodule.span ℚ (Set.range fun l => zeroLocusGt (a l))) {μ : Fin m → ℕ}
    (valueNeZero_2 : ∀ l, 0 < μ l) {ξ : MatrixMvPolynomialCondition n ℂ} (h : ξ ∈ integralBound V) : ∃ w : Fin m → ℂ, (∑ l, (w l * μ l) • fun i => (a l i : ℂ)) = ξ ∧
      ‖w‖ ≤ n * (n.factorial * E ^ n) * ‖ξ‖ := by
  have le : integralBound V ≤ Submodule.span ℂ (Set.range fun l i => (a l i : ℂ)) := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp hx)
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => r l, funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt, Finset.sum_apply]⟩)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (le h)
  refine ⟨fun l => c l / μ l, Finset.sum_congr rfl fun l _ => by rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (valueNeZero_2 l).ne')],
    le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).2 fun l => ?_) ((normLeFactorial_3 a E1Impl b li c).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.2 aevalEqZero) (mul_le_mul (Nat.cast_le.2 (Nat.factorial_le aevalEqZero)) (pow_le_pow_right₀ E1Impl aevalEqZero) (by positivity)
        (by positivity)) (by positivity) (by positivity)) (norm_nonneg _)))⟩
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (valueNeZero_2 l))).trans (norm_le_pi_norm c l)

open Polynomial in
theorem existsMvPolynomialSingle (c : MatrixIsOpenConvexIsConnectedData D) : ∃ k : ℕ, ∀ (κ : Type) [Fintype κ] (θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ) V y (E : ℝ) (Y m : ℕ) (a : Fin m → MatrixMvPolynomialCondition D.n ℤ),
    2 ≤ E → D.SubSubmoduleCondition V y → 1 + ‖y‖ ≤ E → Y + 1 ≤ E → m ≤ D.n →
    (∀ l, zeroLocusGt (a l) ∈ V ∧ (∀ i, |(a l i : ℝ)| ≤ E) ∧ ∃ G q μ, AlgebraMapCondition_12 D (a l) Y G q μ) → LinearIndependent ℚ (fun l => zeroLocusGt (a l)) →
    V ≤ Submodule.span ℚ (Set.range fun l => zeroLocusGt (a l)) → (∀ t, StarCastGtCondition D t → t *ᵥ D.y₀ = y → ∃ (i₀ : κ) (I : Fin c.N → κ),
      AnalyticOnNhd ℂ (fun v => totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v) ∘ I) (ball (c.cd D.y₀) E⁻¹) ∧
      (∀ v ∈ ball (c.cd D.y₀) E⁻¹, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      E⁻¹ ≤ ‖(fderiv ℂ (fun v => totalDegreeEqAeval θ i₀ (t *ᵥ c.pt v) ∘ I) (c.cd D.y₀)).det‖) → PrimrecPredEncCondition θ V y (D.minpolyIdentity V y) (E ^ k) Y := by
  obtain ⟨Φ, T, ε, K, ε0, K0, fderivInProof_4, hFderiv_3, hFiniteIUnionIdentity, hFderiv_4⟩ := ofRealIdentity_14 c
  obtain ⟨S, hS⟩ := AutomorphicForms.P.sqrtBound (D := D)
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin D.n × Fin c.N => ‖c.B p.1 p.2‖
  obtain ⟨k, hk⟩ := evalLePow_4 (4 * X ^ 2 + 2 * (C (D.n : ℝ) * (C |S| * X) * (C (D.n : ℝ) * (C (D.n : ℝ) * (2 * X ^ 2) + 1) ^ D.n * (C |S| * X))) *
    (4 * X ^ 2) * (C ε⁻¹ + C K * X) + C (D.n : ℝ) * (C (D.n.factorial : ℝ) * X ^ D.n) * (C (D.n : ℝ) * (C |S| * X) * (C (c.N : ℝ) * C |B| *
      (X * (C (c.N : ℝ) * (C (c.N.factorial : ℝ) * (6 * X) ^ c.N) * C (D.n : ℝ))))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at hk
  refine ⟨k, fun κ _ θ V y E Y m a E2 h y1Impl hMap_4 aevalEqZero ha li sp hu => ?_⟩
  replace hk := hk E E2
  have E1Impl : 1 ≤ E := one_le_two.trans E2
  have subalgebraInProof_4 : 0 < E := one_pos.trans_le E1Impl
  have submoduleInProof_24 : 0 < E ^ k := pow_pos subalgebraInProof_4 k
  generalize E ^ k = W at hk submoduleInProof_24 ⊢
  obtain ⟨g, g', aevalMemSubmodule, ra', e, hg⟩ := mulIdentity_64 h.1
  have e' := mul_eq_one_comm.1 e
  have gb : ∀ i j, ‖g.map ofReal i j‖ ≤ |S| * E ∧ ‖g'.map ofReal i j‖ ≤ |S| * E := fun i j => by
    have s := hS g aevalMemSubmodule.1 i j
    have t := mul_le_mul (le_abs_self S) y1Impl (by positivity) (abs_nonneg S)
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
  generalize D.n * (|S| * E) * (D.n * (D.n * (2 * E ^ 2) + 1) ^ D.n * (|S| * E)) = R at frameIsForm hk intermediateFieldFrame
  obtain ⟨i₀, I₀, u1, primrecGtUnpair, wittVector⟩ := hu g aevalMemSubmodule hg
  obtain ⟨U, hU⟩ : ∃ U, U = fun v => totalDegreeEqAeval θ i₀ (g *ᵥ c.pt v) ∘ I₀ := ⟨_, rfl⟩
  rw [← hU] at u1 wittVector
  have ub : ∀ v ∈ ball (c.cd D.y₀) E⁻¹, ‖U v‖ ≤ 3 := fun v hvImpl => (pi_norm_le_iff_of_nonneg zero_le_three).2 fun i => by
    rw [hU]; exact (norm_le_pi_norm (totalDegreeEqAeval θ i₀ (g *ᵥ c.pt v)) (I₀ i)).trans (primrecGtUnpair v hvImpl).2
  have t1 : 0 ≤ E ^ 2 := by positivity
  have t2 : 0 ≤ 2 * R * (4 * E ^ 2) * ε⁻¹ := by positivity
  have t3Impl : 0 ≤ K * (2 * R * (4 * E ^ 2)) * E := by positivity
  obtain ⟨J, hJImpl⟩ : ∃ J : ℝ, J = D.n * (|S| * E) * (c.N * |B| * (E * (c.N * (c.N.factorial * (6 * E) ^ c.N)))) := ⟨_, rfl⟩
  have J0Impl : 0 ≤ J := by rw [hJImpl]; positivity
  have univPiFinset : 0 ≤ D.n * (D.n.factorial * E ^ D.n) * (J * D.n) := by positivity
  replace hk : 4 * E ^ 2 + 2 * R * (4 * E ^ 2) * ε⁻¹ + K * (2 * R * (4 * E ^ 2)) * E + D.n * (D.n.factorial * E ^ D.n) * (J * D.n) ≤ W :=
    le_of_eq_of_le (by rw [hJImpl]; ring) hk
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
    have b2Impl := normLeCard_2 (abs_nonneg B) (fun i j => (hB (i, j)).trans (le_abs_self B)) (T (g'.map ofReal *ᵥ ξ))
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
