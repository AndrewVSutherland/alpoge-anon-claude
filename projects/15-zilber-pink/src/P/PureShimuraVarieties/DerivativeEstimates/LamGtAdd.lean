import P.PureShimuraVarieties.PolydiscPointCounting.Monotone
import P.PureShimuraBounds.ZariskiClosureBounds.AffineHeight
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory
open Matrix MvPolynomial PureShimura PureShimura.Dt PolydiscPointCounting Filter Topology
variable {D : Dt} {r b : ℕ}

theorem evalLeUniv_2 {Q : MvPolynomial (Fin r) ℂ} {x : V r} (h : matrixInProof_9 b Q) (l : ‖x‖ ≤ 1) : ‖eval x Q‖ ≤ ((b + 1) ^ r * (b + 1) : ℕ) := by
  classical
  have c : Q.support.card ≤ (b + 1) ^ r := (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (b + 1)) (⇑)
    (fun m u => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2
      ((monomial_le_degreeOf i u).trans ((degreeOf_le_totalDegree _ _).trans h.1)))) DFunLike.coe_injective.injOn).trans_eq (by simp)
  rw [eval_eq, Nat.cast_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((b + 1 : ℕ) : ℝ) fun m _ => ?_).trans
    ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (Nat.cast_nonneg _))))
  rw [norm_mul, norm_prod, Nat.cast_succ]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm x i).trans l)))).trans (K.ForAllDataInProof.denIsIntegral b _ (h.2 m)).1
theorem fderivIdentity_15 (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {θ : MatrixMvPolynomialCondition D.n ℝ → V r} (m : ∀ i, D.OpensDifferentiableAtToMulData (θ · i)) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) (I : Fin c.N → Fin r) :
    AdelicGaloisAction.pderivDivisibility c (fun l x => θ x ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) y =
      θ y i ^ (c.N + 1) * (fderiv ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ i (c.pt v) ∘ I) (c.cd y)).det := by
  obtain ⟨a, e, -⟩ := c.bij.2 y u
  have d := fun l => ((AutomorphicForms.P.pullIff c).1 (m l)).differentiableAt (c.op.1.mem_nhds a)
  have h' : θ (c.pt (c.cd y)) i ≠ 0 := e.symm ▸ h
  have n := (d i).continuousAt.eventually_ne h'
  have d' : ∀ l, DifferentiableAt ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ i (c.pt v) l) (c.cd y) := fun l => (d l).mul ((d i).inv h')
  have k := MonodromyFramework.ExistsGtDetOneAddMulCommTheory.consEqSucc (x' := fun l => θ y ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (M := 1) (s := θ y i)
    (x := fun l => SiegelModularVarieties.F.totalDegreeEqAeval θ i y ((Fin.cons i I : Fin (c.N + 1) → Fin r) l))
    (l' := fun l => fderiv ℂ (fun v => θ (c.pt v) ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (c.cd y))
    (l := fun l => fderiv ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ i (c.pt v) ((Fin.cons i I : Fin (c.N + 1) → Fin r) l)) (c.cd y))
    (μ := fderiv ℂ (fun v => θ (c.pt v) i) (c.cd y)) (fun l => (mul_div_cancel₀ _ h).symm) fun l w => by
      rw [one_mulVec, EventuallyEq.fderiv_eq (n.mono fun v q => (mul_div_cancel₀ _ q).symm)]
      refine (congrArg (· w) ((d i).hasFDerivAt.mul (d' _).hasFDerivAt).fderiv).trans ?_
      rw [e]; rfl
  rw [det_one, mul_one] at k
  refine k.trans (congrArg _ ?_)
  have z : fderiv ℂ (fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ i (c.pt v) i) (c.cd y) = 0 :=
    (EventuallyEq.fderiv_eq (n.mono fun v q => div_self q)).trans (fderiv_const_apply 1)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => mul_eq_zero_of_left (mul_eq_zero_of_right _
    (by exact congrArg (· (Pi.single p 1)) z)) _, add_zero, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (hasFDerivAt_pi.2 fun l => (d' (I l)).hasFDerivAt : HasFDerivAt (fun v => SiegelModularVarieties.F.totalDegreeEqAeval θ i (c.pt v) ∘ I) _ _).fderiv]
  exact (congrArg (· * _) ((one_mul _).trans (div_self h))).trans ((one_mul _).trans (congrArg det (Matrix.ext fun p q => by
    rw [LinearMap.toMatrix'_apply]; rfl)))

theorem lamGtAdd_2 : MvPolynomialContainsSpecialLinear_3 := fun D C c R b k t Q B l r1 k1Impl y1Impl c1 n1 evalInProof lo h => by
  have MatrixDetCondition := (C.base 3 three_pos dvd_rfl).1
  replace B : ContainsSpecialLinearImpl b := B.trans l
  obtain ⟨i, i1Impl⟩ : ∃ i, ‖C.θ 3 D.y₀ i‖ = 1 := by
    by_contra! q
    exact ((pi_norm_lt_iff one_pos).2 fun i => ((norm_le_pi_norm _ i).trans n1.le).lt_of_ne (q i)).ne n1
  have i0 := norm_ne_zero_iff.1 (i1Impl.trans_ne one_ne_zero)
  have := evalInProof c c1 D.y₀ ⟨AutomorphicForms.P.mvPolynomialEqSum, y1Impl⟩ 1 i ⟨⟨by simp, fun x => by simp⟩, fun y u => by rwa [one_mulVec]⟩
  simp only [one_mulVec] at this
  obtain ⟨I, q⟩ := this (fun l => by rw [SiegelModularVarieties.F.totalDegreeEqAeval, norm_div, i1Impl, div_one]; exact (norm_le_pi_norm _ l).trans n1.le) i0
  obtain ⟨p, e⟩ := h (Fin.cons i I)
  replace e := congrArg norm e
  rw [matrixSingle, fderivIdentity_15 c (fun l => (MatrixDetCondition.differentiableAtGtTop l).1) AutomorphicForms.P.mvPolynomialEqSum i0, norm_pow, norm_mul, norm_pow, i1Impl, one_pow, one_mul, norm_mul] at e
  have b0Impl : (0 : ℝ) < b := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)
  have w : ((3 ^ (b * (1 + b)) * b : ℕ) : ℝ)⁻¹ ≤ SiegelSetBounds.mvPolynomialInProof_20 C D.y₀ / b := by
    rw [Nat.cast_mul, mul_inv, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right (le_trans ?_ (lo _ AutomorphicForms.P.mvPolynomialEqSum)) b0Impl.le
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 (show _ ≤ ((b * (1 + b) : ℕ) : ℝ) * 1 by
      push_cast; nlinarith [(Nat.cast_le (α := ℝ)).2 l])).trans ?_)
    rw [Real.exp_nat_mul, Nat.cast_pow]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
  have v := ((pow_le_pow_left₀ (by positivity) ((pow_le_pow_left₀ (by positivity) w b).trans q) k).trans_eq e).trans
    (mul_le_mul_of_nonneg_left (evalLeUniv_2 p n1.le) (norm_nonneg t))
  have o : ∀ {j}, 1 ≤ A j b := ValInvImpTheory.coeffEqSupport B (by decide)
  have s : ∀ {j}, b ≤ A j b := ValInvImpTheory.powIdentity_2 le_rfl
  rw [← pow_mul, inv_pow, ← Nat.cast_pow, inv_le_iff_one_le_mul₀ (Nat.cast_pos.2 (by have := Nat.cast_pos.1 b0Impl; positivity)),
    mul_assoc, mul_comm, ← Nat.cast_mul] at v
  exact v.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.ad B s o) (ValInvImpTheory.powIdentity_2 r1)) (ValInvImpTheory.ad B s o))
    (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.coeffEqSupport B (by decide)) (ValInvImpTheory.evalGtIdentity B s (ValInvImpTheory.ad B o s))) s) (ValInvImpTheory.evalGtIdentity B s (ValInvImpTheory.powIdentity_2 k1Impl))))) (norm_nonneg t))

end PureShimuraBounds.AppendBijTheory
