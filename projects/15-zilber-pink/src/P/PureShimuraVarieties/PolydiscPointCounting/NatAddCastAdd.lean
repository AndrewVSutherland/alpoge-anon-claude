import P.PureShimuraVarieties.PolydiscPointCounting.Monotone
import P.PureShimuraVarieties.GaloisActionOnPoints.VanishingIdealEqIdeal
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn
import P.MixedShimuraVarieties.MixedShimuraData.ToBlocksFromBlocksN

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AppendBijTheory.RelativeInequalityAt
open Matrix MvPolynomial PureShimura PureShimura.Dt PolydiscPointCounting Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
variable {D : Dt} {r r' s b b' M : ℕ} {ζ : V s}

def finrankEqProd (i : Fin r) (x : V r) : V r := (x i)⁻¹ • x
theorem oneIdentity_463 {i : Fin r} {x : V r} (h : x i ≠ 0) : finrankEqProd i x i = 1 := inv_mul_cancel₀ h
theorem smulSmulSmulApplyNe {i : Fin r} {x x' : V r} (h : IdealIndRenameBindData x x') : finrankEqProd i x' = finrankEqProd i x ∧ (x i ≠ 0 → x' i ≠ 0) := by
  obtain ⟨t, t0, rfl⟩ := h
  exact ⟨by rw [finrankEqProd, finrankEqProd, smul_smul, Pi.smul_apply, smul_eq_mul, _root_.mul_inv_rev, inv_mul_cancel_right₀ t0], mul_ne_zero t0⟩
theorem resInProof_10 {i : Fin r} {x : V r} {t : ℂ} (h : (t • x) i = 1) : finrankEqProd i x = t • x ∧ x i ≠ 0 :=
  ⟨congrArg (· • x) (eq_inv_of_mul_eq_one_left h).symm, right_ne_zero_of_mul_eq_one h⟩
theorem analyticAtDistinct (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {θ : MatrixMvPolynomialCondition D.n ℝ → V r} (m : ∀ l, (θ · l) ∈ D.castGtDet) {y} (u : y ∈ D.X) {i} (h : θ y i ≠ 0) :
    (∀ᶠ v in 𝓝 (c.cd y), θ (c.pt v) i ≠ 0) ∧ ∀ l, AnalyticAt ℂ (fun v => finrankEqProd i (θ (c.pt v)) l) (c.cd y) := by
  have a := fun l => ((minpolyIdentity D c).choose_spec.2.2.2 _).1 (m l).1 _ (c.bij.2 y u).1
  rw [← (c.bij.2 y u).2.1] at h
  exact ⟨(a i).continuousAt.eventually_ne h, fun l => ((a i).inv h).mul (a l)⟩
theorem wBound_9 {x w : ℝ} {c : ℕ} (l : c ≤ b) (b1Impl : 1 ≤ b) (x0 : 0 ≤ x) (h : w ≤ c * (1 + x)) : w ≤ finrankEqSubmodule b x :=
  have : (1 : ℝ) ≤ b := Nat.one_le_cast.2 b1Impl
  (h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity))).trans (le_self_pow₀ (by nlinarith) (by omega))

variable (θ : MatrixMvPolynomialCondition D.n ℝ → V r) (θ' : MatrixMvPolynomialCondition D.n ℝ → V r') (i : Fin r) (i' : Fin r') (h : Fin 2 → MvPolynomial (Fin r) ℂ)
def idealMvPowerSeries : Set (MatrixMvPolynomialCondition D.n ℝ) := {y ∈ D.X | θ y i ≠ 0 ∧ θ' y i' ≠ 0 ∧ ∀ m, eval (finrankEqProd i (θ y)) (h m) ≠ 0}
def ψ (y : MatrixMvPolynomialCondition D.n ℝ) : V (2 + (r + r')) :=
  Fin.append (fun m => (eval (finrankEqProd i (θ y)) (h m))⁻¹) (Fin.append (finrankEqProd i (θ y)) (finrankEqProd i' (θ' y)))
variable {θ θ' i i' h}
theorem castAddEqEval (y m) : ψ θ θ' i i' h y (Fin.castAdd _ m) = (eval (finrankEqProd i (θ y)) (h m))⁻¹ := Fin.append_left ..
theorem natAddEqAppend (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 l) = Fin.append (finrankEqProd i (θ y)) (finrankEqProd i' (θ' y)) l := Fin.append_right _ _ l
theorem natAddIdentity (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.castAdd _ l)) = finrankEqProd i (θ y) l := (Fin.append_right ..).trans (Fin.append_left ..)
theorem natAddIdentity_2 (y l) : ψ θ θ' i i' h y (Fin.natAdd 2 (Fin.natAdd _ l)) = finrankEqProd i' (θ' y) l := (Fin.append_right ..).trans (Fin.append_right ..)

theorem ac (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {𝒯 finiteSet} (B : D.Base 3 θ 𝒯) (B' : D.Base M θ' finiteSet) (M3Impl : 3 ∣ M) (l : 2 + (r + r') ≤ b')
    (l' : b + 1 + 1 + 1 ≤ b') (z : ∀ m, MvPolynomialAevalCondition_8 ζ (b + 1) (h m)) (g : EvalMatrixSingleCondition ζ b {p | ∃ u u', MatrixCardCondition D.X θ θ' (u, u') ∧ p = Fin.append u u'})
    (n : ∀ y ∈ idealMvPowerSeries θ θ' i i' h, ∃ γ ∈ D.subMembership M, ‖arithmeticAction γ y‖ ≤ finrankEqSubmodule b' ‖ψ θ θ' i i' h y‖) : castInProof_2 D M θ' ζ b' (idealMvPowerSeries θ θ' i i' h) (ψ θ θ' i i' h) := by
  refine ⟨⟨l, fun y ⟨u, v, v', w⟩ => ?_⟩, fun γ a y ⟨u, v, v', w⟩ => ?_, ⟨fun k => Fin.natAdd 2 (Fin.natAdd _ k), fun y u =>
    ⟨_, u.2.2.1, fun k => by rw [natAddIdentity_2]; exact (mul_inv_cancel_left₀ u.2.2.1 _).symm⟩⟩, fun y ⟨u, v, v', w⟩ p e => ?_, n⟩
  · obtain ⟨a1, a2⟩ := analyticAtDistinct minpolyIdentity c B.differentiableAtGtTop u v
    obtain ⟨a3, a4Impl⟩ := analyticAtDistinct minpolyIdentity c B'.differentiableAtGtTop u v'
    have ackBound_2 : ∀ m, AnalyticAt ℂ (fun x => eval (finrankEqProd i (θ (c.pt x))) (h m)) (c.cd y) := fun m => .aeval_mvPolynomial a2 _
    rw [← (c.bij.2 y u).2.1] at w
    refine ⟨u, Eventually.and self_mem_nhdsWithin ((GaloisActionOnPoints.Ab.iffMinpolyRootSet c u).2 (a1.and (a3.and (eventually_all.2 fun m =>
      (ackBound_2 m).continuousAt.eventually_ne (w m))))), fun k => (GaloisActionOnPoints.Ab.analyticAtIff c u).2 ?_⟩
    refine Fin.addCases (fun m => ?_) (Fin.addCases (fun k => ?_) fun k => ?_) k
    · simp only [castAddEqEval]; exact (ackBound_2 m).inv (w m)
    · simp only [natAddIdentity]; exact a2 k
    · simp only [natAddIdentity_2]; exact a4Impl k
  · have m : arithmeticAction γ y ∈ D.X := (((lv D M).1 γ).1 a).1.2.le ⟨y, u, rfl⟩
    obtain ⟨e, f⟩ := smulSmulSmulApplyNe (i := i) ((B.sep y u _ m).2 ⟨γ, AdelicGaloisAction.subMembershipLePow M3Impl a, rfl⟩)
    obtain ⟨e', f'⟩ := smulSmulSmulApplyNe (i := i') ((B'.sep y u _ m).2 ⟨γ, a, rfl⟩)
    exact ⟨⟨m, f v, f' v', e ▸ w⟩, by rw [ψ, ψ, e, e']⟩
  have k : ∀ j P, MvPolynomialAevalCondition_8 ζ (b + 1) P → ψ θ θ' i i' h y j * eval (ψ θ θ' i i' h y) P = 1 → p j * eval p P = 1 := fun j P a => by
    simpa only [map_sub, map_mul, eval_X, map_one, sub_eq_zero] using (e _ (powLePowRightCastNonneg (totalDegreeSubMaxLe (mapXFactorialMem j a) mvPolynomialInProof_381) l')).1
  have k1Impl : ∀ j, ψ θ θ' i i' h y j = 1 → p j = 1 := fun j => by
    simpa only [map_one, mul_one] using k j 1 (powLePowRightCastNonneg mvPolynomialInProof_381 (by omega))
  obtain ⟨_, _, ⟨x, m, t, t', -, -, ⟨⟩⟩, q⟩ := g (ψ θ θ' i i' h y ∘ Fin.natAdd 2)
    ⟨_, _, ⟨y, u, _, _, inv_ne_zero v, inv_ne_zero v', rfl⟩, _root_.funext (natAddEqAppend y)⟩ (p ∘ Fin.natAdd 2) fun Q a => by
      simpa only [eval_rename] using e _ (powLePowRightCastNonneg (renameInProof_5 (Fin.natAdd_injective _ 2) a) (by omega))
  have q1Impl : ∀ j, p (Fin.natAdd 2 (Fin.castAdd _ j)) = (t • θ x) j := fun j => (congrFun q _).trans (Fin.append_left ..)
  have q2Impl : ∀ j, p (Fin.natAdd 2 (Fin.natAdd _ j)) = (t' • θ' x) j := fun j => (congrFun q _).trans (Fin.append_right ..)
  obtain ⟨e1, f1⟩ := resInProof_10 ((q1Impl i).symm.trans (k1Impl _ ((natAddIdentity y i).trans (oneIdentity_463 v))))
  obtain ⟨e2, f2⟩ := resInProof_10 ((q2Impl i').symm.trans (k1Impl _ ((natAddIdentity_2 y i').trans (oneIdentity_463 v'))))
  have k2Impl : ∀ j, p (Fin.castAdd _ j) * eval (finrankEqProd i (θ x)) (h j) = 1 := fun j => by
    have := k (Fin.castAdd _ j) _ (renameInProof_5 (f := fun l => Fin.natAdd 2 (Fin.castAdd r' l))
      ((Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective r r')) (z j))
    rw [eval_rename, eval_rename, show p ∘ _ = _ from _root_.funext q1Impl, show ψ θ θ' i i' h y ∘ _ = _ from _root_.funext (natAddIdentity y), castAddEqEval, ← e1] at this
    exact this (inv_mul_cancel₀ (w j))
  refine ⟨x, ⟨m, f1, f2, fun j => right_ne_zero_of_mul_eq_one (k2Impl j)⟩, _root_.funext (Fin.addCases (fun j => ?_) (Fin.addCases (fun j => ?_) fun j => ?_))⟩
  · rw [castAddEqEval]; exact (eq_inv_of_mul_eq_one_left (k2Impl j)).symm
  · rw [natAddIdentity, q1Impl, e1]
  · rw [natAddIdentity_2, q2Impl, e2]

theorem idealEqLog {y} (u : y ∈ idealMvPowerSeries θ θ' i i' h) : ‖finrankEqProd i (θ y)‖ ≤ ‖ψ θ θ' i i' h y‖ ∧ 1 ≤ ‖finrankEqProd i (θ y)‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => natAddIdentity (θ' := θ') (i' := i') (h := h) y l ▸ norm_le_pi_norm _ _,
    (norm_one.symm.trans (congrArg _ (oneIdentity_463 u.2.1).symm)).trans_le (norm_le_pi_norm _ i)⟩
theorem mvPolynomialEqZero {y 𝒯} {T : Finset (Fin r)} (m : T ∈ 𝒯) (l : r ≤ b) (e : h 1 = ∏ l ∈ T, X l) (u : y ∈ idealMvPowerSeries θ θ' i i' h) :
    Real.exp (-((b + 1 : ℕ) * ‖ψ θ θ' i i' h y‖)) ≤ H.castSubsemiringDep D θ 𝒯 y := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun T => ∏ l ∈ T, ‖θ y l‖ / ‖θ y‖) (fun _ _ => by positivity) m)
  obtain ⟨n1, n2Impl⟩ := idealEqLog u
  have toNNRealSubmodule := (castAddEqEval y 1).symm ▸ norm_le_pi_norm (ψ θ θ' i i' h y) (Fin.castAdd _ 1)
  have powBoundInProof_3 := norm_pos_iff.2 (u.2.2.2 1)
  have q : ∀ l, ‖θ y l‖ / ‖θ y‖ = ‖finrankEqProd i (θ y) l‖ / ‖finrankEqProd i (θ y)‖ := fun l => by
    rw [finrankEqProd, Pi.smul_apply, norm_smul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 (inv_ne_zero u.2.1))]
  simp only [castAddEqEval, e, map_prod, eval_X, norm_inv, norm_prod] at toNNRealSubmodule powBoundInProof_3
  simp only [q, Finset.prod_div_distrib, Finset.prod_const]
  generalize ‖ψ θ θ' i i' h y‖ = x at *
  have x1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, Real.exp_nat_mul, pow_succ', mul_inv, div_eq_mul_inv]
  exact mul_le_mul (inv_le_of_inv_le₀ powBoundInProof_3 (toNNRealSubmodule.trans x1)) (inv_anti₀ (by positivity) ((pow_le_pow_right₀ n2Impl
    ((Finset.card_le_univ T).trans ((Fintype.card_fin r).trans_le l))).trans (pow_le_pow_left₀ (norm_nonneg _) (n1.trans x1) b)))
    (by positivity) powBoundInProof_3.le

theorem varAtlas (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (lv : PureShimura.F.CanonicalHeightsImpl) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (fr : MatrixIsHomogeneousCondition) (constantCoeffEqAdd : GeneralTypeIsAlgebraicCondition) : SubalgebraContainsSpecialLinear := by
  rintro D C K M s ζ b b' ⟨⟨B, smImpl, ⟨M0, M3Impl, -⟩, r1, r2, matrixValuationSubring⟩, ⟨k, k1Impl, wt, t, Q, t1, hQ⟩, ⟨nu, matrixIdentity_5⟩, co, grImpl⟩ l
  classical
  have MatrixDetCondition := (C.base 3 three_pos dvd_rfl).1
  have MeasurableCondition_2 := (C.base M M0 M3Impl).1
  have c : ∀ {a j}, a ≤ 65536 → a ≤ A j b := ValInvImpTheory.coeffEqSupport B
  have b1Impl : 1 ≤ b := le_trans (by decide) B
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t1
  have submoduleMatrix : K.N ≤ b := le_trans (by simpa using LinearMap.finrank_le_finrank_of_injective (f := K.B.mulVecLin) K.op.2.2.2.1) smImpl.1
  have W : ∀ J, ∀ y ∈ D.X, C.θ 3 y (J 0) ≠ 0 → matrixSingle K.toMatrixIsOpenConvexIsConnectedData (C.θ 3) k y J =
      t * (C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) * eval (finrankEqProd (J 0) (C.θ 3 y)) (Q J)) := fun J y u v => by
    rw [← OptimalSubvarieties.mvPolynomialIdentity_2 (hQ J).1, finrankEqProd, smul_inv_smul₀ v, (hQ J).2.2 y u]
  refine ⟨(Finset.univ ×ˢ C.𝒯 3 ×ˢ Finset.univ).image fun a : (Fin (K.N + 1) → _) × _ => idealMvPowerSeries (C.θ 3) (C.θ M) (a.1 0) a.2.2 ![Q a.1, ∏ l ∈ a.2.1, X l],
    Finset.card_image_le.trans (le_trans ?_ l), fun y u => ?_, Finset.forall_mem_image.2 fun ⟨J, T, i⟩ m => ?_⟩
  · simp only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.finrankEqSubmodule B (ValInvImpTheory.powIdentity_2 r1) (ValInvImpTheory.ad (j := 0) B submoduleMatrix b1Impl)) (ValInvImpTheory.evalGtIdentity B ((Finset.card_le_univ _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact ValInvImpTheory.finrankEqSubmodule (j := 0) B (c (by decide)) r1)) (ValInvImpTheory.powIdentity_2 r2))
  · obtain ⟨I, w⟩ := (wz D 3 _ _ _ three_pos dvd_rfl MatrixDetCondition K.toMatrixIsOpenConvexIsConnectedData y u).2
    obtain ⟨j, v⟩ := not_forall.1 fun a => w (det_eq_zero_of_column_eq_zero 0 a)
    obtain ⟨T, m, x⟩ := MatrixDetCondition.model.aevalIdentity_3 y u
    obtain ⟨i, i0⟩ := Function.ne_iff.1 (MeasurableCondition_2.model.ne y u)
    have v : C.θ 3 y ((I ∘ Equiv.swap 0 j) 0) ≠ 0 := by rwa [Function.comp, Equiv.swap_apply_left]
    refine ⟨_, Finset.mem_image_of_mem _ (a := (I ∘ Equiv.swap 0 j, T, i)) (by simpa using m), u, v, i0, Fin.forall_fin_two.2 ⟨fun a => ?_, ?_⟩⟩
    · refine mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) w ((det_permute (Equiv.swap 0 j) _).symm.trans
        (eq_zero_of_pow_eq_zero ((W _ y u v).trans ?_)))
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ a)
    · change eval _ (∏ l ∈ T, X l) ≠ 0
      simp only [map_prod, eval_X]
      exact Finset.prod_ne_zero_iff.2 fun l a => mul_ne_zero (inv_ne_zero v) (Finset.prod_ne_zero_iff.1 x l a)
  replace m := (Finset.mem_product.1 (Finset.mem_product.1 m).2).1
  have a := ac (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) minpolyIdentity lv K.toMatrixIsOpenConvexIsConnectedData MatrixDetCondition MeasurableCondition_2 M3Impl
    ((ValInvImpTheory.ad B (c (by decide)) (ValInvImpTheory.ad B (ValInvImpTheory.powIdentity_2 r1) (ValInvImpTheory.powIdentity_2 r2))).trans l) ((ValInvImpTheory.ad (b := 3) B (ValInvImpTheory.powIdentity_2 le_rfl) (c (by decide))).trans l)
    (Fin.forall_fin_two.2 ⟨powLePowRightCastNonneg (hQ J).2.1 b.le_succ, powLePowRightCastNonneg (cardMemMvPolynomial T) (Nat.succ_le_succ
      ((Finset.card_le_univ T).trans ((Fintype.card_fin _).trans_le r1)))⟩) grImpl fun y u => by
    obtain ⟨γ, g1, g2⟩ := matrixIdentity_5 y u.1 _ (by positivity) (mvPolynomialEqZero m r1 rfl u)
    obtain ⟨τ, continuousLinearMapInProof, subgroupInProof_2⟩ := co γ g1
    refine ⟨_, subgroupInProof_2, wBound_9 ((ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 smImpl.1) (ValInvImpTheory.powIdentity_2 le_rfl)) (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.powIdentity_2 le_rfl) (ValInvImpTheory.ad (j := 0) (a := b) B le_rfl b1Impl))).trans l)
      ((c (by decide)).trans l) (norm_nonneg _) ?_⟩
    rw [TorCondition.arithmeticActionIdentity, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_assoc, mul_assoc]
    refine (arithmeticActionLeNorm (subringSubsetClosureMem continuousLinearMapInProof) _).trans ?_
    gcongr
    refine g2.trans ?_
    rw [mul_add ((b + 1 : ℕ) : ℝ), mul_one]
    gcongr
    exact_mod_cast b.succ_pos
  obtain ⟨-, q, G, G', S₀, S₁, f⟩ := fr D K 3 b k _ (C.θ 3) J B smImpl matrixValuationSubring wt.1 k1Impl r1
    (fun i => by simpa only [mul_one] using (wt.2 1 (C.θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩)
    (fun j f => (wt.2 j f).1) nu
  refine ⟨_, q, _, G, G', S₀, S₁, a, constantCoeffEqAdd D 3 M _ _ _ q _ _ _ _ G G' S₀ S₁
    (Fin.cons (MvPolynomial.C t⁻¹ * X (Fin.castAdd _ 0)) fun l => X (Fin.natAdd 2 (Fin.castAdd _ l))) (ValInvImpTheory.factorialBound B) M3Impl
    (by exact fun y u => ⟨u.1, u.2.1, ne_zero_pow wt.1.ne' ((W J y u.1 u.2.1).trans_ne
      (mul_ne_zero t0 (mul_ne_zero (pow_ne_zero _ u.2.1) (u.2.2.2 0))))⟩) f
    (Fin.cases ((totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X]; exact c (by decide)))
      fun l => (totalDegree_X _).trans_le (c (by decide))) (fun y u => ?_) b' (ValInvImpTheory.addIdentity_4.trans_le ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans l))⟩
  have e0 : C.θ 3 y (J 0) ^ (k * (K.N + 1) + 1) / matrixSingle K.toMatrixIsOpenConvexIsConnectedData (C.θ 3) k y J =
      t⁻¹ * ψ (C.θ 3) (C.θ M) (J 0) i ![Q J, ∏ l ∈ T, X l] y (Fin.castAdd _ 0) := by
    rw [W J y u.1 u.2.1, castAddEqEval, mul_left_comm, div_mul_cancel_left₀ (pow_ne_zero _ u.2.1), mul_inv]; rfl
  have e1 := fun l => (div_eq_inv_mul (C.θ 3 y l) _).trans (natAddIdentity (θ' := C.θ M) (i := J 0) (i' := i) (h := ![Q J, ∏ l ∈ T, X l]) y l).symm
  have p : (1 : ℝ) ≤ b := Nat.one_le_cast.2 b1Impl
  refine ⟨u.1, (a.op.2 y u).2.2, Fin.cases (e0.trans (by simp)) fun l => (e1 l).trans (eval_X _).symm,
    wBound_9 (ValInvImpTheory.powIdentity_2 le_rfl) (c (by decide)) (by positivity) (le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).2
      (Fin.cases ?_ fun l => ?_)) (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (norm_nonneg y)).trans
        (le_add_of_nonneg_left zero_le_one)) b.cast_nonneg))⟩
  · refine (congrArg _ e0).trans_le ((norm_mul _ _).trans_le (mul_le_mul ?_ (norm_le_pi_norm _ _) (norm_nonneg _) b.cast_nonneg))
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 t0)).2 t1
  · exact (congrArg _ (e1 l)).trans_le ((norm_le_pi_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) p))

end PureShimuraBounds.AppendBijTheory.RelativeInequalityAt
