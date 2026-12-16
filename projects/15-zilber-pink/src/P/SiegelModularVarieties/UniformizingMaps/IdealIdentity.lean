import P.PureShimuraVarieties.GeneralPosition.ForAllDataOverCondition
import P.SiegelModularVarieties.UniformizingMaps.PowApplyBij

set_option autoImplicit false
noncomputable section
namespace PureShimura.G
open Matrix Filter Topology PureShimura.MonodromyFramework SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open MvPolynomial (eval rename)
open PureShimura.AutomorphicForms (adjoinEqA)

namespace IsUnitSqIsUnitsDetUnitsTheory
theorem mulEqZero_66 {n : ℕ} {P A : FlipCondition n ℂ} (hP : P * P = P) (u : IsUnit A.det) (h : (1 - P) * A * P = 0) :
    (1 - P) * A⁻¹ * P = 0 := by
  have st : ∀ B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)),
      LinearMap.mulLeft ℂ A B ∈ LinearMap.ker (LinearMap.mulLeftRight ℂ (1 - P, P)) := fun B (e : (1 - P) * B * P = 0) => by
    rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at e
    show (1 - P) * (A * B) * P = 0
    rw [← mul_assoc, mul_assoc _ B, e, ← mul_assoc, h, zero_mul]
  obtain ⟨B, e⟩ := LinearMap.surjective_of_injective (f := (LinearMap.mulLeft ℂ A).restrict st) (fun B B' e =>
    Subtype.ext (((isUnit_iff_isUnit_det A).2 u).mul_left_cancel (congrArg Subtype.val e)))
    ⟨1, show (1 - P) * 1 * P = 0 by rw [mul_one, sub_mul, one_mul, hP, sub_self]⟩
  rw [inv_eq_right_inv (show A * B.1 = 1 from congrArg Subtype.val e)]
  exact B.2

theorem maximalIdealMembership {D : Dt} (ch : N.EqvSymCondition) (aut : N.SubfieldCountableCondition) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) {G : FlipCondition D.n ℂ} (u : IsUnit G.det)
    (h : (1 - D.natDegreeNeEval_2 y) * G * D.natDegreeNeEval_2 D.y₀ = 0) :
    D.natDegreeNeEval_2 D.y₀ * G⁻¹ * D.natDegreeNeEval_2 y = G⁻¹ * D.natDegreeNeEval_2 y ∧ D.natDegreeNeEval_2 y * G⁻¹⁻¹ * D.natDegreeNeEval_2 D.y₀ = G⁻¹⁻¹ * D.natDegreeNeEval_2 D.y₀ := by
  have a := mulEqZero_23 ch aut hy
  have b := ((aut D).1 _ (((aut D).2.2 _ AlgImpl.memConnectedComponentInMemMem).2.1 (-D.co D.y₀ y) (by
    rw [mulVec_neg, (((ch D).1 _ AlgImpl.memConnectedComponentInMemMem).2 y hy).1]))).1
  generalize D.e2 (-D.co D.y₀ y) = E at a b
  rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h
  refine ⟨?_, by rw [nonsing_inv_nonsing_inv _ u, ← h]⟩
  have c := mulEqZero_66 (A := E * G) (AlgImpl.mulIdentity_73 D.mem) (det_mul E G ▸ b.mul u) (by
    rw [← mul_assoc, mul_assoc _ G, h, ← mul_assoc, ← mul_assoc, a, zero_mul, zero_mul])
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at a
  have d := congrArg (· * (E * D.natDegreeNeEval_2 y)) c
  simp only [zero_mul] at d
  rw [mul_assoc, ← a, Matrix.mul_inv_rev, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ b, sub_mul, one_mul,
    sub_eq_zero, ← mul_assoc] at d
  exact d.symm

theorem evalIdentity_40 {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {c₀ : κ} {y : A} (n : θ y c₀ ≠ 0) {Q : MvPolynomial κ ℂ} {w : ℕ}
    (q : Q.IsHomogeneous w) : eval (θ y) Q = θ y c₀ ^ w * eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ y) Q := by
  rw [← OptimalSubvarieties.UniformizingMaps.mvPolynomialIdentity_2 q]
  exact congrArg (eval · Q) (funext fun k => (mul_div_cancel₀ _ n).symm)

theorem matrixIdentity_63 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} (m : SiegelModularVarieties.F.ModelInProof X θ 𝒯) {c₀ : κ}
    {T : Finset κ} (hT : T ∈ 𝒯) {h : MvPolynomial κ ℂ} {w : ℕ} (q : h.IsHomogeneous w)
    (h0 : ∀ x, eval x h ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) (z : Option κ → ℂ)
    (hz : ∀ f, (∀ y ∈ X, eval (θ y) h ≠ 0 → eval (polynomialInProof_15 θ c₀ h y) f = 0) → eval z f = 0) :
    ∃ y ∈ X, eval (θ y) h ≠ 0 ∧ polynomialInProof_15 θ c₀ h y = z := by
  have r : ∀ y P, eval (polynomialInProof_15 θ c₀ h y) (rename some P) = eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ y) P := fun y P => MvPolynomial.eval_rename _ _ _
  have a1 := hz (.X (some c₀) - 1) fun y _ n => by
    rw [map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero]
    exact div_self (h0 _ n).1
  have a2 := hz (rename some h * .X none - 1) fun y _ n => by
    rw [map_sub, map_one, map_mul, MvPolynomial.eval_X, r, sub_eq_zero]
    exact mul_inv_cancel₀ (right_ne_zero_of_mul (evalIdentity_40 (h0 _ n).1 q ▸ n))
  rw [map_sub, map_one, sub_eq_zero] at a1 a2
  rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_X] at a2
  rw [MvPolynomial.eval_X] at a1
  have a3 := left_ne_zero_of_mul_eq_one a2
  obtain ⟨y, hy, s, -, e⟩ := m.image (z ∘ some) (fun e => (h0 _ a3).1 (congrFun e c₀)) ⟨T, hT, (h0 _ a3).2⟩
    fun k P p v => (MvPolynomial.eval_rename _ _ _).symm.trans (hz _ fun y hy n => (r y P).trans
      ((mul_eq_zero.1 ((evalIdentity_40 (h0 _ n).1 p).symm.trans (v y hy))).resolve_left (pow_ne_zero _ (h0 _ n).1)))
  have a4Impl : SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ y = z ∘ some := funext fun k => by
    rw [e, eq_inv_of_mul_eq_one_left ((congrFun e c₀).symm.trans a1)]
    exact div_eq_inv_mul _ _
  refine ⟨y, hy, right_ne_zero_of_mul (OptimalSubvarieties.UniformizingMaps.mvPolynomialIdentity_2 q s (θ y) ▸ e ▸ a3), funext ?_⟩
  rintro (_ | k)
  · exact (congrArg (fun x => (eval x h)⁻¹) a4Impl).trans (eq_inv_of_mul_eq_one_right a2).symm
  · exact congrFun a4Impl k
end IsUnitSqIsUnitsDetUnitsTheory

open IsUnitSqIsUnitsDetUnitsTheory in
theorem idealIdentity (ch : N.EqvSymCondition) (aut : N.SubfieldCountableCondition) (rangeMemSubring : AutomorphicForms.AtTopDetCondition) (minpolyIdentity : CharZeroCardCondition) (analyticAtLeTrans : SubringMatrixCondition) : ValuationConditionInlCondition := by
  intro D M κ _ θ 𝒯 hM h3 hB c y₁ hy₁
  classical
  obtain ⟨𝓗, hH, aevalEqPolynomial, -, differentiableAtGtTop⟩ := minpolyIdentity D c
  have pXImpl := fun v hvImpl => (c.bij.1 v hvImpl).1
  obtain ⟨a, singleIdentity⟩ : ∃ a : D.subMembership M → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ γ, a γ = fun v => c.cd (arithmeticAction γ.1 (c.pt v)) :=
    ⟨_, fun _ => rfl⟩
  have pa : ∀ γ, ∀ v ∈ c.Ω, a γ v ∈ c.Ω ∧ c.pt (a γ v) = arithmeticAction γ.1 (c.pt v) ∧ DifferentiableAt ℂ (a γ) v := fun γ v hvImpl => by
    have := c.bij.2 _ (AlgImpl.arithmeticActionMembership (AlgImpl.canonicalHeightsMulNonneg γ.2) (pXImpl v hvImpl))
    rw [singleIdentity]
    exact ⟨this.1, this.2.1, (c.differentiableAtGtTop _ (AlgImpl.canonicalHeightsMulNonneg γ.2) v hvImpl).differentiableAt⟩
  have analyticAtGtPolynomial : ∀ F ∈ 𝓗, AnalyticOnNhd ℂ F c.Ω := fun F h =>
    ((differentiableAtGtTop _).1 ((hH F).1 h).1).congr c.op.1 fun v hvImpl => congrArg F (c.bij.1 v hvImpl).2
  have up : ∀ φ ∈ D.castGtDet, (fun v => φ (c.pt v)) ∈ 𝓗 := fun φ h =>
    (hH _).2 (powGtMem h fun y hy => congrArg φ (c.bij.2 y hy).2.1)
  have hMvPolynomialIsHomogeneous : ∀ k, (fun v => θ (c.pt v) k) ∈ 𝓗 := fun k => up _ (hB.differentiableAtGtTop k)
  obtain ⟨v1, hv1, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y₁ := ⟨_, (c.bij.2 _ hy₁).1, (c.bij.2 _ hy₁).2.1⟩
  obtain ⟨c₀, t0⟩ := Function.ne_iff.1 (hB.model.ne _ hy₁)
  obtain ⟨T, hT, t1⟩ := hB.model.aevalIdentity_3 _ hy₁
  obtain ⟨f, inj⟩ := chartImpl hB (fun k => analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous k)) hv1 t0
  obtain ⟨k₀, mvPolynomialInProof, full⟩ := hB.full
  have f1 : ∀ {w φ}, D.subringInProof_4 M w φ → ∀ γ, ∀ v ∈ c.Ω, φ (c.pt (a γ v)) = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ w * φ (c.pt v) :=
    fun h γ v hvImpl => by rw [(pa γ v hvImpl).2.1]; exact h.2 _ γ.2 _ (pXImpl v hvImpl)
  have f2 : ∀ w, ∀ F ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, F (a γ v) = (D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀) ^ w * F v) →
      ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous w ∧ ∀ v ∈ c.Ω, F v = eval (θ (c.pt v)) Q := fun w F x x' => by
    obtain ⟨Q, q1Impl, q2Impl⟩ := (full w fun y => F (c.cd y)).1 ⟨(hH F).1 x, fun γ hγ y hy => by
      have := x' ⟨γ, hγ⟩ _ (c.bij.2 y hy).1
      simp only [singleIdentity, (c.bij.2 y hy).2.1, ← pow_mul] at this
      exact this⟩
    exact ⟨Q, q1Impl, fun v hvImpl => (congrArg F (c.bij.1 v hvImpl).2).symm.trans (q2Impl _ (pXImpl v hvImpl))⟩
  have subringInProof_505 : ∀ k, D.subringInProof_4 M k₀ fun y => θ y k := fun k => mul_one k₀ ▸ (full 1 _).2
    ⟨.X k, MvPolynomial.isHomogeneous_X ℂ k, fun y _ => (MvPolynomial.eval_X k).symm⟩
  have hCastGtIdentity_2 : ∀ k γ, ∀ v ∈ c.Ω, θ (c.pt (a γ v)) k = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀ * θ (c.pt v) k := fun k => f1 (subringInProof_505 k)
  have j0Impl : ∀ γ : D.subMembership M, ∀ v ∈ c.Ω, D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀ ≠ 0 := fun γ v hvImpl z =>
    hB.model.ne _ (pXImpl _ (pa γ v hvImpl).1) (funext fun k => (hCastGtIdentity_2 k γ v hvImpl).trans (by rw [z, zero_mul]; rfl))
  obtain ⟨j, subgroupInProof_15, g1, g2, continuousLinearMapInProof⟩ := ((tendsto_id.const_mul_atTop' mvPolynomialInProof).eventually (rangeMemSubring D M hM h3 _ hy₁)).exists
  have subgroupInProof_2 : ∀ γ, ∀ v ∈ c.Ω, subgroupInProof_15 (c.pt (a γ v)) = (D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀) ^ j • (adjoinEqA D γ.1 * subgroupInProof_15 (c.pt v)) :=
    fun γ v hvImpl => by rw [(pa γ v hvImpl).2.1, ← pow_mul]; exact (continuousLinearMapInProof _ (pXImpl v hvImpl)).2 _ γ.2
  have mG : SumMemSumFnCondition 𝓗 fun v => subgroupInProof_15 (c.pt v) := fun i l => up _ (g1 i l)
  have cardIdentityEqZero : ∀ γ : D.subMembership M, (adjoinEqA D γ.1).det ^ 2 = 1 := fun γ => by
    rw [adjoinEqA, ← Int.cast_det, ← Int.cast_pow, Int.isUnit_sq (Matrix.isUnits_det_units _), Int.cast_one]
  obtain ⟨x, hx⟩ : ∃ x : κ → (Fin c.N → ℂ) → ℂ, ∀ k v, x k v = θ (c.pt v) k * (θ (c.pt v) c₀)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have ofRealMulVec : ∀ v k, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v) k = x k v := fun v k => (div_eq_mul_inv _ _).trans (hx k v).symm
  have xiImpl : ∀ γ, ∀ v ∈ c.Ω, SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt (a γ v)) = SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v) := fun γ v hvImpl => funext fun k => by
    rw [SiegelModularVarieties.F.totalDegreeEqAeval, hCastGtIdentity_2 _ γ v hvImpl, hCastGtIdentity_2 _ γ v hvImpl, mul_div_mul_left _ _ (j0Impl γ v hvImpl)]; rfl
  obtain ⟨J, hJImpl⟩ : ∃ J : (Fin c.N → ℂ) → Matrix (Fin c.N) (Fin c.N) ℂ, ∀ v k p,
    J v k p = fderiv ℂ (x (f k)) v (Pi.single p 1) := ⟨fun v => of _, fun _ _ _ => rfl⟩
  have submoduleInProof_37 : ∀ (φ : (Fin c.N → ℂ) → ℂ) v w, fderiv ℂ φ v w = ∑ p, fderiv ℂ φ v (Pi.single p 1) * w p := fun φ v w => by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have mvPowerSeriesDegree : ∀ v w k, fderiv ℂ (x (f k)) v w = (J v *ᵥ w) k := fun v w k =>
    (submoduleInProof_37 _ v w).trans (Finset.sum_congr rfl fun p _ => by rw [← hJImpl])
  have axImpl : ∀ k, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → AnalyticAt ℂ (x k) v := fun k v hvImpl n => by
    rw [funext (hx k)]
    exact (analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous _) v hvImpl).mul ((analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous _) v hvImpl).inv n)
  obtain ⟨submoduleInProof_53, maxInProof_2, liftInProof, vAddRingChar⟩ : ∃ submoduleInProof_53 ∈ 𝓗, (∀ γ, ∀ v ∈ c.Ω, submoduleInProof_53 (a γ v) = D.castGt (adjoinEqA D γ.1) (c.pt v) ^ ((c.N + 1) * k₀ + 1) * submoduleInProof_53 v) ∧
      ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → submoduleInProof_53 v = θ (c.pt v) c₀ ^ (c.N + 1) * (J v).det := by
    have := analyticAtLeTrans D c M k₀ (fun i y => θ y (Fin.cons (α := fun _ => κ) c₀ f i)) fun i => subringInProof_505 _
    refine ⟨_, up _ this.1, f1 this, fun v hvImpl n => ?_⟩
    beta_reduce
    rw [(c.bij.1 v hvImpl).2]
    refine elimEqCard _ (fun k => x (f k) v) _ _ rfl fun k => congrArg₂ (Fin.cons (α := fun _ => ℂ)) (by rw [hx, inv_mul_cancel_right₀ n]; rfl)
      (funext fun p => ?_)
    have a0 := analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous c₀) v hvImpl
    have : (fun y => θ (c.pt y) (f k)) =ᶠ[𝓝 v] (fun y => θ (c.pt y) c₀) * x (f k) :=
      (a0.continuousAt.eventually_ne n).mono fun y hy => by rw [Pi.mul_apply, hx, mul_comm, inv_mul_cancel_right₀ hy]
    rw [hJImpl]
    exact (congrArg (· (Pi.single p 1)) (this.fderiv_eq.trans (fderiv_mul a0.differentiableAt
      (axImpl _ v hvImpl n).differentiableAt)) :)
  obtain ⟨P, p1, p2⟩ := f2 (j * D.n * 2 + ((c.N + 1) * k₀ + 1)) _ (mul_mem (pow_mem mG.det 2) (pow_mem maxInProof_2 k₀))
    fun γ v hvImpl => by
      simp only [Pi.mul_apply, Pi.pow_apply, subgroupInProof_2 γ v hvImpl, det_smul, det_mul, Fintype.card_fin, mul_pow, cardIdentityEqZero, liftInProof γ v hvImpl]
      ring
  obtain ⟨w, hp, hw, h0, heightLeExp, submoduleGt_4⟩ : ∃ (w : ℕ) (hp : MvPolynomial κ ℂ), hp.IsHomogeneous w ∧
      (∀ x, eval x hp ≠ 0 → x c₀ ≠ 0 ∧ ∏ i ∈ T, x i ≠ 0) ∧ (fun v => eval (θ (c.pt v)) hp) ∈ 𝓗 ∧ ∀ v ∈ c.Ω,
        eval (θ (c.pt v)) hp = (subgroupInProof_15 (c.pt v)).det ^ 2 * submoduleInProof_53 v ^ k₀ * (θ (c.pt v) c₀ * ∏ i ∈ T, θ (c.pt v) i) := by
    have q := p1.mul ((MvPolynomial.isHomogeneous_X ℂ c₀).mul (MvPolynomial.IsHomogeneous.prod T (fun i => .X i)
      (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X ℂ i))
    refine ⟨_, _, q, fun x n => ?_, up _ ((full _ _).2 ⟨_, q, fun _ _ => rfl⟩).1, fun v hvImpl => ?_⟩
    · simp only [map_mul, map_prod, MvPolynomial.eval_X] at n
      exact mul_ne_zero_iff.1 (right_ne_zero_of_mul n)
    · simp only [map_mul, map_prod, MvPolynomial.eval_X, ← p2 v hvImpl, Pi.mul_apply, Pi.pow_apply]
  clear p1 p2 liftInProof subringInProof_505 f1 full
  have varLocalHeight : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt (a γ v))) hp = (D.castGt (adjoinEqA D γ.1) (c.pt v) ^ k₀) ^ w * eval (θ (c.pt v)) hp :=
    fun γ v hvImpl => by
      rw [← OptimalSubvarieties.UniformizingMaps.mvPolynomialIdentity_2 hw]
      exact congrArg (eval · hp) (funext fun k => hCastGtIdentity_2 k γ v hvImpl)
  have closedBallMembership : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → eval (θ (c.pt (a γ v))) hp ≠ 0 := fun γ v hvImpl n =>
    varLocalHeight γ v hvImpl ▸ mul_ne_zero (pow_ne_zero _ (j0Impl γ v hvImpl)) n
  obtain ⟨𝓠, le, q1Impl, q2Impl⟩ := mvPolynomialEqEval c.op.1 analyticAtGtPolynomial aevalEqPolynomial heightLeExp
  have poly : ∀ φ ∈ 𝓠, (∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → φ (a γ v) = φ v) → ∃ A, ∀ v ∈ c.Ω,
      eval (θ (c.pt v)) hp ≠ 0 → φ v = eval (polynomialInProof_15 θ c₀ hp (c.pt v)) A := fun φ m i => by
    obtain ⟨e, F, mF, iooCarrier⟩ := (q1Impl _ m).2.2
    obtain ⟨Q, r1, r2⟩ := f2 (w * (e + 1)) _ (mul_mem mF heightLeExp) fun γ v hvImpl => by
      rw [Pi.mul_apply, Pi.mul_apply]
      by_cases n : eval (θ (c.pt v)) hp = 0
      · simp [varLocalHeight γ v hvImpl, n]
      · rw [← iooCarrier v hvImpl n, ← iooCarrier _ (pa γ v hvImpl).1 (closedBallMembership γ v hvImpl n), i γ v hvImpl n, varLocalHeight γ v hvImpl, pow_mul _ w]
        ring
    refine ⟨rename some Q * .X none ^ (e + 1), fun v hvImpl n => ?_⟩
    have n0 := (h0 _ n).1
    have addBound := r2 v hvImpl
    rw [Pi.mul_apply, ← iooCarrier v hvImpl n, evalIdentity_40 n0 r1, mul_assoc, ← pow_succ, evalIdentity_40 n0 hw, mul_pow, pow_mul, mul_left_comm] at addBound
    rw [map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_rename]
    show _ = eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) Q * (eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) hp)⁻¹ ^ (e + 1)
    rw [← mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ n0)) addBound, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ (right_ne_zero_of_mul (evalIdentity_40 n0 hw ▸ n)))]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero mvPolynomialInProof.ne'
  have n1 : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → (subgroupInProof_15 (c.pt v)).det ≠ 0 ∧ IsUnit (J v).det := fun v hvImpl n => by
    have := mul_ne_zero_iff.1 (left_ne_zero_of_mul (submoduleGt_4 v hvImpl ▸ n))
    exact ⟨fun e => this.1 (by rw [e, sq, zero_mul]), Ne.isUnit fun e => this.2 (by
      rw [vAddRingChar v hvImpl (h0 _ n).1, e, mul_zero, pow_succ, mul_zero])⟩
  have m0 := le (hMvPolynomialIsHomogeneous c₀)
  have m1 := le mG.det
  have prodEqMul := le maxInProof_2
  have addMembership := le (prod_mem (t := T) fun i _ => hMvPolynomialIsHomogeneous i)
  have maxLeMaxRightMap := q2Impl (fun v => θ (c.pt v) c₀) _ (mul_mem (mul_mem (pow_mem m1 2) (pow_mem prodEqMul (k' + 1))) addMembership) fun v hvImpl _ => by
    simp only [submoduleGt_4 v hvImpl, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]; ring
  obtain ⟨G, hG⟩ : ∃ G : (Fin c.N → ℂ) → FlipCondition D.n ℂ, G = fun v => (θ (c.pt v) c₀ ^ j)⁻¹ • subgroupInProof_15 (c.pt v) := ⟨_, rfl⟩
  have modelInProof : SumMemSumFnCondition 𝓠 G := by
    simp only [hG, ← inv_pow]
    exact SumMemSumFnCondition.smul (pow_mem maxLeMaxRightMap j) fun i l => le (mG i l)
  have instLogDetMax : ∀ v, eval (θ (c.pt v)) hp ≠ 0 → (G v).det * (θ (c.pt v) c₀ ^ j) ^ D.n = (subgroupInProof_15 (c.pt v)).det := fun v n => by
    rw [hG, det_smul, Fintype.card_fin, inv_pow, mul_comm, mul_inv_cancel_left₀ (pow_ne_zero _ (pow_ne_zero _ (h0 _ n).1))]
  have toNNRealSubmodule : ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → IsUnit (G v).det := fun v hvImpl n =>
    (left_ne_zero_of_mul (instLogDetMax v n ▸ (n1 v hvImpl n).1)).isUnit
  have sizeInProof := matrixInvDefGt modelInProof (q2Impl _ _ (mul_mem (pow_mem (pow_mem m0 j) D.n) (mul_mem (mul_mem m1 (pow_mem prodEqMul (k' + 1)))
    (mul_mem m0 addMembership))) fun v hvImpl n => by
      simp only [submoduleGt_4 v hvImpl, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply, ← mul_assoc, instLogDetMax v n]; ring)
  have valuationBound : ∀ k, x k ∈ 𝓠 := fun k => funext (hx k) ▸ mul_mem (le (hMvPolynomialIsHomogeneous k)) maxLeMaxRightMap
  have modelInProof_3 : SumMemSumFnCondition 𝓠 J := fun k p => by
    simp only [hJImpl]
    exact (q1Impl _ (valuationBound _)).2.1 _
  have lieInProof_5 := matrixInvDefGt modelInProof_3 (q2Impl _ _ (mul_mem (pow_mem m0 (c.N + 1)) (mul_mem (mul_mem (pow_mem m1 2) (pow_mem prodEqMul k'))
    (mul_mem m0 addMembership))) fun v hvImpl n => by
      simp only [submoduleGt_4 v hvImpl, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
      rw [← mul_assoc, mul_comm (det _), ← vAddRingChar v hvImpl (h0 _ n).1]; ring)
  obtain ⟨X, hX⟩ : ∃ X : Fin c.N → (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ k v, X k v = (J v)⁻¹ *ᵥ Pi.single k 1 :=
    ⟨_, fun _ _ => rfl⟩
  have gMemIdeal : ∀ k p, (fun v => X k v p) ∈ 𝓠 := fun k p => by
    simp only [hX, mulVec_single_one]
    exact lieInProof_5 p k
  have minpolyIdentity : ∀ k, ∀ φ ∈ 𝓠, (fun v => fderiv ℂ φ v (X k v)) ∈ 𝓠 := fun k φ m => by
    rw [funext fun v => submoduleInProof_37 φ v (X k v)]
    exact sumMembership_14 _ fun p => mul_mem ((q1Impl _ m).2.1 _) (gMemIdeal k p)
  have symGt : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ φ ∈ 𝓠, ∀ ψ, (∀ y ∈ c.Ω, φ (a γ y) = ψ y) → ∀ z,
      fderiv ℂ φ (a γ v) (fderiv ℂ (a γ) v z) = fderiv ℂ ψ v z := fun γ v hvImpl n φ m ψ e z => by
    have : φ ∘ a γ =ᶠ[𝓝 v] ψ := mem_of_superset (c.op.1.mem_nhds hvImpl) e
    rw [← this.fderiv_eq, fderiv_comp v ((q1Impl _ m).1 _ (pa γ v hvImpl).1 (closedBallMembership γ v hvImpl n)).differentiableAt (pa γ v hvImpl).2.2]
    rfl
  have iX : ∀ γ, ∀ v ∈ c.Ω, eval (θ (c.pt v)) hp ≠ 0 → ∀ k, X k (a γ v) = fderiv ℂ (a γ) v (X k v) := fun γ v hvImpl n k => by
    have e : J (a γ v) *ᵥ fderiv ℂ (a γ) v (X k v) = J v *ᵥ X k v := funext fun l => by
      rw [← mvPowerSeriesDegree, ← mvPowerSeriesDegree]
      exact symGt γ v hvImpl n _ (valuationBound _) _ (fun y hy => by rw [← ofRealMulVec, ← ofRealMulVec, xiImpl γ y hy]) _
    conv_rhs at e => rw [hX, mulVec_mulVec, mul_nonsing_inv _ (n1 v hvImpl n).2, one_mulVec]
    rw [hX, ← e, mulVec_mulVec, nonsing_inv_mul _ (n1 _ (pa γ v hvImpl).1 (closedBallMembership γ v hvImpl n)).2, one_mulVec]
  have finsuppAntidiagIffDegree : ∀ o, (fun v => polynomialInProof_15 θ c₀ hp (c.pt v) o) ∈ 𝓠 := by
    rintro (_ | k)
    · exact q2Impl (fun v => eval (SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt v)) hp) _ (pow_mem m0 w) fun v _ n =>
        (mul_comm _ _).trans (evalIdentity_40 (h0 _ n).1 hw).symm
    · exact (funext fun v => ofRealMulVec v k : (fun v => polynomialInProof_15 θ c₀ hp (c.pt v) (some k)) = x k) ▸ valuationBound k
  choose A hA using fun k o => poly _ (minpolyIdentity k _ (finsuppAntidiagIffDegree o)) fun γ v hvImpl n => by
    beta_reduce
    rw [iX γ v hvImpl n]
    exact symGt γ v hvImpl n _ (finsuppAntidiagIffDegree o) _ (fun y hy => by simp only [polynomialInProof_15, xiImpl γ y hy]) _
  have mBImpl : ∀ k, SumMemSumFnCondition 𝓠 fun v => matrixInProof_35 ℂ (fun v => (G v)⁻¹) v (X k v) * G v := fun k =>
    SumMemSumFnCondition.mul (f := fun v => matrixInProof_35 ℂ (fun v => (G v)⁻¹) v (X k v)) (fun p q => minpolyIdentity k _ (sizeInProof p q)) modelInProof
  choose B hB' using fun k p q => poly _ (mBImpl k p q) fun γ v hvImpl n => by
    have e1 : ∀ y ∈ c.Ω, G (a γ y) = adjoinEqA D γ.1 * G y := fun y hy => by
      simp only [hG, subgroupInProof_2 γ y hy, hCastGtIdentity_2 c₀ γ y hy, mul_pow, mul_smul_comm, smul_smul, _root_.mul_inv_rev,
        inv_mul_cancel_right₀ (pow_ne_zero j (j0Impl γ y hy))]
    have e2 : matrixInProof_35 ℂ (fun v => (G v)⁻¹) (a γ v) (X k (a γ v)) = matrixInProof_35 ℂ (fun v => (G v)⁻¹) v (X k v) * (adjoinEqA D γ.1)⁻¹ :=
      Matrix.ext fun r s => by
        rw [iX γ v hvImpl n]
        exact (symGt γ v hvImpl n _ (sizeInProof r s) (fun y => ((G y)⁻¹ * (adjoinEqA D γ.1)⁻¹) r s) (fun y hy => by
          beta_reduce
          rw [e1 y hy, Matrix.mul_inv_rev]) _).trans (SiegelModularVarieties.SequenceOfBlowupsCondition.fderivEqMatrix (entryLinearMap ℂ ℂ r s ∘ₗ
            LinearMap.mulRight ℂ (adjoinEqA D γ.1)⁻¹) (fun i l => ((q1Impl _ (sizeInProof i l)).1 v hvImpl n).differentiableAt) _)
    beta_reduce
    rw [e1 v hvImpl, e2, mul_assoc, nonsing_inv_mul_cancel_left _ _ (IsUnit.of_pow_eq_one (cardIdentityEqZero γ) two_ne_zero)]
  refine ⟨c₀, w, hp, fun v => (G v)⁻¹, X, A, fun k => of (B k), hw, ?_, fun i => analyticAtGtPolynomial _ (hMvPolynomialIsHomogeneous i), matrixIdentity_63 hB.model hT hw h0,
    fun v hvImpl n => ?_⟩
  · have e : ⇑(fderiv ℂ (fun y p => SiegelModularVarieties.F.totalDegreeEqAeval θ c₀ (c.pt y) (f p)) v1) = (J v1).mulVec := funext fun z => by
      simp only [ofRealMulVec]
      rw [fderiv_pi fun p => (axImpl _ v1 hv1 t0).differentiableAt]
      exact funext fun k => mvPowerSeriesDegree v1 z k
    rw [e, mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det] at inj
    rw [submoduleGt_4 v1 hv1, vAddRingChar v1 hv1 t0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ g2) (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ t0) inj.ne_zero)))
      (mul_ne_zero t0 t1)
  obtain ⟨b1Impl, b2Impl⟩ := maximalIdealMembership ch aut (pXImpl v hvImpl) (toNNRealSubmodule v hvImpl n) (by
    rw [hG, mul_smul_comm, smul_mul_assoc, (continuousLinearMapInProof _ (pXImpl v hvImpl)).1, smul_zero])
  refine ⟨(h0 _ n).1, (isUnit_nonsing_inv_det _ (toNNRealSubmodule v hvImpl n)).ne_zero, fun p q => (q1Impl _ (sizeInProof p q)).1 v hvImpl n, b1Impl, b2Impl,
    fun z => ⟨J v *ᵥ z, ?_⟩, fun k => ⟨analyticAt_pi_iff.2 fun p => (q1Impl _ (gMemIdeal k p)).1 v hvImpl n, fun o => hA k o v hvImpl n,
      fun p q => ?_⟩⟩
  · simp only [hX, ← mulVec_smul, ← mulVec_sum]
    rw [← pi_eq_sum_univ', mulVec_mulVec, nonsing_inv_mul _ (n1 v hvImpl n).2, one_mulVec]
  · rw [show (of (B k)).map (eval (polynomialInProof_15 θ c₀ hp (c.pt v))) = matrixInProof_35 ℂ (fun v => (G v)⁻¹) v (X k v) * G v from
      Matrix.ext fun p q => (hB' k p q v hvImpl n).symm, mul_nonsing_inv_cancel_right _ _ (toNNRealSubmodule v hvImpl n)]
    rfl

end PureShimura.G
