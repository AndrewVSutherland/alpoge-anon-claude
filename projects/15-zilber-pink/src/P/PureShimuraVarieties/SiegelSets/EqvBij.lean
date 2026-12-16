import P.SiegelModularVarieties.AnalyticDiscs.InfDistJoinedIn
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.SiegelSets.BijLie
import P.PureShimuraVarieties.HermitianSymmetricDomains.SurjectiveOfInjectiveSubMulVec
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.SiegelModularVarieties.UniformizingMaps.MemSubringIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv boundConditionIff boundConditionIff_2 boundConditionIff_3)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open PureShimura.AutomorphicForms (StarCastGtCondition)
open PureShimura.N (IsUnitCondition)
open PureShimura.L (idealIdentity)
variable {D : Dt} {y y' y'' : MatrixMvPolynomialCondition D.n ℝ} {κ κ' : ℝ} {a a' : FlipCondition D.n ℝ}

theorem pderivEqTotalDegree (h : y ∈ D.X) : (D.summableGtExp y).PosDef := (L.yMemPts h).2
theorem valueNonneg_12 (h : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℝ) : 0 ≤ x ⬝ᵥ D.summableGtExp y *ᵥ x :=
  let ⟨_, s0, hs⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.normBoundInProof_7 (pderivEqTotalDegree h); (mul_nonneg s0.le (sq_nonneg _)).trans (hs x)
theorem eqvInProof_28 : Eqv D 1 y y := fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩
theorem singleSubalgebra (h : Eqv D κ y y') : Eqv D κ y' y := fun x => (h x).symm
theorem eqvInProof_4 (m : y ∈ D.X) (m' : y' ∈ D.X) (l : κ ≤ κ') (h : Eqv D κ y y') : Eqv D κ' y y' := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right l (valueNonneg_12 m x)), (h x).2.trans (mul_le_mul_of_nonneg_right l (valueNonneg_12 m' x))⟩
theorem eqvY (k : 0 ≤ κ) (k' : 0 ≤ κ') (h : Eqv D κ y y') (h' : Eqv D κ' y' y'') : Eqv D (κ * κ') y y'' := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 k').trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 k).trans_eq (by ring))⟩
theorem arithmeticActionIdentity_25 (h : IsUnitCondition D a) (y x : MatrixMvPolynomialCondition D.n ℝ) : x ⬝ᵥ D.summableGtExp (a *ᵥ y) *ᵥ x = (a⁻¹ *ᵥ x) ⬝ᵥ D.summableGtExp y *ᵥ (a⁻¹ *ᵥ x) := by
  rw [AutomorphicForms.P.matrixIdentity_77 h, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
theorem eqvInProof_3 (h : IsUnitCondition D a) (e : Eqv D κ y y') : Eqv D κ (a *ᵥ y) (a *ᵥ y') := fun x => by
  rw [arithmeticActionIdentity_25 h, arithmeticActionIdentity_25 h]; exact e _
theorem idealIdentity_26 {γ : memPts D.n} (h : γ ∈ D.subMembership 3) : StarCastGtCondition D (idealIdentity ℝ γ) :=
  have k := (((L.canonicalHeights D 3).1 γ).1 h).1
  ⟨⟨isUnit_det_of_right_inverse (L.idealIdentityIdentity γ).1, L.idealIdentityIdentity_3 k⟩, fun y hy => k.2.subset ⟨y, hy, rfl⟩⟩
theorem arithmeticActionMembership (γ : D.subMembership 3) (h : y ∈ D.X) : arithmeticAction γ.1 y ∈ D.X := (idealIdentity_26 γ.2).2 y h
theorem eqvArithmeticAction (γ : D.subMembership 3) (e : Eqv D κ y y') : Eqv D κ (arithmeticAction γ.1 y) (arithmeticAction γ.1 y') := eqvInProof_3 (idealIdentity_26 γ.2).1 e
theorem arithmeticActionIdentity {n : ℕ} (γ δ : memPts n) (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (L.idealIdentityIdentity_2 γ δ)).trans (mulVec_mulVec _ _ _).symm
theorem arithmeticActionEqEval {n : ℕ} (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction 1 y = y := (congrArg (· *ᵥ y) L.idealIdentityEqOne).trans (one_mulVec y)
theorem arithmeticActionIdentity_2 {n : ℕ} (γ : memPts n) (y : MatrixMvPolynomialCondition n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ y) = y := by rw [← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval]
theorem algebraicIndependentEqZero (h : y ∈ D.X) : ∃ a, StarCastGtCondition D a ∧ a *ᵥ D.y₀ = y :=
  let ⟨Y, _, _, e⟩ := (L.lieInProof_3 _ D.L D.y₀ D.mem).2.2.2.2.2.1 y h; ⟨_, L.expMembership_2 D Y, e.symm⟩
theorem appEqS (h : IsUnitCondition D a) (x : MatrixMvPolynomialCondition D.n ℝ) : a⁻¹ *ᵥ a *ᵥ x = x ∧ a *ᵥ a⁻¹ *ᵥ x = x := by
  rw [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.1, mul_nonsing_inv _ h.1, one_mulVec, and_self]

theorem normBoundInProof_4 {n : ℕ} {u v : MatrixMvPolynomialCondition n ℝ} {A B : ℝ} (h : ∀ i, |u i| ≤ A) (h' : ∀ i, |v i| ≤ B) : |u ⬝ᵥ v| ≤ n * (A * B) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
    (mul_le_mul (h i) (h' i) (abs_nonneg _) ((abs_nonneg _).trans (h i)))).trans_eq (by simp))

theorem finrankEqSubmodule (K : ℝ) (k : ℕ) : ∃ c : ℕ, ∀ B : ℝ, 2 ≤ B → K * B ^ k ≤ B ^ c := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (one_lt_two (α := ℝ))
  refine ⟨j + k, fun B h => ?_⟩
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hj.le.trans (pow_le_pow_left₀ zero_le_two h j)) (by positivity)

theorem existsNeZeroInjective (D : Dt) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a, IsUnitCondition D a → ∀ y ∈ D.X, ∀ i j, |a i j| ≤ K * ((1 + ‖a *ᵥ y‖) * (1 + ‖y‖)) := by
  obtain ⟨C, h⟩ := AutomorphicForms.P.sqrtBound (D := D)
  refine ⟨D.n * C ^ 2, by positivity, fun a ha y m i j => ?_⟩
  obtain ⟨b, hb, rfl⟩ := algebraicIndependentEqZero m
  have := normBoundInProof_4 (fun k => (h (a * b) ⟨det_mul a b ▸ ha.1.mul hb.1.1, L.MvPolynomialIsHomogeneousCondition.mul ha.2 hb.1.2⟩ i k).1) fun k => (h b hb.1 k j).2
  rw [← mulVec_mulVec] at this
  exact ((congrArg (fun M : FlipCondition D.n ℝ => |M i j|) (mul_nonsing_inv_cancel_right b a hb.1.1)).symm.trans_le this).trans_eq (by ring)

theorem low (D : Dt) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D.X, ∀ x, ‖x‖ ^ 2 ≤ K * (1 + ‖y‖) ^ 2 * (x ⬝ᵥ D.summableGtExp y *ᵥ x) := by
  obtain ⟨C, h⟩ := AutomorphicForms.P.sqrtBound (D := D)
  obtain ⟨s, s0, hs⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.normBoundInProof_7 (pderivEqTotalDegree (D := D) MonodromyFramework.AlgImpl.memConnectedComponentInMemMem)
  refine ⟨(D.n * C) ^ 2 / s, by positivity, fun y m x => ?_⟩
  obtain ⟨b, hb, rfl⟩ := algebraicIndependentEqZero m
  obtain ⟨w, rfl⟩ : ∃ w, b *ᵥ w = x := ⟨_, (appEqS hb.1 x).2⟩
  have := pow_le_pow_left₀ (norm_nonneg (b *ᵥ w)) ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
    (normBoundInProof_4 (fun k => (h b hb.1 i k).1) (norm_le_pi_norm w)).trans (le_abs_self _)) 2
  rw [arithmeticActionIdentity_25 hb.1, (appEqS hb.1 w).1]
  refine this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hs w) (by positivity)))
  rw [sq_abs]
  field_simp

theorem specIdentity_2 (m : y ∈ D.X) (m' : y' ∈ D.X) (h : ad D.L ℝ y *ᵥ y' = 0) : y = y' := by
  have p := L.yMemPts m
  obtain ⟨b, hb, e⟩ := (L.isClosedIdentity p).1.subset (L.connectedComponentInEqPtsEq m ▸ m')
  have e1 := (L.evalIff_5 hb).1 e.symm
  have t : L.matrixInProof_21 D.L y *ᵥ y' = y' := by
    rw [L.matrixInProof_21, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_zero, smul_zero, add_zero]
  rw [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at e1
  have e2 := congrArg (L.matrixInProof_21 D.L y *ᵥ ·) e1
  simp only [mulVec_sub, mulVec_add, (L.matrixInProof_71 p.1).colIdentity, show L.matrixInProof_21 D.L y *ᵥ b = -b from hb.1, t, L.matrixEqY, L.matrixMapNegEq,
    neg_mulVec] at e2
  exact smul_right_injective _ (two_ne_zero' ℝ) (show (2 : ℝ) • y = (2 : ℝ) • y' by linear_combination (norm := module) -e1 - e2)

theorem valuationEqOne_5 : AevalIdentityArithmeticAction := fun D => by
  obtain ⟨K, K0, hK⟩ := low D
  obtain ⟨K', K1, hK'⟩ := existsNeZeroInjective D
  have mvPolynomialInProof := valueNonneg_12 (D := D) MonodromyFramework.AlgImpl.memConnectedComponentInMemMem D.y₀
  obtain ⟨c, hc⟩ := finrankEqSubmodule (K * 4 * (D.y₀ ⬝ᵥ D.summableGtExp D.y₀ *ᵥ D.y₀)) 3
  obtain ⟨c', hc'⟩ := finrankEqSubmodule (K' * 4) (c + 1)
  refine ⟨c + c', fun y m => ⟨pderivEqTotalDegree m, fun y' m' => ⟨specIdentity_2 m m', fun κ e => ⟨fun γ h => eqvArithmeticAction ⟨γ, h⟩ e, fun B h1 h2 h3 => ?_⟩⟩⟩⟩
  have b1Impl : 1 ≤ B := one_le_two.trans h1
  have b2Impl := one_le_pow₀ b1Impl (n := c)
  have n1 : ‖y'‖ ≤ B ^ c := by
    obtain ⟨b, hb, rfl⟩ := algebraicIndependentEqZero m'
    have := (e (b *ᵥ D.y₀)).2
    rw [arithmeticActionIdentity_25 hb.1, (appEqS hb.1 _).1] at this
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc _ ≤ _ := hK y m _
      _ ≤ K * (2 * B) ^ 2 * (B * (D.y₀ ⬝ᵥ D.summableGtExp D.y₀ *ᵥ D.y₀)) := by
        gcongr
        · exact valueNonneg_12 m _
        · linarith
        · exact this.trans (mul_le_mul_of_nonneg_right h2 mvPolynomialInProof)
      _ ≤ B ^ c := le_trans (le_of_eq (by ring)) (hc B h1)
      _ ≤ _ := le_self_pow₀ b2Impl two_ne_zero
  have n2Impl : K' * ((1 + ‖y'‖) * (1 + ‖y‖)) ≤ B ^ (c + c') :=
    calc _ ≤ K' * ((2 * B ^ c) * (2 * B)) := by gcongr <;> linarith
      _ ≤ B ^ c' := le_trans (le_of_eq (by ring)) (hc' B h1)
      _ ≤ _ := pow_le_pow_right₀ b1Impl (Nat.le_add_left _ _)
  refine ⟨n1.trans (pow_le_pow_right₀ b1Impl (Nat.le_add_right _ _)), fun γ h e' => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · exact (hK' _ (idealIdentity_26 h).1 y m i j).trans (e' ▸ n2Impl :)
  · have := hK' _ (idealIdentity_26 (inv_mem h)).1 y' m' i j
    rw [show idealIdentity ℝ γ⁻¹ *ᵥ y' = y from e' ▸ arithmeticActionIdentity_2 γ y, mul_comm (1 + ‖y‖)] at this
    exact this.trans n2Impl

theorem subringInProof_26 (D : Dt) : Nonempty (MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) := MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.ex L.lieInProof_3 L.lieInProof_6 OptimalSubvarieties.UniformizingMaps.Q.differentiableAtGtFderiv D

theorem detLog (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) : ∃ K : ℝ, 0 < K ∧ ∀ v η, K * ‖v - c.cd D.y₀‖ ≤ η → η ≤ 1 / 2 → Eqv D (1 + 2 * η) D.y₀ (c.pt v) := by
  obtain ⟨m, e, -⟩ := c.bij.2 _ MonodromyFramework.AlgImpl.memConnectedComponentInMemMem
  obtain ⟨s, s0, hs⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.normBoundInProof_7 (pderivEqTotalDegree (D := D) MonodromyFramework.AlgImpl.memConnectedComponentInMemMem)
  have analyticAtGtPolynomial : MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.AnalyticAtAnalyticAtFunSumCondition ℝ (fun v => D.summableGtExp (c.pt v)) (c.cd D.y₀) :=
    .existsCharZeroIsAlgClosed (.mul (.const _) (.add (.const _) (.smul (.sNeMass (.ad D.L (c.analyticAtGtPolynomial.1 _ m))) 2)))
  obtain ⟨C, C0, h⟩ := (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (analyticAtGtPolynomial i) : AnalyticAt ℝ
    (fun v i j => D.summableGtExp (c.pt v) i j) _).differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ, δ0, h⟩ := Metric.eventually_nhds_iff.1 h.bound
  refine ⟨D.n ^ 2 * C / s + 1 / δ, by positivity, fun v η h1 h2 x => ?_⟩
  have n := norm_nonneg (v - c.cd D.y₀)
  have n1 : 0 ≤ D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ := by positivity
  have n2Impl : 0 ≤ 1 / δ * ‖v - c.cd D.y₀‖ := by positivity
  rw [add_mul] at h1
  have h3 := h (y := v) (by
    rw [dist_eq_norm, ← div_lt_one δ0, div_eq_inv_mul, ← one_div]; linarith)
  rw [e] at h3
  have h4 : |x ⬝ᵥ (D.summableGtExp (c.pt v) - D.summableGtExp D.y₀) *ᵥ x| ≤ _ := normBoundInProof_4 (norm_le_pi_norm x) fun i => normBoundInProof_4
    (fun j => (norm_le_pi_norm _ j).trans ((norm_le_pi_norm _ i).trans h3)) (norm_le_pi_norm x)
  have h5 := h4.trans (le_trans (le_of_eq (by field_simp)) (mul_le_mul (show D.n ^ 2 * C / s * ‖v - c.cd D.y₀‖ ≤ η by linarith)
    (hs x) (by positivity) (by linarith)))
  rw [sub_mulVec, dotProduct_sub, abs_le] at h5
  have q0 := valueNonneg_12 (D := D) MonodromyFramework.AlgImpl.memConnectedComponentInMemMem x
  have hValuePos_3 : 0 ≤ η := by linarith
  have := mul_nonneg hValuePos_3 q0
  exact ⟨by linarith, by nlinarith [mul_nonneg this (sub_nonneg.2 h2), mul_le_mul_of_nonneg_left h5.1 hValuePos_3]⟩

theorem polynomialIdentity_2 (D : Dt) : ∃ K : ℝ, 0 < K ∧ ∀ (β : ℂ → MatrixMvPolynomialCondition D.n ℝ) z (R : ℝ), Set.MapsTo β (ball z R) D.X →
    AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) (ball z R) → ∀ t ∈ ball z R, K * (‖t - z‖ / R) ≤ 1 / 2 →
      Eqv D (1 + 2 * (K * (‖t - z‖ / R))) (β z) (β t) := by
  obtain ⟨c⟩ := subringInProof_26 D
  obtain ⟨K, K0, h⟩ := detLog c
  obtain ⟨F, -, hF⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  obtain ⟨ρ, ackBound_4, hρ⟩ := c.op.2.2.1.subset_closedBall_lt 0 (c.cd D.y₀)
  refine ⟨K * ρ, by positivity, fun β z R m analyticAtGtPolynomial t ht l => ?_⟩
  obtain ⟨a, ha, e⟩ := algebraicIndependentEqZero (m (mem_ball_self (pos_of_mem_ball ht)))
  have ha' := AutomorphicForms.P.fderivIdentityMulNonsingInv ha
  have e' : a⁻¹ *ᵥ β z = D.y₀ := e ▸ (appEqS ha.1 _).1
  have d : DifferentiableOn ℂ (fun u => c.cd (a⁻¹ *ᵥ β u)) (ball z R) :=
    ((AdelicGaloisAction.Ab.aevalDistinct c L.lieInProof_3 L.lieInProof_6 ha').comp (f := fun u => F (D.co D.y₀ (β u)))
      (fun u hu => ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval F _).comp (analyticAtGtPolynomial u hu)).differentiableAt.differentiableWithinAt)
      fun u hu => Set.mem_of_eq_of_mem (hF _ (m hu)) (c.bij.2 _ (m hu)).1).congr fun u hu => by
        rw [Function.comp_apply, hF _ (m hu), (c.bij.2 _ (m hu)).2.1]
  have s := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := ρ) d (fun u hu => by
    beta_reduce; rw [e']; exact hρ (c.bij.2 _ (ha'.2 _ (m hu))).1) ht
  rw [e', dist_eq_norm, dist_eq_norm] at s
  have := eqvInProof_3 ha.1 (h _ _ ((mul_le_mul_of_nonneg_left s K0.le).trans_eq (by ring)) l)
  rwa [e, (c.bij.2 _ (ha'.2 _ (m ht))).2.1, (appEqS ha.1 _).2] at this

theorem polynomialIdentityExistsNatGe : supportMonomialSubalgebraCondition := fun D => by
  obtain ⟨K, K0, h⟩ := polynomialIdentity_2 D
  obtain ⟨c, hc⟩ := exists_nat_ge (2 * K)
  refine ⟨c, fun β z R m analyticAtGtPolynomial t ht => ?_⟩
  have l : 0 < R - ‖t - z‖ := sub_pos.2 (mem_ball_iff_norm.1 ht)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * K * ‖t - z‖ / (R - ‖t - z‖))
  have n0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨w, rfl⟩ : ∃ w, t = z + n * w := ⟨(t - z) / n, by
    rw [mul_div_cancel₀ _ (by exact_mod_cast n0.ne'), add_sub_cancel]⟩
  have finrankEqProd : ∀ k : ℕ, ‖z + k * w - z‖ = k * ‖w‖ := fun k => by rw [add_sub_cancel_left, norm_mul, norm_natCast]
  rw [finrankEqProd] at l hn ⊢
  have finsuppStrictBound := norm_nonneg w
  have l1 : 2 * K * ‖w‖ ≤ R - n * ‖w‖ := le_of_mul_le_mul_left (by rw [div_lt_iff₀ l] at hn; linarith) n0
  suffices ∀ k : ℕ, k ≤ n → Eqv D ((R / (R - k * ‖w‖)) ^ c) (β z) (β (z + k * w)) from this n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, sub_zero, add_zero, div_self (pos_of_mem_ball ht).ne', one_pow]
    exact eqvInProof_28
  | succ k ih =>
    have k1Impl := mul_le_mul_of_nonneg_right (show (k : ℝ) + 1 ≤ n by exact_mod_cast hk) finsuppStrictBound
    have k2Impl : 0 ≤ k * ‖w‖ := by positivity
    obtain ⟨r, hr⟩ : ∃ r, r = R - k * ‖w‖ := ⟨_, rfl⟩
    have r1 : 0 < r - ‖w‖ := by linarith
    have tendstoGtAtTop : 0 < r := by linarith
    have intermediateFieldFrame : 0 < R := by linarith
    have s : ball (z + k * w) r ⊆ ball z R := ball_subset_ball' (by rw [dist_eq_norm, finrankEqProd]; linarith)
    have b : z + k * w + w ∈ ball (z + k * w) r := by rw [mem_ball_iff_norm, add_sub_cancel_left]; linarith
    have := h β _ r (m.mono_left s) (analyticAtGtPolynomial.mono s) _ b (by
      rw [add_sub_cancel_left, ← mul_div_assoc, div_le_iff₀ tendstoGtAtTop]; linarith)
    rw [add_sub_cancel_left] at this
    have := eqvY (by positivity) (by positivity) (hr ▸ ih (Nat.le_of_succ_le hk)) (eqvInProof_4 (κ' := (r / (r - ‖w‖)) ^ c)
      (m (s (mem_ball_self tendstoGtAtTop))) (m (s b)) (by
        have p : 0 ≤ ‖w‖ / r := by positivity
        calc _ ≤ 1 + c * (‖w‖ / r) := by nlinarith
          _ ≤ _ := one_add_mul_le_pow (by linarith) c
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (by
            rw [one_add_div tendstoGtAtTop.ne', div_le_div_iff₀ tendstoGtAtTop r1]; nlinarith) c) this)
    rw [← mul_pow, div_mul_div_cancel₀ tendstoGtAtTop.ne', hr] at this
    rwa [Nat.cast_succ, Nat.cast_succ, add_one_mul, add_one_mul, ← add_assoc, ← sub_sub]

variable {g : MatrixMvPolynomialMatrixZeroLocus}
theorem subalgebraSubring_4 {a : AnalyticOnNhdBallMapsToKroneckerData g} (ha : a.subalgebraSubring) (γ : submoduleAddSubmonoid g) : (a.valuationStrictBound γ).subalgebraSubring :=
  ⟨ha.1, (analyticOnNhdSubmodule γ).comp ha.2.1 ha.2.2, fun _ h => submoduleMembership_82 γ (ha.2.2 h)⟩
theorem boundCondition_4 {k : ℕ} {a b : AnalyticOnNhdBallMapsToKroneckerData g} (h : BoundCondition InrInlCondition_2 k a b) (γ : submoduleAddSubmonoid g) : BoundCondition InrInlCondition_2 k (a.valuationStrictBound γ) (b.valuationStrictBound γ) :=
  h.map (AnalyticOnNhdBallMapsToKroneckerData.valuationStrictBound γ) fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨subalgebraSubring_4 h1 γ, subalgebraSubring_4 h2 γ, h3, h4, fun _ ht => congrArg (submoduleInProof_13 γ) (h5 ht)⟩
theorem monoInterSubsetLeft {a b : AnalyticOnNhdBallMapsToKroneckerData g} (ha : a.subalgebraSubring) (hc : b.c = a.c) (hR : b.R = a.R) (h : Set.EqOn a.β b.β (ball a.c a.R)) :
    InrInlCondition_2 a b := by
  have := ha.1
  refine ⟨ha, ⟨hR ▸ ha.1, ?_, ?_⟩, ?_, ?_, h.mono Set.inter_subset_left⟩
  · rw [hc, hR]
    exact ha.2.1.congr isOpen_ball h
  · rw [hc, hR]
    exact ha.2.2.congr h
  · rw [hc, hR, sub_self, norm_zero, min_self]
    positivity
  · rw [hc, hR, sub_self, sub_self, abs_zero, norm_zero]

theorem mulMemOfReal (u : supportMonomialSubalgebraCondition) (D : Dt) : ∃ c : ℕ, ∀ (g : MatrixMvPolynomialMatrixZeroLocus) (R : PrImpl D g) (a : AnalyticOnNhdBallMapsToKroneckerData g), a.subalgebraSubring → ∀ t ∈ closedBall a.c (a.R / 2), ∀ j,
    Eqv D (2 ^ c) (R.pt j (a.β a.c)) (R.pt j (a.β t)) := (u D).imp fun c h g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact eqvInProof_4 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.analyticAtGtPolynomial j).comp ha.2.1 ha.2.2) t b)

theorem subMemSubmodule : MatrixAnalyticOnNhdCondition_2 := fun u _ D => (mulMemOfReal u D).imp fun c h g R k a ha => by
  refine ⟨?_, fun Γ A m γ hA ⟨L, hL, locInProof_63, hγ⟩ => ?_⟩
  · induction k with
    | zero => exact fun b hb => boundConditionIff.1 hb ▸ ⟨ha, by rw [zero_add, mul_one]; exact h g R a ha⟩
    | succ k ih =>
      intro b' hb
      obtain ⟨b, hb, h1, h2, h3, -, h5⟩ := boundConditionIff_2.1 hb
      have r := h1.1
      have h6Impl : b'.c ∈ closedBall b.c (b.R / 2) := by
        rw [mem_closedBall_iff_norm, norm_sub_rev]
        linarith [min_le_left b.R b'.R]
      refine ⟨h2, fun t ht j => ?_⟩
      have := (ih b hb).2 _ h6Impl j
      rw [h5 ⟨closedBall_subset_ball (half_lt_self r) h6Impl, mem_ball_self h2.1⟩] at this
      rw [Nat.mul_succ, pow_add]
      exact eqvY (by positivity) (by positivity) this (h g R b' h2 t ht j)
  have key : BoundCondition InrInlCondition_2 (L.length * (k + 1) + 1) a (a.valuationStrictBound L.prod.1) := by
    clear hL hγ
    induction L with
    | nil =>
      rw [List.length_nil, zero_mul, zero_add]
      exact boundConditionIff_3.2 (monoInterSubsetLeft ha rfl rfl fun t _ => (submoduleEqV_2 _).symm)
    | cons δ L ih =>
      have h3 := ((hA δ (locInProof_63 δ List.mem_cons_self)).trans (boundCondition_4 (ih fun x hx => locInProof_63 x (List.mem_cons_of_mem _ hx))
        δ.1)).trans (boundConditionIff_3.2 (monoInterSubsetLeft (b := a.valuationStrictBound (δ.1 * L.prod.1)) (subalgebraSubring_4 (subalgebraSubring_4 ha _) _) rfl rfl fun t ht =>
          (submoduleIdentity_82 _ _ (ha.2.2 ht)).symm))
      rw [List.prod_cons, List.length_cons]
      convert h3 using 1
      ring
  subst hγ
  exact key.mvPolynomialIdentity_6 (by gcongr) (monoInterSubsetLeft (subalgebraSubring_4 ha _) rfl rfl fun _ _ => rfl)

end PureShimura.MonodromyBounds.PbImpl
