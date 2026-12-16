import P.SiegelModularVarieties.AnalyticZeroLoci.AnalyticAtBij

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.valuationSubringInProof
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.Dt PureShimura.H PureShimura.Z.subringInProof
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (StarCastGtCondition cardEqT BasisAevalIdentityCondition)
variable {s : ℕ} {w : CsImpl s} {D : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {C : D.BaseBaseIsAlgebraicYData} {k : ℕ}

variable (D) in
def SummableSubMembershipCondition (Ψ : MatrixMvPolynomialCondition D.n ℝ → ℝ) (e : ℕ) (u : D.subMembership 3 → ℝ) : Prop := (∀ y, 0 ≤ Ψ y) ∧ Summable u ∧ (∀ γ, 0 ≤ u γ) ∧ ∀ y ∈ D.X,
  (∀ γ : D.subMembership 3, Ψ (arithmeticAction γ.1 y) ≤ (1 + ‖y‖) ^ e * u γ) ∧ ∃ δ : D.subMembership 3, ∀ γ : D.subMembership 3, Ψ (arithmeticAction γ.1 y) ≤ u (γ * δ)
lemma measurableGtMvPolynomial (cn : BasisAevalIdentityCondition) (mult : supportMonomialSubalgebraCondition_2) (detIdentity_11 : ballInProof_2) (isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i) : ∃ e, ∀ (n : ℕ) (C₀ : ℝ), 0 ≤ C₀ →
    ∃ u, SummableSubMembershipCondition D (fun y => C₀ * polynomialMvPolynomial_6 (C.θ 3) (C.𝒯 3) k n y * cardEqT D y ^ e) e u := by
  obtain ⟨e, u, injectiveIdentity, hu⟩ := mult D
  refine ⟨e, fun n C₀ C0 => ?_⟩
  obtain ⟨C₁, h⟩ := detIdentity_11 D _ _ _ k (b3Impl C) isHomogeneousIdentity (e + n)
  have g0Impl : ∀ y, 0 ≤ cardEqT D y ^ e := fun y => pow_nonneg (norm_nonneg _) e
  have u0 : ∀ γ, 0 ≤ u γ := fun γ => nonneg_of_mul_nonneg_right ((g0Impl _).trans (hu _ AutomorphicForms.P.mvPolynomialEqSum γ)) (by positivity)
  refine ⟨fun γ => C₀ * |C₁| * u γ, fun y => mul_nonneg (mul_nonneg C0 (valueNonneg_162 n)) (g0Impl y), injectiveIdentity.mul_left _,
    fun γ => mul_nonneg (by positivity) (u0 γ), fun y m => ?_⟩
  obtain ⟨δ, d, b⟩ := h y m
  have oneMemPow := AutomorphicForms.P.logBound_2 (arithmeticAction δ y)
  have powBoundInProof : 1 ≤ 1 + ‖C.θ 3 y‖ ^ 2 * cardEqT D y ^ k := le_add_of_nonneg_right (by unfold AutomorphicForms.cardEqT; positivity)
  have b1Impl : polynomialMvPolynomial_6 (C.θ 3) (C.𝒯 3) k n y * (1 + ‖arithmeticAction δ y‖) ^ e ≤ |C₁| := by
    refine le_trans ?_ (b.trans (le_abs_self _))
    rw [polynomialMvPolynomial_6, mul_assoc, mul_pow, mul_comm (_ ^ n)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ oneMemPow (e.le_add_right n)) (pow_le_pow_right₀ powBoundInProof (n.le_add_left e))
      (by positivity) (by positivity)) idealMvPolynomial_2.mvPolynomialNonneg
  have b2Impl := (le_mul_of_one_le_right (valueNonneg_162 n) (one_le_pow₀ oneMemPow)).trans b1Impl
  simp only [fun γ : D.subMembership 3 => arithmeticActionIdentity_66 cn (b3Impl C) isHomogeneousIdentity γ.2 m n]
  refine ⟨fun γ => (mul_le_mul (mul_le_mul_of_nonneg_left b2Impl C0) (hu y m γ) (g0Impl _) (by positivity)).trans_eq (by ring),
    (⟨δ, d⟩ : D.subMembership 3)⁻¹, fun γ => ?_⟩
  have := hu _ (addSubgroupMembership d m) (γ * (⟨δ, d⟩ : D.subMembership 3)⁻¹)
  rw [← AutomorphicForms.P.arithmeticActionIdentity, show (γ * (⟨δ, d⟩ : D.subMembership 3)⁻¹).1 * δ = γ.1 from inv_mul_cancel_right _ _] at this
  refine (mul_le_mul_of_nonneg_left this (mul_nonneg C0 (valueNonneg_162 n))).trans ?_
  rw [← mul_assoc, mul_assoc C₀]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b1Impl C0) (u0 _)

variable {M a i q m e e' : ℕ} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ} {c₀ : Fin (C.r M)} {c₁ : Fin (C.r 3)} {I : Fin s → Fin (C.r 3)}
  {β : CsImpl s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ} {F : (CsImpl s → CsImpl c.N) → CsImpl s → ℂ} {Ψ : MatrixMvPolynomialCondition D.n ℝ → ℝ}
  {u : D.subMembership 3 → ℝ} {p : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {z : CsImpl s → CsImpl c.N} (K : existsSingle_2 (C.θ 3) i c₁ (D.submoduleSubmodule U p) F q m e' Ψ) (J : SummableSubMembershipCondition D Ψ e u)
  (L : MatrixZModCondition M 𝒜) (A0Impl : 𝒜 0 = 1) (evalEqFderiv : ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i) (p1 : C.θ 3 p c₁ ≠ 0)
include K J L A0Impl evalEqFderiv p1
lemma summableBound (h : mvPowerSeries_2 (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (l : KInProof c z 𝒜 c₀ β w) :
    ∃ v : D.subMembership M → ℝ, Summable v ∧ ∀ᶠ w' in 𝓝 w, ∀ γ : D.subMembership M, ‖matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ z) w'‖ ≤ v γ := by
  obtain ⟨x, x1, finValuation⟩ := oneBound_131 h.1 i
  obtain ⟨a1, a2, -⟩ := l.self_of_nhds
  have injectiveIdentity : Summable fun γ : D.subMembership M => u ⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩ := J.2.1.comp_injective
    (i := fun γ : D.subMembership M => (⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩ : D.subMembership 3)) fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have valuationLePow : ∀ᶠ w' in 𝓝 w, 1 + ‖c.pt (z w')‖ ≤ 1 + ‖c.pt (z w)‖ + 1 := (continuousAt_const.add ((c.analyticAtGtPolynomial.1 _ a2).continuousAt.comp
    a1.continuousAt).norm).eventually_le_const (lt_add_one _)
  refine ⟨_, (injectiveIdentity.mul_left ((1 + ‖c.pt (z w)‖ + 1) ^ e)).mul_left (x ^ e'), ?_⟩
  filter_upwards [finValuation, l.eventually_nhds, h.2, valuationLePow] with w' finValuation l y r γ
  have := toLinearMapToAddMonoidHom K J.1 L A0Impl evalEqFderiv l (A := hasFDerivAtIdentity s) analyticAt_const x1 (fun j _ => finValuation j) c₁ γ.2
  have o := aevalEqZero_21 y.1 (X (.inr (0, c₁, c₁)) - 1) (by
    rw [map_sub, aeval_X, map_one, show subringMembership C M 𝒜 c₀ p _ = _ from congrFun (subringMembershipIdentity_2 A0Impl c₁ p) c₁, totalDegreeEqAeval, div_self p1, sub_self])
  rw [map_sub, aeval_X, map_one, sub_eq_zero] at o
  rw [o, show of (hasFDerivAtIdentity s w') = 1 from Matrix.ext fun a b => by simp [hasFDerivAtIdentity, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
    one_mul, mul_one] at this
  exact this.trans (mul_le_mul_of_nonneg_left (((J.2.2.2 _ (bijSubMembershipMem l.self_of_nhds.2.1)).1 ⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r e) (J.2.2.1 _))) (by positivity))
lemma inrGt_2 (mvPolynomialEqT : CardAlgOfSizeCondition) (subMembership : SubringSubCondition) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) (f1 : ∀ z z' w, z =ᶠ[𝓝 w] z' → F z w = F z' w)
    (f2 : ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω → AnalyticAt ℂ (F z) w) (nz : ∀ z, endInProof c (C.θ 3) c₁ p I z →
      ∑' γ : D.subMembership M, matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ z) (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ≠ 0) :
    MvPolynomialEvalCondition_26 (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun j => .inr (0, c₁, j) := by
  classical
  obtain ⟨T, hT, t0⟩ := (baseInProof_5 L C).model.aevalIdentity_3 p hp
  obtain ⟨Ξ, powerSeriesCoeff_13⟩ : ∃ Ξ : (CsImpl s → _) → CsImpl s → ℂ, ∀ β w z, KInProof c z 𝒜 c₀ β w → Ξ β w = ∑' γ : D.subMembership M, matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ z) w :=
    ⟨fun β w => ∑' γ : D.subMembership M, matrixGtCoeff c (D.submoduleSubmodule U p) F (arithmeticActionBij c γ (Classical.epsilon fun z => KInProof c z 𝒜 c₀ β w)) w, fun β w z l =>
      (l.toPIdentity L mvPolynomialEqT (Classical.epsilon_spec (p := fun z => KInProof c z 𝒜 c₀ β w) ⟨z, l⟩)).elim fun γ g =>
        subMembershipIdentity_18 f1 g.1 (l.mono fun _ k => k.2.1) g.2⟩
  refine ⟨∏ j ∈ T, X (.inl j), Ξ, m, i, e', ∑' γ, u γ, ?_, fun β w h n => ?_, fun β h e => ?_⟩
  · simp only [map_prod, eval_X]
    exact Finset.prod_ne_zero_iff.2 fun j hj => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0
  · simp only [map_prod, eval_X] at n
    obtain ⟨x, m, x0, e⟩ := (subMembership D C M _ 𝒜 c₀ L p hp p0).1 _ h.2.self_of_nhds.1 ⟨T, hT, n⟩
    obtain ⟨z, l, -⟩ := lift (c := c) L mvPolynomialEqT subMembership hp p0 hT h n m x0 e
    refine ⟨fun β' k => (powerSeriesCoeff_13 β' w z ((l.and k).mono fun _ k => ⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.trans k.2⟩)).trans
      (powerSeriesCoeff_13 β w z l).symm, ?_, fun A x monotoneIterateOfIdLeAckLe x1 finValuation j => ?_⟩
    · obtain ⟨v, mvPolynomialInProof_9, hvImpl⟩ := summableBound K J L A0Impl evalEqFderiv p1 h l
      obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.eventually_nhds_iff_ball.1 (hvImpl.and l)
      exact (analyticAtGtSum_2 tendstoGtAtTop mvPolynomialInProof_9 (fun γ => differentiableOnSubmoduleSubmodule f2 fun w' k => ⟨analyticAtInProof_21 γ.2 (hr w' k).2.2.1 (hr w' k).2.1, (arithmeticActionIdentity_55 γ.2 (hr w' k).2.2.1).1⟩)
        fun γ w' k => (hr w' k).1 γ).congr (l.eventually_nhds.mono fun w' k => (powerSeriesCoeff_13 β w' z k).symm)
    obtain ⟨δ, hδ⟩ := (J.2.2.2 _ (bijSubMembershipMem l.self_of_nhds.2.1)).2
    have inj : Function.Injective fun γ : D.subMembership M => (⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩ : D.subMembership 3) * δ := fun _ _ k =>
      Subtype.ext (congrArg Subtype.val (mul_right_cancel k) :)
    rw [powerSeriesCoeff_13 β w z l, ← tsum_mul_left, ← tsum_mul_right, mul_comm (∑' γ, u γ)]
    exact (tsum_of_norm_bounded ((J.2.1.comp_injective inj).hasSum.mul_left (x ^ e')) fun γ =>
      (toLinearMapToAddMonoidHom K J.1 L A0Impl evalEqFderiv l monotoneIterateOfIdLeAckLe x1 finValuation j γ.2).trans (mul_le_mul_of_nonneg_left (hδ ⟨γ, subMembershipLePow (aevalIdentity_8 L) γ.2⟩) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj J.2.1 J.2.2.1 inj) (by positivity))
  obtain ⟨e1, z, l, b⟩ := uniformBounds_33 (c := c) mvPolynomialEqT subMembership L A0Impl hp p0 h e
  rw [powerSeriesCoeff_13 β _ z l, e1]
  exact nz z b

omit K J L A0Impl evalEqFderiv p1
theorem impSymInjInd : AnaConditionCondition := by
  intro impSym injInd sec subringInProof_26 minpolyIdentity cn _ _ _ mult mulCommLinearMap tb detIdentity_11 jt mvPolynomialEqT bijAnalyticAtPiIff conclusionInProof subMembership D C p hp c₁ p1
  obtain ⟨c, -⟩ := subringInProof_26 D
  obtain ⟨k, -, hk⟩ := (b3Impl C).full
  have isHomogeneousIdentity : ∀ i, D.subringInProof_4 3 k fun y => C.θ 3 y i := fun i =>
    mul_one k ▸ (hk 1 _).2 ⟨X i, isHomogeneous_X _ _, fun y _ => (eval_X _).symm⟩
  obtain ⟨s, I, bas⟩ := existsAlgebraicIndependentFind (totalDegreeEqAeval (C.θ 3) c₁ p)
  have ex : ∀ {M a} {𝒜 : Fin (a + 1) → FlipCondition D.n ℚ}, MatrixZModCondition M 𝒜 → 𝒜 0 = 1 → ∃ c₀, C.θ M p c₀ ≠ 0 ∧
      MvPolynomialMemEvalIsPrimeData (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧ ∃ β z, mvPowerSeries_2 (subringMembership C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β
        (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ∧ KInProof c z 𝒜 c₀ β (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ∧ endInProof c (C.θ 3) c₁ p I z := fun {M a 𝒜} L A0Impl => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((baseInProof_5 L C).model.ne p hp)
    have b : MvPolynomialMemEvalIsPrimeData (subringMembership C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [MvPolynomialMemEvalIsPrimeData, show (subringMembership C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (subringMembershipIdentity_2 A0Impl c₁ p)]
      exact ⟨bas.1, fun j => ((subMembership D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, pairIdentity, hf⟩ := sec s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ artinLSeriesLocalResolutionDataEq pairIdentity
    obtain ⟨e, z, l, r⟩ := uniformBounds_33 (c := c) mvPolynomialEqT subMembership L A0Impl hp p0 h (v.self_of_nhds artinLSeriesLocalResolutionDataEq).symm
    rw [e] at h l
    exact ⟨c₀, p0, b, β, z, h, l, r⟩
  obtain ⟨_, M₁, 𝒜₁, m1, a1, l1, -⟩ := conclusionInProof D 1 one_pos
  obtain ⟨-, -, -, -, z, -, -, colIdentity⟩ := ex (l1 _ m1 dvd_rfl) a1
  obtain ⟨v1, v2, -⟩ := c.bij.2 p hp
  have idealEqTop : z (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I) ∈ c.Ω := colIdentity.2.1 ▸ v1
  obtain ⟨U, inlEqMvPolynomial, hDenThreePos, den⟩ := bijAnalyticAtPiIff D 3 _ _ _ three_pos dvd_rfl (b3Impl C) c s _ I z c₁ p hp bas colIdentity.1 colIdentity.2.1 p1 colIdentity.2.2
  obtain ⟨ρ, g, ind, tb⟩ := tb D c U p inlEqMvPolynomial
  obtain ⟨i, ρ', σ, P, finsuppStrictBound⟩ := injInd s c.N ρ (fun a w => D.castGt (g a) (c.pt (z w))) z _
    (fun a => analyticAtGt_24 minpolyIdentity (AutomorphicForms.P.castGtMembership cn _) colIdentity.1 idealEqTop) colIdentity.1 (injectiveFderiv minpolyIdentity (b3Impl C) hp p1 colIdentity) fun b h => ind b (den ρ g b h)
  obtain ⟨C₁, e₁, tb⟩ := tb s i ρ' σ P
  obtain ⟨T, hT, t0⟩ := (b3Impl C).model.aevalIdentity_3 p hp
  obtain ⟨e, hj⟩ := measurableGtMvPolynomial cn mult detIdentity_11 isHomogeneousIdentity
  obtain ⟨n, q, m, e', C₀, q0, C0, K⟩ := cardFactorial (c₁ := c₁) impSym minpolyIdentity cn mulCommLinearMap jt (b3Impl C) isHomogeneousIdentity hp hT tb e
  obtain ⟨u, J⟩ := hj (1 + 2 * T.card) C₀ C0
  obtain ⟨a, M₀, 𝒜, m0, A0Impl, L, evalEqFderiv⟩ := conclusionInProof D q q0
  have f1 := selfOfNhdsMonoEq (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have statement_eq_proof_type := fun z' (b : endInProof c (C.θ 3) c₁ p I z') γ => eventuallyCongrMonoEq (W := D.submoduleSubmodule U p) f1
    ((pairIdentitySecEq sec mvPolynomialEqT (b3Impl C) hp p1 bas colIdentity b).fun_comp fun v => c.cd (arithmeticAction γ (c.pt v)))
  obtain ⟨M, M0, d, nz⟩ := computableGtTail (a := fun γ => matrixGtCoeff c (D.submoduleSubmodule U p) (hcoordEachInl (C.θ 3) g P σ T c₁ n) (arithmeticActionBij c γ z) (totalDegreeEqAeval (C.θ 3) c₁ p ∘ I)) m0 (by
    obtain ⟨c₀, -, -, β, z', h, l, b⟩ := ex (L _ m0 dvd_rfl) A0Impl
    obtain ⟨v, mvPolynomialInProof_9, hvImpl⟩ := summableBound K J (L _ m0 dvd_rfl) A0Impl evalEqFderiv p1 h l
    exact mvPolynomialInProof_9.of_norm_bounded fun γ => (congrArg norm (statement_eq_proof_type z' b γ).symm).trans_le (hvImpl.self_of_nhds γ)) (by
    rw [eventuallyCongrMonoEq (z := arithmeticActionBij c 1 z) (z' := z) f1 ((colIdentity.1.continuousAt.eventually (c.op.1.mem_nhds idealEqTop)).mono fun w h =>
      (congrArg c.cd (AutomorphicForms.P.arithmeticActionEqEval _)).trans (c.bij.1 _ h).2), matrixGtCoeff, if_pos hDenThreePos, hcoordEachInl, colIdentity.2.1, v2]
    exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n finsuppStrictBound))
  obtain ⟨c₀, p0, b, -⟩ := ex (L M M0 d) A0Impl
  exact ⟨M, a, s, 𝒜, c₀, I, A0Impl, L M M0 d, p0, b, inrGt_2 K J (L M M0 d) A0Impl evalEqFderiv p1 mvPolynomialEqT subMembership hp p0 f1 (analyticAtInProof_28 minpolyIdentity cn (b3Impl C) n)
    fun z' b' => (tsum_congr fun γ : D.subMembership M => statement_eq_proof_type z' b' γ).trans_ne nz⟩

end PureShimura.Z.valuationSubringInProof
