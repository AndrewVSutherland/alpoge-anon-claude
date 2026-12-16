import P.PureShimuraVarieties.SiegelSets.EqvBij

set_option autoImplicit false
noncomputable section
namespace PureShimura.MonodromyBounds.PbImpl
open Matrix Complex PureShimura.Dt PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open SiegelModularVarieties.GaloisOrbitLemmas (Bd BoundCondition EvalGtMvPolynomialCondition evalGt pMemIdeal EvalGtNcardCondition CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam SubGenBotBotMemCases ArithmeticSubmoduleMatrixCondition SubmonoidCondition_2 Dv addMembership_5 iMembership)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
open Function.Periodic
variable {D : Dt}

theorem gEqInl {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ HsInProof, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem differentiableOnIdentity_2 {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ HsInProof, DifferentiableAt ℂ f u) (p : ∀ u ∈ HsInProof, f (u + m) = f u)
    (b : ∀ u ∈ HsInProof, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ HsInProof, F (qParam m u) = f u := by
  have valuationLtOne_3 : Function.Periodic (HsInProof.indicator f) m := fun u => by
    have e : u + m ∈ HsInProof ↔ u ∈ HsInProof := by simp [HsInProof]
    by_cases h : u ∈ HsInProof
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ HsInProof, DifferentiableAt ℂ (HsInProof.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ HsInProof := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (HsInProof.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' valuationLtOne_3 u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm valuationLtOne_3 (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := gEqInl hm h h0
    exact differentiableAt_cuspFunction hm.ne' valuationLtOne_3 (d' u hu)

theorem cutLinearMap {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem mapsToIdentity {m : ℝ} (hm : 0 < m) {β : ℂ → MatrixMvPolynomialCondition D.n ℝ} (mp : Set.MapsTo β HsInProof D.X)
    (analyticAtGtPolynomial : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) HsInProof) (p : ∀ u ∈ HsInProof, β (u + m) = β u) :
    ∃ β' : ℂ → MatrixMvPolynomialCondition D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ HsInProof, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := subringInProof_26 D
  obtain ⟨G, -, hG⟩ := MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => differentiableOnIdentity_2 (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval G _).comp (analyticAtGtPolynomial u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ HsInProof, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := gEqInl hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have prodEqMul : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ cutLinearMap c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (prodEqMul q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory.natDegreeNeEval c.B.mulVecLin _).comp (a q h)) fun q h => (MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c (prodEqMul q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.analyticAtGtPolynomial.1 _ (prodEqMul 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem piIsCompactClosedBall (n : ℕ) (B : ℝ) : {A : FlipCondition n ℤ | Bd B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem prodEqOne : MvPolynomialSubgroupCondition_24 := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp analyticAtGtPolynomial m0 univPiFinset p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ HsInProof := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [HsInProof] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have ContainsSpecialLinearPtsCondition := pos_of_mem_ball b
    exact eqvInProof_4 (mp (s (mem_ball_self ContainsSpecialLinearPtsCondition))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg ContainsSpecialLinearPtsCondition.le (by linarith))
      ((div_le_div_of_nonneg_left ContainsSpecialLinearPtsCondition.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (analyticAtGtPolynomial.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := eqvY (by positivity) (by positivity) (singleSubalgebra (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have finrankEqSubmodule : ∀ n : ℕ, ∀ u ∈ HsInProof, β (u + (n * m : ℕ)) = arithmeticAction (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (arithmeticActionEqEval _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (addMembership_5 u h _), ih, pow_succ']; exact (arithmeticActionIdentity _ _ _).symm
  have i0 := mp iMembership
  have rc : valuationSubringInProof_8 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', b1Impl, b2Impl, b3Impl⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, y1Impl⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((piIsCompactClosedBall D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have y0Impl : 0 < y := lt_of_le_of_lt (by positivity) y1Impl
    have finsuppSingle_3 : (y : ℂ) * I ∈ HsInProof := by simpa [HsInProof] using y0Impl
    lift γ to D.subMembership 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (piIsCompactClosedBall D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := eqvArithmeticAction γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (piIsCompactClosedBall _ _).mem_toFinset.2 ((((((he _ (arithmeticActionMembership γ (mp finsuppSingle_3))).2 _ (arithmeticActionMembership γ (mp (addMembership_5 _ finsuppSingle_3 _)))).2 _ this).2 B' b1Impl b2Impl
          (g2.trans b3Impl)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [finrankEqSubmodule j _ finsuppSingle_3, Subgroup.coe_mul, Subgroup.coe_mul, arithmeticActionIdentity, arithmeticActionIdentity, Subgroup.coe_inv, arithmeticActionIdentity_2])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.subMembership 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 univPiFinset fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have valuationLtOne_3 : T = 1 → ∃ b, subfieldInProof_3 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, a4Impl⟩ := mapsToIdentity m1 mp analyticAtGtPolynomial fun u hu => (p u hu).trans (h ▸ arithmeticActionEqEval _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => a4Impl _ (by simpa [HsInProof] using h))⟩, ?_⟩
    have q1Impl := norm_qParam_lt_one m1 iMembership
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 q1Impl)
    rw [a4Impl _ iMembership, sub_zero] at this
    refine eqvInProof_4 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (singleSubalgebra this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') univPiFinset fun n => ?_).1, fun h => (valuationLtOne_3 h).imp fun _ h => h.1,
    rc, p I iMembership ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have n2Impl : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have toNNRealSubmodule := norm_nonneg (β I)
    have powBoundInProof_3 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (addMembership_5 _ iMembership _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) powBoundInProof_3) ?_
      (le_trans (by linarith) powBoundInProof_3)).2 _ (T ^ n).2 (finrankEqSubmodule n I iMembership)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := valuationLtOne_3 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [arithmeticActionEqEval]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end PureShimura.MonodromyBounds.PbImpl
