import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition2
import P.SiegelModularVarieties.AnalyticDiscs.MulActionUniv2
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits
open Matrix Complex Filter Topology Metric SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData HsInProof)
open MvPolynomial (eval)

theorem normLeExp_16 {d : Type} [Fintype d] {Z : ℝ} {w : d → ℂ} (h : ExpElimCondition Z w) : ‖w‖ ≤ Real.exp Z := by
  obtain ⟨q, a, hq, -, ha⟩ := h
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos Z).le).2 fun i => ?_
  rw [(ha i).2, norm_div, Complex.norm_intCast, Complex.norm_natCast]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast hq)).trans (ha i).1
theorem rationalPoint {d : Type} {Z Z' : ℝ} {w : d → ℂ} (h : ExpElimCondition Z w) (hZImpl : Z ≤ Z') : ExpElimCondition Z' w := by
  obtain ⟨q, a, hq, h1, ha⟩ := h
  have := Real.exp_le_exp.2 hZImpl
  exact ⟨q, a, hq, h1.trans this, fun i => ⟨(ha i).1.trans this, (ha i).2⟩⟩
theorem expIdentity_10 (u : ℂ) : ‖ex u‖ = Real.exp (-(2 * Real.pi * u.im)) := by
  rw [ex, Complex.norm_exp]; simp

theorem shortUniq (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (powBoundLeTrans : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) (analyticOnNhdInProof_2 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_5) (analyticOnNhdInProof_3 : SequenceOfBlowupsCondition.MvPolynomialSubgroupCondition_4) (uniq : MvPolynomialSubgroupCondition_16) (mvPolynomialEqT : SubringMatrixCondition_3)
    (move : IsAlgClosedCharZeroCondition_3) (two : MeasurableSpaceMeasureCondition) (smImpl : MatrixCondition_3) (uniqInProof_4 : TopologicalSpaceMvPolynomial_2) (uniqInProof_3 : MvPolynomialIsPreconnectedCondition_2) (uniqInProof_2 : TopologicalSpaceMvPolynomial_3) (ha2Impl : BallEqvCondition) (valuationEqOne_5 : AevalIdentityArithmeticAction) (ch : EqvSymCondition)
    (ind : BallAlgebraicIndependentCondition) (bp : MvPolynomialBallCondition) : MvPolynomialSubgroupCondition_44 := by
  classical
  obtain ⟨c₁, bp⟩ := bp
  obtain ⟨C, short⟩ := existsMvPolynomialSubgroup_2 withReducibleInProof_5 analyticOnNhdInProof_2 uniq mvPolynomialEqT move two smImpl ch
  obtain ⟨c, hc⟩ := powBoundInProof_229 c₁ C 0
  refine ⟨c, fun G G' d e _ _ X h S Γ f π hX heightLeFinrank hz hS hcon hO hf => ?_⟩
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, hNeInProof, hD, ho, hfin, hnon, hcard, hsep, logHeightLeNum⟩ :=
    bp d h X hX heightLeFinrank (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := hNeInProof a (mem_ball_self hε) I iMembership
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hHahnSeriesIdentity : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hLamIdentity_3 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hC3 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY hHahnSeriesIdentity hLamIdentity_3 hC3 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖mvPolynomialEqLam r a I‖ ≤ Real.exp Y := by
    have := normLeExp_16 (logHeightLeNum 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 hHahnSeriesIdentity)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := normLeExp_16 (logHeightLeNum 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (mvPolynomialEqLam r a I + o) (mvPolynomialEqLam r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 hHahnSeriesIdentity]
  have y1Impl : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp hC3
  have hRLeY : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have maxInProof : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have ofRealInv : ‖mvPolynomialEqLam r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, hok, hc0, hR, hk, hMulEqMulLeMulOfNonnegLeft_3, hLogBound_36, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg hHahnSeriesIdentity))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (powBoundLeTrans _ _ e _ S Γ hS hcon.nonempty _ hb)
    (joinedInUniv withReducibleInProof_5 hS analyticOnNhdInProof_2 uniqInProof_4 uniqInProof_3 uniqInProof_2 hcon.isPreconnected hD ho)
  have hAddLePmin : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hk3 := (powLeExp_11 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ submoduleInProof_11 G' := hok.2.2 (by rw [hc0]; exact mem_ball_self hok.1)
  obtain ⟨ε', hε', valuationAlgebraMap_5⟩ := existsBallG withReducibleInProof_5 hS ha2Impl hf hb ofRealInv
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have hBallSubsetBallIdentity := hNeInProof y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : mvPolynomialEqLam r y I ∈ ball (mvPolynomialEqLam r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have logInProof_154 : ∀ u ∈ HsInProof, ‖mvPolynomialEqLam r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (mvPolynomialEqLam r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, expIdentity_10, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖mvPolynomialEqLam r a I‖ := norm_le_pi_norm (mvPolynomialEqLam r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨hFieldTermLeMul, hbrImpl⟩ := adjoinIffDetMatrix withReducibleInProof_5 analyticOnNhdInProof_3 uniq hS hO hBallSubsetBallIdentity
  obtain ⟨T₀, hT₀, hTS, hAInProof_3⟩ := hO (mvPolynomialEqLam r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, AnalyticOnNhdSubfieldCondition S r y β ∧ β I = inrIdentity γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : submoduleInProof_9 G' → submoduleInProof_9 G''), AnalyticOnNhd ℂ F (submoduleInProof_11 G') → Set.MapsTo F (submoduleInProof_11 G') (submoduleInProof_11 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', e3Impl⟩ := valuationAlgebraMap_5 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := hFieldTermLeMul I iMembership _ (hS.intermediateFieldAlgebraicNumbers γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := valuationEqOne_5 G''
    have m1 : f (inrIdentity γ.1 q').1 ∈ submoduleInProof_11 G' :=
      hf.mem (mvPolynomialEqLam r a I, inrIdentity γ.1 q') (hS.intermediateFieldAlgebraicNumbers γ.1 γ.2 _ hq') (show ‖mvPolynomialEqLam r a I‖ ≤ _ by linarith)
    have prodEqMul : f (β I).1 ∈ submoduleInProof_11 G' := hf.mem _ (hβ.2 I iMembership) (logInProof_154 I iMembership)
    obtain ⟨oneMemPow, powBoundInProof⟩ := ((ch _ k a₀ hok).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ oneMemPow).1 _ powBoundInProof).2.1
    have e6 : f (inrIdentity γ.1 q').1 = submoduleInProof_13 (π γ) (f q'.1) := hf.zMod_5 γ (mvPolynomialEqLam r a I, q') hq'
    rw [hc0, e0, ← e6] at e2
    have e4 := e3Impl γ.1 γ.2 G'' F hF hF'
    rw [← e1] at e4
    have e5 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ hAddLePmin e2).2.2.1 3 _ zero_le_three e4
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' prodEqMul)).2 _ (by linarith) e5).2.1 _ hk3
  choose β γ hγ hβ hWeightNotMem hNotMemEraseIdentity using h1
  have h2 := fun i => (hbrImpl _ (hβ i)).2
  choose mapsToIdentity T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, mapsToIdentity, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, hBallSubsetBallIdentity, hT₀, hβ, fun β' hβ' => ?_, hFieldTermLeMul, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, logInProof_154, by linarith, hok, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, hMulEqMulLeMulOfNonnegLeft_3, hLogBound_36,
    fun m Q hQ hm => rationalPoint (logHeightLeNum m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, hNotMemEraseIdentity⟩
  have hq := hβ'.2 I iMembership
  obtain ⟨δ, hδ, hmem⟩ := hAInProof_3 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (hbrImpl _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [hWeightNotMem, Equiv.symm_apply_apply, ← inrIdentityIdentity_2 withReducibleInProof_5 hS _ hδ hq, inrIdentityEqQ_3 withReducibleInProof_5 hS (Γ.mul_mem (hγ _) hδ) hq]

end OptimalSubvarieties.ThetaGaloisOrbits
