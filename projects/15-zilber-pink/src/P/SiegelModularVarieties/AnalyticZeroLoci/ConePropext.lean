import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleCompletionCondition
import P.SiegelModularVarieties.AnalyticZeroLoci.ExistsRatNearIsAlgebraicRat
import P.PureShimuraBounds.ZariskiClosureBounds.DenIsIntegral
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraVarieties.SiegelSets.NsmulMemCastSmulEqNsmul

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.TendstoPureDiagonalApplyNeTheory
open PureShimura PureShimura.Z PureShimura.H Matrix
open PureShimura.AutomorphicForms (cardEqT)
variable {D : Dt} {R R' M M' k : ℕ} {C : D.BaseBaseIsAlgebraicYData} {α : FlipCondition D.n ℚ}

theorem ofNatLeSubsemiringDep (h : mvPowerSeries_3 D R) (l : R ≤ R') : mvPowerSeries_3 D R' :=
  ⟨logLePow_3 h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => impOfNatLe (h.2.2 i) l⟩
theorem aevalEquivEqMinpoly (h : D.subsemiringDep D α) : submoduleInProof_31 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (matrixInProof_4 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.subDep 0 ≤ ⊥) u), mulVec_zero]
theorem zMembershipEqMatrix : zMembership_4 C M M' α = MatrixCardCondition D.X (C.θ M) fun y => C.θ M' (matrixInProof_4 α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem polynomialEqMatrix (a b : memPts D.n) (x : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction (a * b) x = arithmeticAction a (arithmeticAction b x) := by
  unfold arithmeticAction
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem hasDerivAtGtAeval (x : MatrixMvPolynomialCondition D.n ℝ) : arithmeticAction 1 x = x := by
  unfold arithmeticAction
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem mvPolynomialPolynomial_2 (f : ∀ i, D.subringInProof_4 M k (C.θ M · i)) {t δ : memPts D.n} (h : δ ∈ D.subMembership M) {u} (g : zMembership_4 C M M (algebraMapIffMul t) u) : zMembership_4 C M M (algebraMapIffMul (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := subringInProof.addSubgroupMembership (inv_mem h) m
  have c : arithmeticAction δ (arithmeticAction δ⁻¹ x) = x := by rw [← polynomialEqMatrix, mul_inv_cancel, hasDerivAtGtAeval]
  have k : ∀ γ ∈ D.subMembership M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (arithmeticAction γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [subringInProof.arithmeticActionIdentity_13, polynomialEqMatrix, c, ← subringInProof.arithmeticActionIdentity_13]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem y0Impl (h : mvPowerSeries_3 D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.OptMemAlgebraicClosureIffTheory.denIsIntegral R _ (K.OptMemAlgebraicClosureIffTheory.algebraMapIff_2 Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem polyInProof_5 : SubmoduleCompletionExplicitCondition_5 := fun F S g nm red cone subringInProof_26 mult intermediateFieldSingleMembership dep minpolyIdentitySingleMembership fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ casesZero F R := fun R h => matrixEqTrace g h R
  have le : ∀ R, R ≤ F R := mulLePow_15 g (Nat.zero_le 9)
  have isUnitComap : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (lIdentity h).trans (mulLePow_15 g (by omega) _)
  have ofNatCond : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have expLeNorm : ∀ {R}, mvPowerSeries_3 D R → subringInProof 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, mvPowerSeries_3 D R → MvPolynomialMatrixCondition ℝ R (0 : MatrixMvPolynomialCondition D.n ℝ) := fun h j => AckLeAckLtAckRightTheory.subringCard (le_trans (by norm_num) h.1)
  have u1 : F R ≤ casesZero F R := up (j := 1) R (by omega)
  have primrecGtUnpair : F (F R) ≤ casesZero F R := up (j := 2) R (by omega)
  have hAckBound : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (subringInProof_26 D R _ sd le_rfl).1
  have toNNRealSubmodule := nm.nm D 3 R sd (expLeNorm sd)
  obtain ⟨k, hk, -, -, isHomogeneousIdentity, -⟩ := toNNRealSubmodule.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨logLePow_3 sd.1 (lR.trans u1), (isUnitComap ?_).trans primrecGtUnpair, k, hk.trans u1, isHomogeneousIdentity⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := ofNatCond (F R); have := toNNRealSubmodule.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ casesZero F R := ((finrankEqSubmodule (b := F R) (by omega) (by omega)).trans (mulLePow_15 g (by omega) _)).trans primrecGtUnpair
    rw [SiegelSetBounds.natDegreeNeEval_2, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := intermediateFieldSingleMembership D R _ sd u1 k isHomogeneousIdentity y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * cardEqT D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (arithmeticAction γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < casesZero F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := isUnitComap (by have := ofNatCond R; omega)
    refine ⟨_, b.1, (1 / casesZero F R) ^ casesZero F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := minpolyIdentitySingleMembership D (F R) _ (ofNatLeSubsemiringDep sd lR) primrecGtUnpair c hc _ ⟨my, (y0Impl sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (casesZero F R + m) _ (ofNatLeSubsemiringDep sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < casesZero F (casesZero F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : mvPowerSeries_3 D (casesZero F R + q) := ofNatLeSubsemiringDep sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize casesZero F R + q = T at s0 l sq ⊢
    have s1 := ofNatLeSubsemiringDep s0 (le T)
    have s2 := ofNatLeSubsemiringDep s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have valueEqZero_22 : subringInProof M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have hLogEqBy_30 : subringInProof M (F (F T)) := ⟨valueEqZero_22.1, valueEqZero_22.2.1, valueEqZero_22.2.2.trans (le _)⟩
    have powBoundInProof_57 := nm.nm D M _ s1 valueEqZero_22
    have hCone_7 := nm.nm D 3 _ s1 (expLeNorm s1)
    obtain ⟨k', -, -, -, hUniformBoundsEqBy, -⟩ := powBoundInProof_57.bs
    refine ⟨M, a, 𝒜, ZMembershipSubMembershipAnalyticAt.mono ⟨⟨lv, o⟩, ⟨isUnitComap ?_, impOfNatLe powBoundInProof_57.ζ (le _), impOfNatLe hCone_7.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := ofNatCond (F (F T)); have := powBoundInProof_57.r; have := hCone_7.r; have := s2.2.1.1; have := le (F T); omega
    · rw [zMembershipEqMatrix]
      exact wittVectorAddSubmonoid (nm.grImpl D D _ 0 M 3 _ s1 s1 valueEqZero_22 (expLeNorm s1) (sq i) (z0 s1) (aevalEquivEqMinpoly (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M valueEqZero_22.1 valueEqZero_22.2.2).2 γ (subringInProof.subMembershipMembership_2 hγ fun _ _ => one_dvd _)
      have e : zMembership_4 (S.C D) M M (algebraMapIffMul γ) = zMembership_4 (S.C D) M M (algebraMapIffMul t) := funext fun u => propext
        ⟨fun p => by simpa using mvPolynomialPolynomial_2 hUniformBoundsEqBy (inv_mem hδ) p, fun p => by simpa using mvPolynomialPolynomial_2 hUniformBoundsEqBy hδ p⟩
      rw [e, zMembershipEqMatrix]
      exact nm.grImpl D D _ 0 M M _ s2 s2 hLogEqBy_30 hLogEqBy_30 (fun i j => AckLeAckLtAckRightTheory.subringInProof_14 (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (aevalEquivEqMinpoly (subringInProof.subsemiringDep_4 t1))

theorem polySubmoduleCompletion : SubmoduleCompletionCondition_6 := fun sz F S g polyInProof_5 D R sd y k _ r i aevalMemSubmodule => by
  obtain ⟨c, h⟩ := polyInProof_5 D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.submoduleCompletion_2 g
  have g2 := N.submoduleCompletion_5 g1
  have hAckBound : 65536 ≤ R := sd.1
  have analyticAtInProof : R ≤ casesZero F R := mulLePow_15 g1 (Nat.zero_le 9) R
  have l1 : F R ≤ mvPolynomialPolynomial (casesZero F) R := (matrixEqTrace g (j := 1) (k := 99) (by omega) R).trans (matrixEqTrace g1 (j := 1) (k := casesZero F R) (by omega) R)
  have l2Impl : e ≤ casesZero (mvPolynomialPolynomial (casesZero F)) R := l.trans ((g2.mono l1).trans (matrixEqTrace g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i aevalMemSubmodule
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o l2Impl) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end PureShimuraBounds.Z.TendstoPureDiagonalApplyNeTheory
