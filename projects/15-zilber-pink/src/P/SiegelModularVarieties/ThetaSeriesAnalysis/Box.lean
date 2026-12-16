import P.SiegelModularVarieties.ThetaSeriesAnalysis.ContDiffPiAdj

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.AdjContDiffPiTheory
open MixedSiegelBounds MixedSiegelBounds.C SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.P SiegelOptimalBounds.DeprecatedContDiffTheory Matrix Complex Filter Topology Finset
open MixedSiegelBounds.C.GroundNumberFieldCondition_5 hiding symInProof topEqLam
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 subringInProof_5 SubringPullCondition_3)
variable {g : ℕ}

def Box (τ : Pt g) (z : expSym g) (w : ℂ) : Prop := ∃ α : Fin g → ℝ, (∀ j, |α j| ≤ 3) ∧
  (fun i => (z i).im) = τ.map im *ᵥ α ∧ (∀ i, |(z i).re| ≤ 2 * (g + 2) ^ 2) ∧ |w.re| ≤ 2 * (2 * (g + 2) ^ 2)

theorem symInProof (mvPolynomialEqT : CardAlgOfSizeCondition) {τ : Pt g} (h : IsSymmMatrixCondition_3 τ) {z : expSym g} {w : ℂ} (powBoundCastInjective : Box τ z w) {K l : ℝ} (hK : K = 6 * (g + 2) ^ 2)
    (hl : 2 * ∑ i, ∑ j, |(τ i j).im| + 1 - w.im / K ^ 2 ≤ l) : IsSymmMatrixCondition_3 (sym (natDegreeEqQ (isTranscendenceBasisEqTrdeg τ) ((K : ℂ)⁻¹ • z) (w / K ^ 2 + l * I))) := by
  obtain ⟨α, a1, a2, a3, a4Impl⟩ := powBoundCastInjective
  have subIsSymm : sym (isTranscendenceBasisEqTrdeg τ) = τ := symIdentity_2 h.1
  have g0Impl : (0 : ℝ) ≤ g := g.cast_nonneg
  have K0 : 0 < K := by rw [hK]; positivity
  refine (mvPolynomialEqT g _ _ _ (K⁻¹ • α)).2 (subIsSymm.symm ▸ h) (fun i => ?_) ?_ (fun i => ?_) (funext fun i => ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, ← ofReal_inv, re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.2 K0), inv_mul_le_iff₀ K0]
    nlinarith [a3 i]
  · rw [← ofReal_pow, add_re, div_ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_div, abs_of_pos (pow_pos K0 2),
      div_le_iff₀ (pow_pos K0 2)]
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K by nlinarith) K0.le]
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 K0), mul_left_comm, inv_mul_le_iff₀ K0]
    nlinarith [mul_le_mul_of_nonneg_left (a1 i) (show (0 : ℝ) ≤ g + 1 by positivity)]
  · rw [subIsSymm, mulVec_smul, ← a2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← ofReal_inv, im_ofReal_mul, smul_eq_mul]
  · rw [← ofReal_pow, add_im, div_ofReal_im, mul_I_im, ofReal_re]
    simp only [matrixInProof_43, subIsSymm]
    linarith

theorem topEqLam {M R b : ℕ} (valuationLtOne : SiegelOptimalBounds.ValuationCondition (g + 1) M b) (hb : b ≤ R) {n o : ℕ}
    (hn : n ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2) (ho : o ≤ R * R + 1) : 2 * (6 * (g + 2) ^ 2) < M ∧ 9 * (R * R) ≤ E 4 R ∧
      o * (M ^ (g + g) * ((g + 1) * (g + 1)) + M ^ (g + g) * ((g + 1) * (g + 1)) + n) + o ≤ E 4 R := by
  have hR : ContainsSpecialLinearImpl R := valuationLtOne.factorialBound.mono hb
  have h1 : g + 2 < 2 ^ (g + 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 + (g + 2) * 2) ≤ iteratedTower 2 (g + 1 + 8) := Nat.pow_le_pow_right two_pos (by
    show _ ≤ 2 ^ (g + 2 + 7); rw [pow_add 2 (g + 2)]; omega)
  have h3 := (monotoneNatOfLeSuccAddBoundLe (show 2 ≤ 3 by norm_num) (g + 1 + 8)).trans valuationLtOne.low
  have h4 := Nat.pow_lt_pow_left h1 two_ne_zero
  rw [pow_add, pow_mul] at h2
  have m : M ^ (2 * g) ≤ R := (Nat.pow_le_pow_right (by omega) (by omega)).trans (valuationLtOne.le.2.trans hb)
  have a : ∀ j, Le j R R := fun _ => Le.subInProof_2 le_rfl
  have g1 : Le 0 R (g + 1) := Le.subInProof_2 (valuationLtOne.subalgebraBound_2.trans hb)
  have oneMemPow : Le 2 R o := (Le.add ((a 0).mul (a 0)) Le.ackBound : Le 2 R (R * R + 1)).lamInProof_2 ho
  have m1 : Le 2 R (M ^ (g + g) * ((g + 1) * (g + 1))) := (Le.subInProof_2 (two_mul g ▸ m)).mul (g1.mul g1)
  have n1 : Le 4 R n := (Le.add (Le.mul (Le.pow g1 Le.ackBound) (Le.subInProof_2 m)) Le.ackBound : Le 4 R ((g + 1) ^ 2 * M ^ (2 * g) + 2)).lamInProof_2 hn
  exact ⟨by omega, up (integralBoundEqMin hR (Le.mul Le.ackBound ((a 0).mul (a 0)) : Le 2 R (9 * (R * R))).mono),
    up (integralBoundEqMin hR (((oneMemPow.mono (k := 5)).mul (((m1.add m1).mono (k := 4)).add n1)).add (oneMemPow.mono (k := 6))).mono)⟩

theorem gen (schemeSetting : ExpSymExpCondition) (elimEqMonomial : IntermediateFieldInrInlCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (adj : OneTraceCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (schemeSettingLim : SubmoduleSymCondition_3) (mvPolynomialEqT : CardAlgOfSizeCondition) (nz : subgroupInProof_19) (rangeExacts : SubmoduleDenCondition_2) (degreeEqPow : SubmoduleCardCondition_2)
    (lim : SubringCharZeroCondition_2) {M b R : ℕ} (valuationLtOne : SiegelOptimalBounds.ValuationCondition (g + 1) M b) (hb : b ≤ R) {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]
    (spanBoundSubmodule : Fintype.card I ≤ 9 * (R * R)) (cN : Fintype.card N ≤ R * R + 1) (y2 : SubringPullCondition_3 4 (submoduleInProof_190 I)) {τ : (I → ℝ) → Pt g}
    {Z : N × Bool → (I → ℝ) → expSym g} {U : N × Bool → submoduleExt I} (maxInProof : ∀ i j, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => τ x i j)
    (finCasesExacts : ∀ k i, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => Z k x i) (submoduleExpSym : ∀ k, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => U k x) (ofRealInv : ∀ x, IsSymmMatrixCondition_3 (τ x))
    (powBoundCastInjective : ∀ k x, Box (τ x) (Z k x) (U k x)) (z0 : ∀ o x, Z (o, false) x = 0) (ofRealInv_2 : ∀ o x, U (o, true) x = 0) (p0 : N)
    (u0 : ∀ x, U (p0, false) x = 0) : ∃ L₂, (∀ u ∈ submoduleInProof_190 I, u ∈ L₂) ∧ SubringPullCondition_3 (E 4 R) L₂ ∧ SubmoduleCardCondition_3 L₂ 14 (E 4 R) ∧ (∀ x, isTranscendenceBasisEqTrdeg (τ x) ∈ mvPowerSeries g) ∧
      (∀ o a, StdElimCondition L₂ 1 fun x => finsuppAntidiagIffDegree M a (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x)) ∧
        ∀ o, StdElimCondition L₂ 1 fun x => ex (U (o, false) x / 2) := by
  classical
  have hM1 : submoduleInProof_23 (g + 1) M := ⟨valuationLtOne.low, dvd_trans ⟨16, rfl⟩ valuationLtOne.dvd⟩
  have hM : submoduleInProof_23 g M := ⟨(succPowLePowRightLe 3 (by omega)).trans valuationLtOne.low, hM1.2⟩
  obtain ⟨Λ, _, _, L, T, t1, t2, t3Impl, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra⟩ := schemeSettingLim.2 _ M b valuationLtOne
  obtain ⟨ν, _, den, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := rangeExacts g M hM
  have cs : ∀ n, Fintype.card (matrixInProof_34 n) ≤ n * n := fun n => by
    simpa using Fintype.card_subtype_le fun p : Fin n × Fin n => p.1 ≤ p.2
  obtain ⟨n1, n2Impl, toNNRealSubmodule⟩ := topEqLam valuationLtOne hb j1Impl cN
  have intermediateFieldFrame : 65536 ≤ R := valuationLtOne.factorialBound.mono hb
  have matrixGeneralLinearGroup_2 : g + 1 ≤ R := valuationLtOne.subalgebraBound_2.trans hb
  have CoreConditionGeneralPosition : M ≤ R := valuationLtOne.le.1.trans hb
  have dEqAdd : 65536 * R ≤ R * R := Nat.mul_le_mul_right R intermediateFieldFrame
  have e3Impl : E 3 b ≤ E 4 R := up (stepIffWIdentityLe 3 hb)
  have e4 : E 4 b ≤ E 4 R := stepIffWIdentityLe 4 hb
  generalize E 4 R = B at n2Impl toNNRealSubmodule e3Impl e4 ⊢
  choose Φ cf hΦ using degreeEqPow g M _ hM1 n1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 6 * (g + 2) ^ 2 := ⟨_, rfl⟩
  have K1 : ((6 * (g + 2) ^ 2 : ℕ) : ℝ) = K := by rw [hK]; push_cast; rfl
  have K0 : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 (by rw [hK]; positivity)
  rw [← ofReal_natCast, K1] at hΦ
  have subIsSymm : ∀ x, sym (isTranscendenceBasisEqTrdeg (τ x)) = τ x := fun x => symIdentity_2 (ofRealInv x).1
  have fractionRingAlgebraMap : ∀ x, isTranscendenceBasisEqTrdeg (τ x) ∈ mvPowerSeries g := fun x => schemeSettingLim.1 _ _ ((subIsSymm x).symm ▸ ofRealInv x)
  have jd : ∀ k x, (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z k x) ∈ JdImpl g M := fun k x =>
    let ⟨α, a1, a2, _⟩ := powBoundCastInjective k x; ⟨fractionRingAlgebraMap x, nz g M hM _ (fractionRingAlgebraMap x) _ α a1 ((subIsSymm x).symm ▸ a2)⟩
  have w1Impl : ∀ p, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => isTranscendenceBasisEqTrdeg (τ x) p := fun p => maxInProof _ _
  have w2Impl : ∀ (z : ℂ) k i, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => (z • Z k x) i := fun z k i => mulGt_10 z (finCasesExacts k i)
  have submoduleInProof_20 : ∀ k, StdElimCondition (submoduleInProof_190 I) (3 * g + 9) fun x => U k x / K ^ 2 := fun k => by
    simpa only [div_eq_inv_mul] using mulGt_10 ((K : ℂ) ^ 2)⁻¹ (submoduleExpSym k)
  have pc := fun k a => submoduleExtIdentity_2 (fun p => (submoduleExt_3 casesOnInProof_4 (w1Impl p) y2).1) (fun i => (submoduleExt_3 casesOnInProof_4 (w2Impl _ k i) y2).1)
    fun x => (hValuationSubringGtPowerSeries a).1 _ (jd k x)
  have valuationLtOne_3 := fun k => submoduleExtIdentity (submoduleExt_3 casesOnInProof_4 (submoduleExpSym k) y2).1
  have hs := fun x k l h => vMembership_6 schemeSetting (schemeSettingLim.1 _ _ (symInProof mvPolynomialEqT (ofRealInv x) (powBoundCastInjective k x) (l := l) hK h))
  obtain ⟨L₁, a1, a2, a3, -⟩ := (casesOnInProof_4 I (submoduleInProof_190 I) 0 0 0 0).2.2.2.2 _ fun (a : (N × Bool) × subringInProof_17 g M) x =>
    ex (U a.1 x / 2) * finsuppAntidiagIffDegree M a.2 (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z a.1 x)
  have s1 : ∀ a : (N × Bool) × subringInProof_17 g M, ContDiffSubmoduleExtCondition fun x =>
      ex (U a.1 x / 2) * finsuppAntidiagIffDegree M a.2 (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z a.1 x) :=
    fun a k => ((valuationLtOne_3 a.1).1 k).mul ((pc a.1 (.inl (.inr a.2))).1 k)
  have k1Impl := lim I Λ _ _ _ L L₁ 10 B T
    (fun q k x => natDegreeEqQ (isTranscendenceBasisEqTrdeg (τ x)) ((K : ℂ)⁻¹ • Z k x) (U k x / K ^ 2 + (-Real.log q / Real.pi : ℝ) * Complex.I))
    (fun q a v => Real.exp (Real.pi * (-Real.log q / Real.pi) * K ^ 2) * ∑ d, cf a d * finsuppAntidiagIffDegree M d (v, 0)) _
    (fun a p => Φ a.2 (natDegreeEqQ (isTranscendenceBasisEqTrdeg (τ p.1)) ((K : ℂ)⁻¹ • Z a.1 p.1) (U a.1 p.1 / K ^ 2), p.2))
    (by omega) (leRfl_10 t2 e3Impl) t3Impl (by omega) (by
      simp only [Fintype.card_prod, Fintype.card_bool]; omega)
    (by have := (cs (g + 1)).trans (Nat.mul_le_mul matrixGeneralLinearGroup_2 matrixGeneralLinearGroup_2); omega) t1 (fun p => addMem (powBoundInProof_10 p) e3Impl) (fun t => (univPiFinset t).2)
    (fun q k p => addMem (lastCasesGt mvPolynomialEqT w1Impl (w2Impl _ k) (addGt_21 (submoduleInProof_20 k) (zGt _ _)) p) (by omega))
    (fun q a => ⟨mulGt_10 _ (sumGt_6 _ fun d => mulGt_10 _ (addMem (submoduleIffSubalgebra d) e4)), fun t =>
      .const_mul (.fun_sum fun d _ => .const_mul (differentiableAtGt_10 schemeSetting mvPolynomialSubring hM1 d (univPiFinset t).1) _) _⟩) s1
    (fun a x => by
      obtain ⟨u1, primrecGtUnpair⟩ := (hΦ a.2 _ _ _).1 (fractionRingAlgebraMap x) ⟨_, hs x a.1 _ le_rfl⟩
      refine ⟨u1.comp (x, 0) (((contDiff_pi.2 fun p => (submoduleExt_3 casesOnInProof_4 (lastCasesGt mvPolynomialEqT w1Impl (w2Impl _ a.1) (submoduleInProof_20 a.1) p) y2).1 1).comp
        contDiff_fst).prodMk contDiff_snd).contDiffAt, primrecGtUnpair.trans ?_⟩
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 K0), smul_smul, mul_inv_cancel_right₀ K0])
    (fun x₀ => by
      refine (eventually_congr (.of_forall fun p => imp_forall_iff)).2 (eventually_all.2 fun k => ?_)
      obtain ⟨h, hh⟩ : ∃ h : (I → ℝ) → ℝ, h = fun x => 2 * ∑ i, ∑ j, |(τ x i j).im| + 1 - (U k x).im / K ^ 2 :=
        ⟨_, rfl⟩
      have ch : Continuous h := hh ▸ ((continuous_const.mul (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_im.comp ((submoduleExt_3 casesOnInProof_4 (maxInProof _ _) y2).1 0).continuous).abs)).add continuous_const).sub
          ((continuous_im.comp ((submoduleExt_3 casesOnInProof_4 (submoduleExpSym k) y2).1 0).continuous).div_const _)
      filter_upwards [(ch.comp continuous_fst).continuousAt.eventually_lt continuousAt_const (lt_add_one (h x₀)),
        continuous_snd.continuousAt.eventually_lt continuousAt_const (Real.exp_pos (-((h x₀ + 1) * Real.pi)))] with p p1 p2 p0
      have hl : h p.1 ≤ -Real.log p.2 / Real.pi := p1.le.trans ((le_div_iff₀ Real.pi_pos).2
        (le_neg.1 ((Real.log_le_iff_le_exp p0).2 p2.le)))
      rw [hh] at hl
      refine ⟨ltOfLeOfNeSubAddCancel _ (symInProof mvPolynomialEqT (ofRealInv _) (powBoundCastInjective k _) hK hl), fun a => Eq.trans ?_ ((hΦ a _ _ _).2 _ (hs _ k _ hl))⟩
      rw [mul_div_cancel₀ _ Real.pi_ne_zero, neg_neg, Real.exp_log p0]) a1
  obtain ⟨L₂, c1, c2, c3Impl, ofNatCond⟩ := (casesOnInProof_4 I (submoduleInProof_190 I) B 0 0 0).2.2.2.2 (N × ((subringInProof_17 g M ⊕ subringInProof_17 g M) ⊕ ν) ⊕ N)
    (Sum.elim (fun a x => Sum.elim (prodEqMul M) (fun a p => (den a p)⁻¹) a.2
      (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x)) fun o x => ex (U (o, false) x / 2))
  have x0 : ex (0 / 2) = 1 := by simp [ex]
  have m1 : ∀ o a, StdElimCondition L₁ 1 fun x => prodEqMul M a (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z (o, true) x) := by
    rintro o (a | a)
    · simpa only [z0, u0, smul_zero, x0, one_mul, prodEqMul,
        Sum.elim_inl] using a3 ((p0, false), a)
    · simpa only [ofRealInv_2, x0, one_mul, prodEqMul, Sum.elim_inr] using a3 ((o, true), a)
  have k2Impl := adjAddGt adj (by omega) k1Impl (fun f hf k => by
      rcases a1 f hf with u | ⟨a, rfl | rfl⟩
      exacts [(y2 f u).1 k, reCLM.contDiff.comp (s1 a k), imCLM.contDiff.comp (s1 a k)])
    (by simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] using toNNRealSubmodule)
    (by
      rintro (a | o)
      exacts [(pc _ _).1, (valuationLtOne_3 _).1])
    (by
      rintro (⟨o, a | a⟩ | o)
      · exact ⟨_, _, addMem (m1 o a) (by omega), zGt _ 1, fun x => ⟨one_ne_zero, one_mul _⟩⟩
      · obtain ⟨⟨P, p1, p2⟩, p3Impl⟩ := j2Impl a
        exact ⟨_, _, zGt _ 1, addMem ((casesOnInProof_4 I L₁ 1 _ 0 0).2.2.2.1 _ _ P (m1 o) p1) (by omega), fun x => by
          rw [← p2 _ (jd _ x)]; exact ⟨p3Impl _ (jd _ x), mul_inv_cancel₀ (p3Impl _ (jd _ x))⟩⟩
      · obtain ⟨z, -, hz⟩ := elimEqMonomial g M 0 0 hM.aIdentity hM.starIdentity
        refine ⟨_, _, addMem (sumGt_6 univ fun d => mulGt_10 (z d) (a3 ((o, false), d, none, none))) (by omega), zGt _ 1,
          fun x => ⟨one_ne_zero, ?_⟩⟩
        have e : (fun u : expSym g => aevalEqZero none u * aevalEqZero none u * ez 0 u) = 1 := funext fun u => by simp [aevalEqZero, ez]
        simp only [z0, smul_zero, finsuppAntidiagIffDegree, e, mul_left_comm (z _), ← mul_sum, ← mul_div_assoc (z _), ← sum_div,
          ← hz 1 (expSym_11 schemeSetting) _ (vMembership_6 schemeSetting (fractionRingAlgebraMap x)), Sum.elim_inr]
        rw [mul_comm, P.powerSeries, div_self (intermediateFieldNeZero_3 mvPolynomialSubring hM (fractionRingAlgebraMap x) 0)])
    fun f hf => (c1 f hf).imp_left (a2 f)
  exact ⟨L₂, c2, (ofNatCond (casesOnInProof y2 (by omega)) (by
    rintro (a | o)
    · refine ⟨(pc _ _).1, fun j => ?_⟩
      have d := fun ξ => show StdElimCondition L₂ (M * 1) fun x => fderiv ℂ (Sum.elim (prodEqMul M) (fun a p => (den a p)⁻¹) a.2)
          (isTranscendenceBasisEqTrdeg (τ x), (2 * Real.pi * Complex.I) • Z (a.1, true) x) ξ by
        obtain ⟨P, p1, p2⟩ := (hValuationSubringGtPowerSeries a.2).2 ξ
        rw [funext fun x => p2 _ (jd (a.1, true) x)]
        exact (casesOnInProof_4 I L₂ 1 M 0 0).2.2.2.1 _ _ P (fun b => c3Impl (.inl (a.1, b))) p1
      rw [Sum.elim_inl, (pc (a.1, true) a.2).2 j]
      exact addMem (addGt_21 (sumGt_6 _ fun p => addGtMul (addMemNegMem c2 ((submoduleExt_3 casesOnInProof_4 (w1Impl p) y2).2 j)) (d _))
        (sumGt_6 _ fun i => addGtMul (addMemNegMem c2 ((submoduleExt_3 casesOnInProof_4 (w2Impl _ _ i) y2).2 j)) (d _))) (by omega)
    · refine ⟨(valuationLtOne_3 _).1, fun j => ?_⟩
      rw [Sum.elim_inr, (valuationLtOne_3 (o, false)).2 j]
      exact addMem (mulGt_10 _ (addGtMul (c3Impl (.inr o)) (addMemNegMem c2 ((submoduleExt_3 casesOnInProof_4 (submoduleExpSym _) y2).2 j)))) (by omega))), k2Impl, fractionRingAlgebraMap,
    fun o a => c3Impl (.inl (o, .inl (.inr a))), fun o => c3Impl (.inr o)⟩

end MixedShimuraBounds.AdjContDiffPiTheory
