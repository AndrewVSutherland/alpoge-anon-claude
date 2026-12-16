import P.SiegelModularVarieties.ThetaSeriesAnalysis.SchemeSettingAlg
import P.SiegelModularVarieties.ThetaSeriesAnalysis.All2
import P.SiegelModularVarieties.ThetaSeriesAnalysis.IsSymmMatrixCondition
import P.SiegelModularVarieties.ThetaSeriesAnalysis.SymLastCases

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g : ℕ}

theorem subgroupEquivIdentity_17 (schemeSetting : ExpSymExpCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (alg : ValuationConditionMvPolynomial_4) {M b : ℕ} (valuationLtOne : ValuationCondition g M b) :
    ∃ (φ : Option (inlInr_2 g M) → submoduleInProof_9 g → ℂ), ∃ δ s, (∀ a, φ (some a) = primrecGtUnpair_2 M a) ∧ SubmoduleMatrixCardSymData M (E 2 b) φ (maxLeRange M) δ (subgroupEquiv M) s := by
  classical
  have hM : submoduleInProof_23 g M := ⟨valuationLtOne.low, dvd_trans ⟨16, rfl⟩ valuationLtOne.dvd⟩
  obtain ⟨e1, e2, e3Impl⟩ := mvPolynomialSubring g M hM
  obtain ⟨analyticAtGtPolynomial, d⟩ := aevalEqPolynomial g M hM
  have op : IsOpen (mvPowerSeries g) := (schemeSetting g).2.2.2.2.1
  have factorialBoundIdentity := valuationLtOne.factorialBound
  have gb := valuationLtOne.subalgebraBound_2
  set N := Fintype.card (matrixInProof_34 g)
  have hN : N ≤ g * g := by simpa using Fintype.card_subtype_le fun p : Fin g × Fin g => p.1 ≤ p.2
  have hMulIdentityEqSqrt : N * 200 ≤ b := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (g + g + 8) ≤ iteratedTower 2 (g + 8) := Nat.pow_le_pow_right two_pos (by
      show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (monotoneNatOfLeSuccAddBoundLe (show 2 ≤ 3 by norm_num) (g + 8)).trans (valuationLtOne.low.trans valuationLtOne.le.1)
    rw [pow_add, pow_add] at h2
    nlinarith
  have b3Impl : ∀ {a}, a ≤ b * 9 → a ≤ E 2 b := fun h => up (integralBoundEqMin factorialBoundIdentity (((Le.subInProof_2 le_rfl).mul Le.ackBound).lamInProof_2 h))
  have b0Impl : 65536 ≤ b := factorialBoundIdentity
  let φ : Option (inlInr_2 g M) → submoduleInProof_9 g → ℂ := fun o => o.elim (fun v => (matrixInProof_32 M v).det⁻¹) (primrecGtUnpair_2 M)
  have finrankIdentity_2 : ∀ {k f}, valuationSubringInProof (primrecGtUnpair_2 M) k f → valuationSubringInProof φ k f := fun h => h.rename some fun _ => rfl
  have pd : valuationSubringInProof (primrecGtUnpair_2 M) (N * 200) fun v => (matrixInProof_32 M v).det := valuationSubringInProof.det fun p k => (d p).2.1 k
  have toExtInProof : ∀ v ∈ mvPowerSeries g, (matrixInProof_32 M v).det ≠ 0 := fun v hvImpl => (e3Impl v hvImpl).2.2.1
  have idealValuationSubring : ∀ k p, valuationSubringInProof φ (1 + N * 200) fun v => (matrixInProof_32 M v)⁻¹ k p := fun k p =>
    ((valuationSubringInProof.existsArithmeticAbelianHeights (φ := φ) none).mul (finrankIdentity_2 (valuationSubringInProof.det (A := fun v => (matrixInProof_32 M v).updateRow p (Pi.single k 1)) fun i j => by
      simp only [updateRow_apply]; split_ifs
      exacts [valuationSubringInProof.const _, (d i).2.1 j]))).congr fun v _ => detIdentity_12 _ k p
  let δ : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g := fun k v => ∑ p, (matrixInProof_32 M v)⁻¹ k p • XXImpl M p v
  have fd : ∀ (f : submoduleInProof_9 g → ℂ) k v, fderiv ℂ f v (δ k v) = ∑ p, (matrixInProof_32 M v)⁻¹ k p * fderiv ℂ f v (XXImpl M p v) := fun f k v => by
    simp only [δ, map_sum, map_smul, smul_eq_mul]
  have ad := (analyticOnNhdGtFderiv (X := 0) (b' := 0) op analyticAtGtPolynomial (fun a => (valuationSubringInProof.const 0).congr fun _ _ => by simp) pd).1
  choose Ω hGt_22 mvPowerSeriesPderiv using fun p => (d p).2.2
  refine ⟨φ, δ, fun v => (powerSeries M v)⁻¹, fun _ => rfl, ?_, ?_, e1, fun k v hvImpl => ?_,
    fun a k => ?_, fun k => ⟨fun v => ∑ p, (matrixInProof_32 M v)⁻¹ k p • Ω p v, fun i j => ?_, fun v hvImpl i j => ?_⟩, fun v hvImpl => ?_,
    fun i j v hvImpl => ?_, ?_, fun c => ⟨some (.inl c), fun v hvImpl => ⟨inv_ne_zero (intermediateFieldNeZero_3 mvPolynomialSubring hM hvImpl 0), ?_⟩⟩⟩
  · have hm : M ^ (g + g) ≤ b := by rw [← two_mul]; exact valuationLtOne.le.2
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    refine up (integralBoundEqMin factorialBoundIdentity ?_)
    repeat' first | exact Le.subInProof_2 hm | exact Le.subInProof_2 gb | (apply Le.mvPolynomialOfNat; decide) | apply Le.add | apply Le.mul
  · rintro (_ | a)
    exacts [fun v hvImpl => (ad v hvImpl).fun_inv (toExtInProof v hvImpl), analyticAtGtPolynomial a]
  · funext k'
    have := congrFun (congrFun (nonsing_inv_mul _ (toExtInProof v hvImpl).isUnit) k) k'
    rw [Matrix.one_apply] at this
    rw [Pi.single_apply, if_congr eq_comm rfl rfl, ← this, Matrix.mul_apply]
    simp only [δ, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  · have : ∀ p, valuationSubringInProof φ (N * 200 + 200 + 2) fun v => fderiv ℂ (φ a) v (XXImpl M p v) := fun p => by
      rcases a with _ | a
      · refine (((finrankIdentity_2 (analyticOnNhdGtFderiv op analyticAtGtPolynomial (d p).1 pd).2).mul ((valuationSubringInProof.existsArithmeticAbelianHeights none).mul (valuationSubringInProof.existsArithmeticAbelianHeights none))).existsCharZeroIsAlgClosed).congr fun v hvImpl => ?_
        exact (AnalyticAtFderivCondition_3.comp ⟨ad v hvImpl, rfl⟩ (analyticAt_inv (toExtInProof v hvImpl)) (hasDerivAt_inv (toExtInProof v hvImpl))).2.trans (by
          simp only [φ, Option.elim]; ring)
      · exact (finrankIdentity_2 ((d p).1 a)).mono (by omega)
    exact ((valuationSubringInProof.mprInProof Finset.univ fun p => (idealValuationSubring k p).mul (this p)).mono (b3Impl (by omega))).congr fun v _ => fd _ k v
  · exact ((valuationSubringInProof.mprInProof Finset.univ fun p => (idealValuationSubring k p).mul (finrankIdentity_2 (hGt_22 p i j))).mono (b3Impl (by omega))).congr fun v _ => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  · rw [fd, Matrix.mul_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun p _ => by rw [mvPowerSeriesPderiv p v hvImpl, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  · have powBoundInProof_14 := (e3Impl v hvImpl).2.1
    have h2 := mul_nonsing_inv _ powBoundInProof_14.isUnit
    have h3 : (intermediateFieldPowerSeries M v)⁻¹ᵀ * (intermediateFieldPowerSeries M v)ᵀ = 1 := by rw [← transpose_mul, h2, transpose_one]
    have hm : (ofRealIdentity_4 M v)ᵀ = ofRealIdentity_4 M v := by ext i j; simp [ofRealIdentity_4, mul_comm]
    refine ⟨SymplecticGroup.mem_iff'.1 (mul_mem (mul_mem ?_ ?_) ?_), ?_, ?_⟩
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, symEqTop]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, hm]
    · rw [SymplecticGroup.mem_iff']; simp [J, fromBlocks_multiply, fromBlocks_transpose, h2, h3]
    · simp [subgroupEquiv, fromBlocks_multiply]
    · simpa [subgroupEquiv, fromBlocks_multiply] using powBoundInProof_14
  · obtain ⟨k1Impl, k2Impl, k3⟩ := e2 i j v hvImpl
    have : (4 : ℝ) ≤ E 2 b := by exact_mod_cast b3Impl (a := 4) (by omega)
    exact ⟨k1Impl, k2Impl.trans this, fun Δ => (k3 Δ).trans
      (mul_le_mul_of_nonneg_right this (Finset.sum_nonneg fun _ _ => by positivity))⟩
  · rintro (_ | a)
    · obtain ⟨P, k1Impl, k2Impl, k3⟩ := alg g M b valuationLtOne _ _ (valuationSubringInProof.const 1) (pd.mono hMulIdentityEqSqrt) toExtInProof
      exact ⟨P, k1Impl, up k2Impl, fun v hvImpl => by have := k3 v hvImpl; simp only [one_div] at this; exact this⟩
    · obtain ⟨P, k1Impl, k2Impl, k3⟩ := alg g M b valuationLtOne _ _ ((valuationSubringInProof.existsArithmeticAbelianHeights a).mono (by omega)) (valuationSubringInProof.const 1) fun _ _ => one_ne_zero
      exact ⟨P, k1Impl, up k2Impl, fun v hvImpl => by have := k3 v hvImpl; simp only [div_one] at this; exact this⟩
  · rw [← ((schemeSetting g).2.2.2.2.2.2.2 M c v).2.1, mul_comm]; rfl

theorem subgroupEquivIdentity_2 (M : ℕ) (v : submoduleInProof_9 g) (i j : Fin g) : intermediateFieldPowerSeries M v i j = subgroupEquiv M v (.inr j) (.inr i) ∧
    prodMemF M v i j = (2 * Real.pi * I)⁻¹ * ((subgroupEquiv M v).toBlocks₂₂.det⁻¹ * ((subgroupEquiv M v).toBlocks₂₂.adjugate * (subgroupEquiv M v).toBlocks₂₁) i j) := by
  have a : (subgroupEquiv M v).toBlocks₂₂ = (intermediateFieldPowerSeries M v)ᵀ := by simp [subgroupEquiv, fromBlocks_multiply]
  have b : (subgroupEquiv M v).toBlocks₂₁ = (2 * Real.pi * I : ℂ) • (ofRealIdentity_4 M v * (intermediateFieldPowerSeries M v)⁻¹) := by simp [subgroupEquiv, fromBlocks_multiply]
  refine ⟨(congrFun₂ a j i).symm, ?_⟩
  rw [a, b, prodMemF, transpose_nonsing_inv, Matrix.mul_assoc, Matrix.inv_def (intermediateFieldPowerSeries M v)ᵀ, Ring.inverse_eq_inv', Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

end SiegelOptimalBounds.P

namespace MixedSiegelBounds.C
open SiegelModularVarieties SiegelOptimalBounds SiegelOptimalBounds.P SiegelOptimalBounds.DeprecatedContDiffTheory Matrix
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym)

theorem vEqW {g : ℕ} {u v : submoduleInProof_9 g} (e : sym u = sym v) : u = v :=
  funext fun p => (symLeMin _ p.2).symm.trans ((congrFun₂ e _ _).trans (symLeMin _ p.2))

theorem matrixBoundMetricMem {g : ℕ} (t : DeprecatedContDiffTheory.EncArrTopEncData g → ℝ) : mvPolynomialPolynomial_3 t ∈ mvPowerSeries g := (matrixBound_61 (Metric.mem_closedBall_self (by positivity))).1

theorem vMembership_35 (g : ℕ) (v : submoduleInProof_9 g) (h : IsSymmMatrixCondition_3 (sym v)) : v ∈ mvPowerSeries g := by
  obtain ⟨t, e⟩ := symEqP (ψ := fun _ => 0) (T := mvPolynomialPolynomial_3) (fun p u _ => ⟨analyticAt_const, by simp, fun Δ => by
    rw [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)⟩) (fun t => ⟨matrixBoundMetricMem t, add_zero _⟩) h
  exact vEqW e ▸ matrixBoundMetricMem t

theorem vMembershipToSubring (schemeSetting : ExpSymExpCondition) (mvPolynomialSubring : SubmoduleNonnegativeCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (alg : ValuationConditionMvPolynomial_4) (subDepRep : SubmoduleValuationSubringCondition_3) : SubmoduleSymCondition_3 := by
  refine ⟨vMembership_35, fun g M b₀ valuationLtOne => ?_⟩
  obtain ⟨toSubringInProof, adj, lin, -, casesOnInProof_4⟩ := BallEvalCondition_2.all
  obtain ⟨φ, δ, s, hφ, h⟩ := subgroupEquivIdentity_17 schemeSetting mvPolynomialSubring aevalEqPolynomial alg valuationLtOne
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := addLeNonnegative (cardLeMinpoly 2 (valuationLtOne.low.trans valuationLtOne.le.1))
  have factorialBoundIdentity : 65536 ≤ E 2 b₀ := valuationLtOne.factorialBound.E 2
  have b4Impl : E (1 + 2) b₀ ≤ E 4 b₀ := up le_rfl
  rw [addIdentity_3] at toNNRealSubmodule powBoundInProof_3
  change _ ≤ E 3 b₀ at toNNRealSubmodule powBoundInProof_3
  change E 3 b₀ ≤ _ at b4Impl
  generalize E 3 b₀ = B at toNNRealSubmodule powBoundInProof_3 b4Impl ⊢
  generalize E 4 b₀ = B' at b4Impl ⊢
  generalize E 2 b₀ = b at h n1 n2Impl toNNRealSubmodule powBoundInProof_3 factorialBoundIdentity
  have b1Impl : 500 * b ≤ B := by nlinarith
  obtain ⟨T, EvalPderivCondition, FlipClosedCondition, subringMvPowerSeries_5, Ti, TotalDegreeValuationSubringCondition_2, Tn⟩ := fderivLeNonnegative h.small h.dual
  obtain ⟨L₁, a1, a2, a3, a4Impl⟩ := step1Impl toSubringInProof adj casesOnInProof_4 h n1 toNNRealSubmodule EvalPderivCondition FlipClosedCondition TotalDegreeValuationSubringCondition_2
  obtain ⟨L₂, c1, c2, c3Impl, ofNatCond⟩ := step2Impl lin casesOnInProof_4 h n1 n2Impl toNNRealSubmodule powBoundInProof_3 EvalPderivCondition FlipClosedCondition TotalDegreeValuationSubringCondition_2 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (evalEqZero_3 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    Tn t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 a4Impl
  have g2 : ∀ i j, StdElimCondition L₂ 4 fun t => (subgroupEquiv M (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (FlipClosedCondition t).1).2
  obtain ⟨L₃, d1, d2, d3, mulLePow⟩ := addGt_29 adj casesOnInProof_4 (by omega) (show 4 * b ≤ B by omega)
    (addMem (cardGtDet g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) c3Impl ofNatCond
  refine ⟨DeprecatedContDiffTheory.EncArrTopEncData g, inferInstance, inferInstance, L₃, T, by rw [Fintype.card_sum, two_mul], mulLePow, fun f hf => (d3 f hf).1,
    fun t => ⟨(FlipClosedCondition t).1, Ti t⟩, fun v hvImpl => (subringMvPowerSeries_5 _ hvImpl).imp fun _ => vEqW, fun p => ?_, fun a => ?_⟩
  · have e : ∀ t, T t p = ((subgroupEquiv M (T t)).toBlocks₂₂.det)⁻¹ *
        ((subgroupEquiv M (T t)).toBlocks₁₂ * (subgroupEquiv M (T t)).toBlocks₂₂.adjugate) p.1.1 p.1.2 := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2, symLeMin _ p.2]
    rw [funext e]
    exact addMem (addGtMul d2 (addMemNegMem d1 (addGtMul_3 (fun i j => c2 (.inl i) (.inr j)) (cardGtAdjugate g2) _ _)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨P, p1, p2⟩ := subDepRep g M ⟨valuationLtOne.low, dvd_trans ⟨16, rfl⟩ valuationLtOne.dvd⟩ a.1 a.2.1 a.2.2 none none
    have e : ∀ t, finsuppAntidiagIffDegree M a (T t, 0) = MvPolynomial.eval (fun c => inlInrSubmodule M c (T t)) P := fun t => by
      rw [← p2 _ (FlipClosedCondition t).1]
      simp only [finsuppAntidiagIffDegree, ez, dotProduct_zero, Complex.exp_zero, mul_one, show ∀ u, aevalEqZero (g := g) none u = 1 from fun _ => rfl]
    rw [funext e]
    refine addMem ((casesOnInProof_4 _ L₃ (5 * b) 100 0 0).2.2.2.1 _ (fun c t => inlInrSubmodule M c (T t)) P ?_ p1) (by omega)
    rintro (c | c | c)
    · exact addMem (addMemNegMem d1 (addMemNegMem c1 (hφ c ▸ a2 (some c)))) (by omega)
    · simp only [inlInrSubmodule, Sum.elim_inr, Sum.elim_inl, (subgroupEquivIdentity_2 M _ c.1 c.2).1]
      exact addMem (addMemNegMem d1 (c2 _ _)) (by omega)
    · simp only [inlInrSubmodule, Sum.elim_inr, (subgroupEquivIdentity_2 M _ c.1 c.2).2]
      exact addMem (mulGt_10 _ (addGtMul d2 (addMemNegMem d1 (addGtMul_3 (cardGtAdjugate g2) (fun i j => c2 (.inr i) (.inl j)) _ _))))
        (by rw [Fintype.card_fin]; omega)

end MixedSiegelBounds.C
