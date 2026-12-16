import P.SiegelModularVarieties.ThetaSeriesAnalysis.Const
import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds.P
open SiegelModularVarieties Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg submoduleInProof_11)
variable {g : ℕ}

theorem analyticOnNhdGtFderiv {ν : Type} [Fintype ν] {φ : ν → submoduleInProof_9 g → ℂ} {b b' : ℕ} {X : submoduleInProof_9 g → submoduleInProof_9 g} {f : submoduleInProof_9 g → ℂ} (op : IsOpen (mvPowerSeries g))
    (analyticAtGtPolynomial : ∀ a, AnalyticOnNhd ℂ (φ a) (mvPowerSeries g)) (hX : ∀ a, valuationSubringInProof φ b' fun v => fderiv ℂ (φ a) v (X v)) (h : valuationSubringInProof φ b f) :
    AnalyticOnNhd ℂ f (mvPowerSeries g) ∧ valuationSubringInProof φ (b + b') fun v => fderiv ℂ f v (X v) := by
  classical
  obtain ⟨P, h1, h2⟩ := h
  have k : ∀ (Q : MvPolynomial ν ℂ), ∀ v ∈ mvPowerSeries g, AnalyticAtFderivCondition_3 v (X v) (fun u => MvPolynomial.eval (fun a => φ a u) Q)
      (∑ a, MvPolynomial.eval (fun a => φ a v) (MvPolynomial.pderiv a Q) * fderiv ℂ (φ a) v (X v)) := by
    intro Q v hvImpl
    induction Q using MvPolynomial.induction_on with
    | C z => simpa using AnalyticAtFderivCondition_3.const z
    | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.add hq
    | mul_X p a hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      refine (hp.mul ⟨analyticAtGtPolynomial a v hvImpl, rfl⟩).eq ?_
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, add_mul,
        Finset.sum_add_distrib, Pi.single_apply, apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, ite_mul,
        mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
  have k' := fun v hvImpl => (k P v hvImpl).congr (h := f) (mem_of_superset (op.mem_nhds hvImpl) fun u hu => (h2 u hu).symm)
  refine ⟨fun v hvImpl => (k' v hvImpl).1, (valuationSubringInProof.mprInProof Finset.univ fun a => valuationSubringInProof.mul ⟨MvPolynomial.pderiv a P, ?_, fun _ _ => rfl⟩ (hX a)).congr
    fun v hvImpl => (k' v hvImpl).2⟩
  refine le_trans ?_ h1
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.pderiv_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hm))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Finsupp.sum_fintype _ _ fun _ => rfl]
  exact Finset.sum_le_sum fun i _ => Nat.sub_le _ _

theorem schemeSettingAlg : SymCondition_7 := by
  intro schemeSetting mvPolynomialSubring aevalEqPolynomial alg g M b valuationLtOne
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
  refine ⟨Option (inlInr_2 g M), inferInstance, φ, maxLeRange M, δ, subgroupEquiv M, fun v => (powerSeries M v)⁻¹, ?_, ?_, e1, fun k v hvImpl => ?_,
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

end SiegelOptimalBounds.P
