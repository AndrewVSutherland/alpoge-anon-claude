import P.SiegelModularVarieties.AnalyticDiscs.MonotoneNatOfLeSuccAddRightComm
import P.SiegelModularVarieties.ThetaSeriesAnalysis.DetLog
import P.SiegelModularVarieties.ThetaSeriesAnalysis.AddGt

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelOptimalBounds
namespace DeprecatedContDiffTheory
open SiegelModularVarieties Finset Matrix MaxSynthPendingDepthDifferentiableTheory.A
open MaxSynthPendingDepthDifferentiableTheory (submoduleInProof_4 W SubringPullCondition_3)
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 matrixInProof_34 sym isTranscendenceBasisEqTrdeg)
open scoped ContDiff Real
variable {g : ℕ}

theorem fromBlocksGt_3 {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → Pt g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : matrixSymplecticGroup g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem symGt_4 {X : Type} {P : (X → ℂ) → Prop} {w : X → submoduleInProof_9 g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := symIdentity_29 i j
  simp only [hp]
  exact hw p

theorem casesOnInProof_2 {b : ℕ} (hg : g + 14 ≤ b) : SubringPullCondition_3 b (ModelSequenceOfBlowupsCondition g) :=
  casesOnInProof ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 _ _ _ 0).2.2.2.2.2.2.1 (addMemContDiff g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → submoduleInProof_9 g → ℂ} {ψ : submoduleInProof_9 g → submoduleInProof_9 g} {δ : matrixInProof_34 g → submoduleInProof_9 g → submoduleInProof_9 g}
  {G : submoduleInProof_9 g → matrixSymplecticGroup g ℂ} {s : submoduleInProof_9 g → ℂ} {T : (EncArrTopEncData g → ℝ) → submoduleInProof_9 g} {L : List (submoduleInProof_4 (EncArrTopEncData g))}

theorem fderivIdentity_110 (EvalPderivCondition : ContDiff ℝ ω T) (TotalDegreeValuationSubringCondition_2 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ • δ k (T t))
    {f : submoduleInProof_9 g → ℂ} {t : EncArrTopEncData g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : EncArrTopEncData g) :
    submoduleExt_4 j (fun t => f (T t)) t = ∑ k, submoduleExt_4 j (fun t => mvPolynomialPolynomial_3 t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [submoduleExt_4, (differentiableAtEqFderiv hf (EvalPderivCondition.differentiable (by simp) t) _).2, TotalDegreeValuationSubringCondition_2, map_sum]
  simp only [map_smul, smul_eq_mul, submoduleExt_4]

omit [Fintype ν] in
theorem addMemMulOneGt (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (FlipClosedCondition : ∀ t, T t ∈ mvPowerSeries g) (hφ : ∀ a, StdElimCondition L 1 fun t => φ a (T t)) {f : submoduleInProof_9 g → ℂ} (hf : valuationSubringInProof φ b f) :
    StdElimCondition L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (FlipClosedCondition _)]
  exact addMem ((casesOnInProof_4 _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem step1Impl (toSubringInProof : SubmoduleSubmoduleExtCondition_2) (adj : OneTraceCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (h : SubmoduleMatrixCardSymData M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (EvalPderivCondition : ContDiff ℝ ω T) (FlipClosedCondition : ∀ t, T t ∈ mvPowerSeries g ∧ T t + ψ (T t) = mvPolynomialPolynomial_3 t)
    (TotalDegreeValuationSubringCondition_2 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ ModelSequenceOfBlowupsCondition g, u ∈ L) ∧ (∀ a, StdElimCondition L 1 fun t => φ a (T t)) ∧ SubringPullCondition_3 (3 * b) L ∧ SubmoduleCardCondition_3 L 5 B := by
  obtain ⟨L, a1, a2, a3, a4Impl⟩ := (casesOnInProof_4 _ (ModelSequenceOfBlowupsCondition g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have analyticAtGtPolynomial : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => contDiffGt_2 (fun t => h.analyticAtGtPolynomial a _ (FlipClosedCondition t).1) EvalPderivCondition
  have b1Impl : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → submoduleExt (EncArrTopEncData g), (∀ k, StdElimCondition (ModelSequenceOfBlowupsCondition g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, addBound⟩, zMod_4⟩ := aevalEqZero_4 p0 p1 (show b ≤ B by omega)
    refine totalDegreeEqAeval_2 (fun c _ => mulGt_10 c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * mvPolynomialPolynomial_3 t p)) (R k))
      (fun k => addMem ((casesOnInProof_4 _ (ModelSequenceOfBlowupsCondition g) 7 b 0 0).2.2.2.1 _ _ (R k) expGt_19 (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => addBound (matrixIdentity_63 e)⟩
    rw [zMod_4, ← (FlipClosedCondition t).2]
    exact p2 _ (FlipClosedCondition t).1
  choose q q1Impl q2Impl q3Impl using q
  refine ⟨L, a2, a3, a4Impl (casesOnInProof_2 (by omega)) fun a => ⟨fun _ => (analyticAtGtPolynomial a).of_le le_top, fun j => ?_⟩,
    adj _ (ModelSequenceOfBlowupsCondition g) L 4 B ν _ q (by omega) (toSubringInProof _ _ B (by omega) ((addBound_262 g).trans (by nlinarith))
      (((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.1 _ _ _ 0).2.2.2.2.2.2.1 (addMemContDiff g).1).2.1 _ (by omega))) (fun u hu => (casesOnInProof_2 hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (analyticAtGtPolynomial a).of_le le_top) q1Impl q2Impl (fun a => mvPolynomialDistinct_7 (ContDiff.sum fun k _ =>
        (contDiff_const.mul (contDiffInProof (addMemContDiff g).2 (q1Impl a _))).mul ((analyticAtGtPolynomial a).pow k)) (q3Impl a)) a1⟩
  rw [show submoduleExt_4 j (fun t => φ a (T t)) = _ from funext fun t => fderivIdentity_110 EvalPderivCondition TotalDegreeValuationSubringCondition_2 (h.analyticAtGtPolynomial a _ (FlipClosedCondition t).1).differentiableAt j]
  exact sumGt_6 _ fun k => addMem (addGtMul (addMemNegMem a2 ((submoduleExt_3 casesOnInProof_4 (addGtInlGt k) (casesOnInProof_2 hg)).2 j))
    (addMemMulOneGt casesOnInProof_4 (fun t => (FlipClosedCondition t).1) a3 (h.proveClosedDistanceConstraints a k))) (by omega)

def evalEqZero_3 (g : ℕ) : ConstVarSaturationData g ⊕ (Fin g × Fin g) ⊕ Fin g → submoduleInProof_4 (EncArrTopEncData g) :=
  Sum.elim matrixLog (Sum.elim (fun p => isUnitIffEval p.1 p.2) fun k => eeImpl (k + 1))

theorem powBoundInProof_1776 (l : ConstVarSaturationData g ⊕ (Fin g × Fin g) ⊕ Fin g) : evalEqZero_3 g l ∈ W (ModelSequenceOfBlowupsCondition g) ^ (g + 1) ∧ ∀ t, |evalEqZero_3 g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (powBoundInProof_348 (expMemSubmodule (.inl p))), fun t => (oneStrictBound_14 _).le.trans c⟩
  · exact ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (powBoundInProof_348 (integralIdentityMem p.1 p.2)), fun t => ((aevalIdentity t).le _ _).trans c⟩
  · exact ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (powBoundInProof_348 (kMembership_7 (k + 1))), fun t => (abs_of_pos (valuePos_81 _ t)).trans_le
      ((powBoundInProof_889 (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem step2Impl (lin : CardCondition_2) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) (h : SubmoduleMatrixCardSymData M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : nonnegativeInProof g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (EvalPderivCondition : ContDiff ℝ ω T) (FlipClosedCondition : ∀ t, T t ∈ mvPowerSeries g ∧ T t + ψ (T t) = mvPolynomialPolynomial_3 t)
    (TotalDegreeValuationSubringCondition_2 : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => mvPolynomialPolynomial_3 t k) t ξ • δ k (T t))
    (Tn : ∀ t ξ, minAnalyticAt (T t) (fderiv ℝ T t ξ) ≤ (nonnegativeInProof g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (evalEqZero_3 g l) t ξ|)
    (l1 : ∀ u ∈ ModelSequenceOfBlowupsCondition g, u ∈ L) (l2Impl : ∀ a, StdElimCondition L 1 fun t => φ a (T t)) (expLeNorm : SubringPullCondition_3 (3 * b) L) (logLeMul : SubmoduleCardCondition_3 L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', StdElimCondition L' 4 fun t => G (T t) a a') ∧ SubringPullCondition_3 (4 * b) L' ∧ SubmoduleCardCondition_3 L' 9 B := by
  have b1Impl : 16 * b ≤ B := by nlinarith
  have addBound_13 : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : submoduleInProof_9 g → matrixSymplecticGroup g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (EncArrTopEncData g → ℝ) → matrixSymplecticGroup g ℂ, P = fun t => fromBlocks 1 (sym (mvPolynomialPolynomial_3 t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (EncArrTopEncData g → ℝ) → matrixSymplecticGroup g ℂ, N = fun t => fromBlocks 1 (-sym (mvPolynomialPolynomial_3 t)) 0 1 := ⟨_, rfl⟩
  have valuationLePow : ∀ i j, matrixInProof_24 (fun _ => b) fun v => C v i j := hC ▸ h.valuationLePow
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, fromBlocksEqOne, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (FlipClosedCondition t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (FlipClosedCondition t).2, hC]
  have submoduleInProof_12 : ∀ i j, StdElimCondition (ModelSequenceOfBlowupsCondition g) 3 fun t => P t i j := hP ▸ fromBlocksGt_3 (zGt 3) (symGt_4 addGtInlGt)
  have rangeFilter : ∀ i j, StdElimCondition (ModelSequenceOfBlowupsCondition g) 3 fun t => N t i j := hN ▸ fromBlocksGt_3 (zGt 3) fun i j => negMemMemOfEqOfMemGt (symGt_4 addGtInlGt i j)
  have TwoFamGenSymData : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (valuationLePow i k _ (FlipClosedCondition t).1).1.differentiableAt.fun_mul
      (fromBlocksGt_3 (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (symGt_4 (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (FlipClosedCondition t).1).1.differentiableAt) k j)
  have analyticAtGtPolynomial : ∀ i j, ContDiffSubmoduleExtCondition fun t => C (T t) i j := fun i j _ => (contDiffGt_2 (fun t => (valuationLePow i j _ (FlipClosedCondition t).1).1) EvalPderivCondition).of_le le_top
  choose Ω oneMemPow powBoundInProof using h.lin
  obtain ⟨O, hO⟩ : ∃ O : EncArrTopEncData g → (EncArrTopEncData g → ℝ) → matrixSymplecticGroup g ℂ, O = fun j t => P t *
    ((∑ k, submoduleExt_4 j (fun t => mvPolynomialPolynomial_3 t k) t • Ω k (T t)) * N t + of fun a a' => submoduleExt_4 j (fun t => N t a a') t) := ⟨_, rfl⟩
  have valuationSubringInProof_14 : ∀ j a a', StdElimCondition L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine addMem (addGtMul_3 (fun a a' => addMemNegMem l1 (submoduleInProof_12 a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine addGt_21 (addGtMul_3 (fun a a' => ?_) (fun a a' => addMemNegMem l1 (rangeFilter a a')) a a')
      (addMem (addMemNegMem l1 ((submoduleExt_3 casesOnInProof_4 (rangeFilter a a') (casesOnInProof_2 hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sumGt_6 _ fun k => addGtMul (addMemNegMem l1 ((submoduleExt_3 casesOnInProof_4 (addGtInlGt k) (casesOnInProof_2 hg)).2 j))
      (addMemMulOneGt casesOnInProof_4 (fun t => (FlipClosedCondition t).1) l2Impl (oneMemPow k a a'))
  have submoduleMvPowerSeries : ∀ j t a a', submoduleExt_4 j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, submoduleExt_4 j (fun t => mvPolynomialPolynomial_3 t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (fderivIdentity_110 EvalPderivCondition TotalDegreeValuationSubringCondition_2 (TwoFamGenSymData t a a') j).trans ?_
      simp only [powBoundInProof _ _ (FlipClosedCondition t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact fderivIdentity_33 (fun a a' => (differentiableAtEqFderiv (TwoFamGenSymData t a a') (EvalPderivCondition.differentiable (by simp) t) 0).1)
      (fun a a' => (contDiffInProof (addMemContDiff g).2 (rangeFilter a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => fromBlocksEqNorm (b := b) (Matrix.ext fun i j => symIdentity_16 (T t + ψ (T t)) j i) (h.sp _ (FlipClosedCondition t).1).1
    fun i j => (h.valuationLePow i j _ (FlipClosedCondition t).1).2.1
  obtain ⟨L', a1, a2, a3, a4Impl⟩ := (casesOnInProof_4 _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have addBound_2 := cardLeMul_5 g
  have b0Impl : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have aclInProof : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, a4Impl (casesOnInProof expLeNorm (by omega)) fun p => ⟨analyticAtGtPolynomial _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (evalEqZero_3 g) (by omega) (by omega) logLeMul (casesOnInProof expLeNorm (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) analyticAtGtPolynomial
      (fun j a a' => addMem (valuationSubringInProof_14 j a a') (by omega)) submoduleMvPowerSeries
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(valuationLePow a a' _ (FlipClosedCondition t).1).2.1.trans addBound_13, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨MaxSynthPendingDepthDifferentiableTheory.A.up (by omega) (intermediateFieldGt l1 (powBoundInProof_1776 l).1), fun t => ((powBoundInProof_1776 l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact addGtMul_3 (fun a a' => a3 (a, a')) (fun a a' => addMemNegMem a2 (addMemNegMem l1 (submoduleInProof_12 a a'))) a a'
  · rw [show submoduleExt_4 j (fun t => C (T t) p.1 p.2) = _ from funext fun t => submoduleMvPowerSeries j t _ _]
    exact addMem (addGtMul_3 (fun a a' => a3 (a, a')) (fun a a' => addMemNegMem a2 (valuationSubringInProof_14 j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(powLeNonnegative g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(differentiableAtEqFderiv (valuationLePow a a' _ (FlipClosedCondition t).1).1.differentiableAt (EvalPderivCondition.differentiable (by simp) t) ξ).2]
    refine ((valuationLePow a a' _ (FlipClosedCondition t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (Tn t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans aclInProof) (sum_nonneg fun _ _ => abs_nonneg _)

theorem addLeNonnegative (h : iteratedTower 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ nonnegativeInProof g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : nonnegativeInProof g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : ContainsSpecialLinearImpl b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < nonnegativeInProof g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.subInProof_2 le_rfl
  exact ⟨by nlinarith, h2, integralBoundEqMin h3 (Le.mul Le.ackBound (a.mul a)).mono, integralBoundEqMin h3 (a.pow Le.ackBound).mono⟩

end DeprecatedContDiffTheory
open DeprecatedContDiffTheory

theorem powBoundDetLog (toSubringInProof : SubmoduleSubmoduleExtCondition_2) (adj : OneTraceCondition) (lin : CardCondition_2) (cls : SubringNumberFieldCondition) (casesOnInProof_4 : SubmoduleSubmoduleExtCondition) : DifferentiableOnBallCondition_2 := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := addLeNonnegative hb
  generalize E 1 b = B at toNNRealSubmodule powBoundInProof_3 ⊢
  have b1Impl : 16 * b ≤ B := by nlinarith
  obtain ⟨T, EvalPderivCondition, FlipClosedCondition, subringMvPowerSeries_5, TotalDegreeValuationSubringCondition_2, Tn⟩ := detLog h.small h.dual
  obtain ⟨L₁, a1, a2, a3, a4Impl⟩ := step1Impl toSubringInProof adj casesOnInProof_4 h n1 toNNRealSubmodule EvalPderivCondition FlipClosedCondition TotalDegreeValuationSubringCondition_2
  obtain ⟨L₂, c1, c2, c3Impl, ofNatCond⟩ := step2Impl lin casesOnInProof_4 h n1 n2Impl toNNRealSubmodule powBoundInProof_3 EvalPderivCondition FlipClosedCondition TotalDegreeValuationSubringCondition_2 (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (evalEqZero_3 g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    Tn t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 a4Impl
  have g2 : ∀ i j, StdElimCondition L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (FlipClosedCondition t).1).2
  obtain ⟨L₃, d1, d2, d3, mulLePow⟩ := addGt_29 adj casesOnInProof_4 (by omega) (show 4 * b ≤ B by omega)
    (addMem (cardGtDet g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) c3Impl ofNatCond
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (casesOnInProof d3 (by omega)) fun κ _ _ n e S H P u1 primrecGtUnpair wittVector u4 hNLeT_2 =>
    (mulLePow κ n e S H P u1 primrecGtUnpair wittVector u4 hNLeT_2).trans ((MaxSynthPendingDepthDifferentiableTheory.A.subsetAppendLeftSubsetAppendRight.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have addBound_2 := cardLeMul_5 g
  refine ⟨EncArrTopEncData g, inferInstance, inferInstance, L₃, K, fun t => SiegelModularVarieties.SequenceOfBlowupsCondition.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (symGt_4 (P := Continuous) fun p =>
      (continuous_apply p).comp EvalPderivCondition.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, posDefInProof_19 ?_ fun m hm => ?_⟩, ?_⟩, subringMvPowerSeries_5,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (symLeMin _ p.2).symm.trans ((congrFun₂ e _ _).trans (symLeMin _ p.2))
    have e2 : mvPolynomialPolynomial_3 t = mvPolynomialPolynomial_3 t' := by rw [← (FlipClosedCondition t).2, ← (FlipClosedCondition t').2, e1]
    exact tIdentity_14 (fun p => by rw [← matrixLogIdentity, ← matrixLogIdentity, e2]) fun i j l =>
      (pointSubmoduleIdentity_3 t ⟨(i, j), l⟩).symm.trans (e2 ▸ pointSubmoduleIdentity_3 t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => symIdentity_16 _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (symIdentity_16 _ j i)
  · have inlInr_2 : (0 : ℝ) < nonnegativeInProof g := by linarith [(powLeNonnegative g).2.2.2]
    exact (mul_pos_iff_of_pos_left inlInr_2).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left inlInr_2).1    (one_pos.trans ((FlipClosedCondition t).1.1 i))).le (sq_nonneg _)).trans_lt ((FlipClosedCondition t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, SiegelModularVarieties.SequenceOfBlowupsCondition.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact addMem (addGtMul d2 (addMemNegMem d1 (addGtMul_3 (fun i j => c2 (.inl i) (.inr j)) (cardGtAdjugate g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.spanBound c
    simp only [if_neg (k _ (FlipClosedCondition _).1).1, ← (k _ (FlipClosedCondition _).1).2]
    exact addMem (addMemNegMem d1 (addMemNegMem c1 (a2 a))) (by omega)

end SiegelOptimalBounds
