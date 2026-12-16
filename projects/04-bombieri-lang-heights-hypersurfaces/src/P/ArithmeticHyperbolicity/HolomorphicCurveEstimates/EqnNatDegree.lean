import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DifferentiableAtGtEval
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.DerivationEqNorm
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.CNeHasDerivAt
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.DetIdentityDistinct
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.DifferentiableAtIdentity

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace Arithmetic.Hyperbolic

open StepProofs.ArithmeticHyperbolicCondition_4

variable {n : ℕ}

private theorem powStrictBound_27 {y δ N M K : ℝ} {a k L e c : ℕ} (hδ : 0 < δ)
    (hN : 2 ≤ N) (hPowBound_86 : δ ≤ N ^ e) (hM : 1 ≤ M) (hMN : M ≤ N) (hK : 0 < K) (hKc : K ^ 2 ≤ 2 ^ c)
    (ha : 2 * k + 2 * L + e + c + 1 ≤ a) (h : y ^ 2 < (δ / N ^ a) ^ a) : y * (K * M ^ L) < δ ^ k := by
  have hN1 : 1 ≤ N := by linarith
  have inlInr : 0 < N := by linarith
  have hAddStrictBound_2 : δ ^ a ≤ δ ^ (2 * k) * N ^ (e * a) := by
    have hsplit : δ ^ a = δ ^ (2 * k) * δ ^ (a - 2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc δ ^ (a - 2 * k) ≤ (N ^ e) ^ (a - 2 * k) := pow_le_pow_left₀ hδ.le hPowBound_86 _
      _ = N ^ (e * (a - 2 * k)) := by rw [pow_mul]
      _ ≤ N ^ (e * a) := pow_le_pow_right₀ hN1 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hexpImpl : e * a + (c + 2 * L) ≤ a * a := by nlinarith
  have hKM : (K * M ^ L) ^ 2 ≤ N ^ (c + 2 * L) := by
    rw [mul_pow, ← pow_mul, pow_add]
    refine mul_le_mul (hKc.trans (pow_le_pow_left₀ (by norm_num) hN c)) ?_ (by positivity) (by positivity)
    calc M ^ (L * 2) ≤ N ^ (L * 2) := pow_le_pow_left₀ (by linarith) hMN _
      _ = N ^ (2 * L) := by rw [mul_comm]
  have hPowIdentity_232 : 0 < (K * M ^ L) ^ 2 := by positivity
  have hMatrixBound : (δ / N ^ a) ^ a = δ ^ a / N ^ (a * a) := by rw [div_pow, ← pow_mul]
  have hsq : (y * (K * M ^ L)) ^ 2 < (δ ^ k) ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
    calc y ^ 2 * (K * M ^ L) ^ 2 < δ ^ a / N ^ (a * a) * (K * M ^ L) ^ 2 := by
          rw [← hMatrixBound]; exact mul_lt_mul_of_pos_right h hPowIdentity_232
      _ ≤ δ ^ a / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ ≤ δ ^ (2 * k) * N ^ (e * a) / N ^ (a * a) * N ^ (c + 2 * L) := by gcongr
      _ = δ ^ (2 * k) * (N ^ (e * a + (c + 2 * L)) / N ^ (a * a)) := by rw [pow_add]; ring
      _ ≤ δ ^ (2 * k) * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ hN1 hexpImpl
      _ = δ ^ (2 * k) := mul_one _
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private def mvPolynomialEval_11 (K : ℝ) (L : ℕ) (Z : UniformlyEncardCondition n) (ξ : Space n) : ℝ :=
  ‖MvPolynomial.eval ξ Z.metricStrictBound‖ / (K * (1 + ‖ξ‖) ^ L)

private def SpaceMvPolynomialCondition (K : ℝ) (L : ℕ) (Z : UniformlyEncardCondition n) : Prop :=
  ∀ (ξ : Space n) (t t' : ℂ), MvPolynomial.eval ξ Z.metricStrictBound ≠ 0 → derivationInProof_2 Z.eqn (ξ, t) = 0 →
    derivationInProof_2 Z.eqn (ξ, t') = 0 → t ≠ t' → ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ≤ K * (1 + ‖ξ‖) ^ L * ‖t - t'‖

open Classical in
private def derivationEqn (K : ℝ) (L : ℕ) (Z : UniformlyEncardCondition n) (q : Space (n + 1)) : ℂ :=
  if h : ∃ t, derivationInProof_2 Z.eqn (Fin.tail q, t) = 0 ∧ ‖q 0 - t‖ < mvPolynomialEval_11 K L Z (Fin.tail q) / 2 then
    h.choose else 0

private def spaceInProof_8 (κ : ℝ) (A : ℕ) (Z : UniformlyEncardCondition n) (q : Space (n + 1)) : Space (n + 1) := fun j =>
  (κ : ℂ) * derivationInProof_2 Z.eqn (Fin.tail q, q 0) * Function.update q 0 1 j ^ A /
    MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ^ Z.eqn.natDegree

private theorem tIdentity_20 {K : ℝ} {L : ℕ} {Z : UniformlyEncardCondition n} (hK : 0 < K) (hsep : SpaceMvPolynomialCondition K L Z)
    {ξ : Space n} {t t' : ℂ} (hΔ : MvPolynomial.eval ξ Z.metricStrictBound ≠ 0) (ht : derivationInProof_2 Z.eqn (ξ, t) = 0)
    (ht' : derivationInProof_2 Z.eqn (ξ, t') = 0) (hlt : ‖t - t'‖ < mvPolynomialEval_11 K L Z ξ) : t = t' := by
  by_contra hNeInProof
  have h1 := hsep ξ t t' hΔ ht ht' hNeInProof
  have hpos : 0 < K * (1 + ‖ξ‖) ^ L := by positivity
  rw [mvPolynomialEval_11, lt_div_iff₀ hpos] at hlt
  nlinarith

private theorem derivationEqnEqT {K : ℝ} {L : ℕ} {Z : UniformlyEncardCondition n} (hK : 0 < K) (hsep : SpaceMvPolynomialCondition K L Z)
    {q : Space (n + 1)} {t : ℂ} (hΔ : MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ≠ 0)
    (ht : derivationInProof_2 Z.eqn (Fin.tail q, t) = 0) (hq : ‖q 0 - t‖ < mvPolynomialEval_11 K L Z (Fin.tail q) / 2) :
    derivationEqn K L Z q = t := by
  unfold derivationEqn
  split_ifs with hex
  · obtain ⟨h1, h2⟩ := hex.choose_spec
    refine tIdentity_20 hK hsep hΔ h1 ht ?_
    calc ‖hex.choose - t‖ = ‖(q 0 - t) - (q 0 - hex.choose)‖ := by congr 1; ring
      _ ≤ ‖q 0 - t‖ + ‖q 0 - hex.choose‖ := norm_sub_le _ _
      _ < _ := by linarith
  · exact absurd ⟨t, ht, hq⟩ hex

private theorem analyticAtSpace_2 (κ : ℝ) (A : ℕ) (Z : UniformlyEncardCondition n) {q : Space (n + 1)}
    (hq : MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ≠ 0) : AnalyticAt ℂ (spaceInProof_8 κ A Z) q := by
  rw [analyticAt_pi_iff]
  intro j
  have hw : AnalyticAt ℂ (fun q : Space (n + 1) => Function.update q 0 1 j) q := by
    by_cases hj : j = 0
    · subst hj; simp only [Function.update_self]; exact analyticAt_const
    · simp only [Function.update_of_ne hj]
      exact (ContinuousLinearMap.proj j : Space (n + 1) →L[ℂ] ℂ).analyticAt q
  exact ((analyticAt_const.mul (FunAddAnalyticAtFunSumTheory.analyticAtGtDerivation Z.eqn q)).mul (hw.pow A)).div
    ((FunAddAnalyticAtFunSumTheory.analyticAtGtMvPolynomial_5 Z.metricStrictBound q).pow _) (pow_ne_zero _ hq)

private theorem derivationLtMvPolynomial_3 {κ : ℝ} {A : ℕ} {Z : UniformlyEncardCondition n} (hκ : 0 < κ) {q : Space (n + 1)}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ≠ 0) (hq : detIdentity (spaceInProof_8 κ A Z q) < 1) :
    κ * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A <
      2 ^ A * ‖MvPolynomial.eval (Fin.tail q) Z.metricStrictBound‖ ^ Z.eqn.natDegree := by
  set w := Function.update q 0 1 with starInProof_8
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖w j‖) Finset.univ_nonempty
  have hw0 : ‖w 0‖ = 1 := by simp [w]
  have htail : ‖Fin.tail q‖ ≤ ‖w j‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have hi : Fin.tail q i = w i.succ := by
      simp [w, Fin.tail]
    rw [hi]; exact hj _ (Finset.mem_univ _)
  have h1 : (1 : ℝ) ≤ ‖w j‖ := hw0 ▸ hj 0 (Finset.mem_univ _)
  have hM : 1 + ‖Fin.tail q‖ ≤ 2 * ‖w j‖ := by linarith
  have subfieldInProof_128 : ‖spaceInProof_8 κ A Z q j‖ < 1 := by
    have hle : ‖spaceInProof_8 κ A Z q j‖ ^ 2 ≤ detIdentity (spaceInProof_8 κ A Z q) :=
      Finset.single_le_sum (f := fun i => ‖spaceInProof_8 κ A Z q i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ j)
    nlinarith [norm_nonneg (spaceInProof_8 κ A Z q j)]
  have hvalImpl : ‖spaceInProof_8 κ A Z q j‖ = κ * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A /
      ‖MvPolynomial.eval (Fin.tail q) Z.metricStrictBound‖ ^ Z.eqn.natDegree := by
    simp [spaceInProof_8, w, norm_pow, abs_of_pos hκ]
  rw [hvalImpl, div_lt_one (by positivity)] at subfieldInProof_128
  calc κ * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A
      ≤ κ * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * (2 * ‖w j‖) ^ A := by gcongr
    _ = 2 ^ A * (κ * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * ‖w j‖ ^ A) := by ring
    _ < _ := mul_lt_mul_of_pos_left subfieldInProof_128 (by positivity)


private theorem derivationEqNorm_2 {K tailInProof_10 : ℝ} {L hAddIdentity_32 : ℕ} {Z : UniformlyEncardCondition n} (hK : 0 < K) (hValueNonneg_114 : 0 ≤ tailInProof_10)
    (hMvPolynomialLeNorm : ∀ ξ : Space n, ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ≤ tailInProof_10 * (1 + ‖ξ‖) ^ hAddIdentity_32) {ξ : Space n} {s : ℂ}
    (hΔ : MvPolynomial.eval ξ Z.metricStrictBound ≠ 0)
    (hq : ((4 * K) ^ Z.eqn.natDegree + tailInProof_10 ^ Z.eqn.natDegree) * ‖derivationInProof_2 Z.eqn (ξ, s)‖ *
      (1 + ‖ξ‖) ^ ((L + hAddIdentity_32) * Z.eqn.natDegree) < ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ^ Z.eqn.natDegree) :
    ∃ t, derivationInProof_2 Z.eqn (ξ, t) = 0 ∧ ‖s - t‖ < 1 ∧ ‖s - t‖ < mvPolynomialEval_11 K L Z ξ / 4 := by
  set d := Z.eqn.natDegree
  set M := 1 + ‖ξ‖ with hMdefImpl
  set δ := ‖MvPolynomial.eval ξ Z.metricStrictBound‖
  set y := ‖derivationInProof_2 Z.eqn (ξ, s)‖
  have hM1 : 1 ≤ M := by simp [M]
  have hMPos : 0 < M := by linarith
  have hδ : 0 < δ := norm_pos_iff.2 hΔ
  have hy : 0 ≤ y := norm_nonneg _
  have hCPos : 0 < tailInProof_10 := by
    rcases hValueNonneg_114.lt_or_eq with h | h
    · exact h
    · have := hMvPolynomialLeNorm ξ; rw [← h, zero_mul] at this; linarith
  have hCoeffEqMulPos : M ^ (hAddIdentity_32 * d) ≤ M ^ ((L + hAddIdentity_32) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have extInProof_2 : M ^ (L * d) ≤ M ^ ((L + hAddIdentity_32) * d) := pow_le_pow_right₀ hM1 (by nlinarith)
  have honeImpl : y < 1 := by
    have hMulEqLeMulOfOneLeRight : δ ^ d ≤ tailInProof_10 ^ d * M ^ ((L + hAddIdentity_32) * d) := by
      calc δ ^ d ≤ (tailInProof_10 * M ^ hAddIdentity_32) ^ d := pow_le_pow_left₀ hδ.le (hMvPolynomialLeNorm ξ) d
        _ = tailInProof_10 ^ d * M ^ (hAddIdentity_32 * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := by gcongr
    have hlt : tailInProof_10 ^ d * M ^ ((L + hAddIdentity_32) * d) * y < tailInProof_10 ^ d * M ^ ((L + hAddIdentity_32) * d) * 1 := by
      have : tailInProof_10 ^ d * y * M ^ ((L + hAddIdentity_32) * d) ≤ ((4 * K) ^ d + tailInProof_10 ^ d) * y * M ^ ((L + hAddIdentity_32) * d) := by
        gcongr; exact le_add_of_nonneg_left (by positivity)
      nlinarith
    exact lt_of_mul_lt_mul_left hlt (by positivity)
  have hPowIdentity_295 : mvPolynomialEval_11 K L Z ξ / 4 = δ / (4 * K * M ^ L) := by
    rw [mvPolynomialEval_11, ← hMdefImpl, div_div]; congr 1; ring
  have hMulEqFieldSimp_7 : y < (mvPolynomialEval_11 K L Z ξ / 4) ^ d := by
    rw [hPowIdentity_295, div_pow, lt_div_iff₀ (by positivity)]
    have : y * (4 * K * M ^ L) ^ d ≤ ((4 * K) ^ d + tailInProof_10 ^ d) * y * M ^ ((L + hAddIdentity_32) * d) := by
      rw [mul_pow, ← pow_mul]
      calc y * ((4 * K) ^ d * M ^ (L * d)) ≤ y * ((4 * K) ^ d * M ^ ((L + hAddIdentity_32) * d)) := by gcongr
        _ = (4 * K) ^ d * y * M ^ ((L + hAddIdentity_32) * d) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    linarith
  have hTailInProof : 0 < mvPolynomialEval_11 K L Z ξ / 4 := by rw [hPowIdentity_295]; positivity
  set ρ := min 1 (mvPolynomialEval_11 K L Z ξ / 4)
  have hρ : 0 < ρ := lt_min one_pos hTailInProof
  have hSubmoduleEqBy : y < ρ ^ d := by
    rcases min_choice 1 (mvPolynomialEval_11 K L Z ξ / 4) with h | h
    · rw [show ρ = 1 from h, one_pow]; exact honeImpl
    · rw [show ρ = mvPolynomialEval_11 K L Z ξ / 4 from h]; exact hMulEqFieldSimp_7
  obtain ⟨t, ht, hst⟩ := NormSubNormLeEqnTheory.derivationEqNorm Z ξ s hρ hSubmoduleEqBy
  exact ⟨t, ht, hst.trans_le (min_le_left _ _), hst.trans_le (min_le_right _ _)⟩

private theorem differentiableAtDerivationEqn {K : ℝ} {L : ℕ} {Z : UniformlyEncardCondition n} (hK : 0 < K)
    (hsep : SpaceMvPolynomialCondition K L Z) {q : Space (n + 1)} {t : ℂ}
    (hΔ : MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ≠ 0) (ht : derivationInProof_2 Z.eqn (Fin.tail q, t) = 0)
    (hq : ‖q 0 - t‖ < mvPolynomialEval_11 K L Z (Fin.tail q) / 4) : DifferentiableAt ℂ (derivationEqn K L Z) q := by
  obtain ⟨c, hc0, hc⟩ := FunAddAnalyticAtFunSumTheory.cNeHasDerivAt Z hΔ ht
  obtain ⟨φ, hφt, hHasDerivAtEqDifferentiableAt, hFinsuppLapplyIdentity_2⟩ :=
    EquivOfInverseCoeFstTheory.differentiableAtIdentity_2 (FunAddAnalyticAtFunSumTheory.contDiffAtDerivation Z.eqn _) hc hc0 ht
  let T : Space (n + 1) →L[ℂ] Space n := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
  have hT : ∀ q', T q' = Fin.tail q' := fun q' => rfl
  have hgd : DifferentiableAt ℂ (fun q' => φ (T q')) q := hHasDerivAtEqDifferentiableAt.comp q T.differentiableAt
  have hMvPolynomialIdentity_12 : ∀ᶠ q' in 𝓝 q, derivationInProof_2 Z.eqn (Fin.tail q', φ (T q')) = 0 :=
    (T.continuous.tendsto q).eventually hFinsuppLapplyIdentity_2
  have hContinuousIdentity_8 : Continuous fun q' : Space (n + 1) => MvPolynomial.eval (T q') Z.metricStrictBound :=
    (MvPolynomial.continuous_eval Z.metricStrictBound).comp T.continuous
  have hClosedBallIdentity : ∀ᶠ q' in 𝓝 q, MvPolynomial.eval (T q') Z.metricStrictBound ≠ 0 :=
    hContinuousIdentity_8.continuousAt.eventually_ne hΔ
  have hContinuousEqBy_4 : Continuous fun q' : Space (n + 1) => mvPolynomialEval_11 K L Z (T q') / 2 := by
    unfold mvPolynomialEval_11
    refine ((hContinuousIdentity_8.norm.div ?_ fun q' => ?_).div_const 2)
    · exact continuous_const.mul ((continuous_const.add T.continuous.norm).pow L)
    · positivity
  have hContinuousEqBy_3 : ContinuousAt (fun q' : Space (n + 1) => ‖q' 0 - φ (T q')‖) q :=
    ((continuous_apply 0).continuousAt.sub hgd.continuousAt).norm
  have hSpaceMvPolynomial : 0 < mvPolynomialEval_11 K L Z (Fin.tail q) := by
    unfold mvPolynomialEval_11; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  have hDerivEqMul_2 : ∀ᶠ q' in 𝓝 q, ‖q' 0 - φ (T q')‖ < mvPolynomialEval_11 K L Z (T q') / 2 := by
    refine hContinuousEqBy_3.eventually_lt hContinuousEqBy_4.continuousAt ?_
    show ‖q 0 - φ (Fin.tail q)‖ < mvPolynomialEval_11 K L Z (Fin.tail q) / 2
    rw [hφt]; linarith
  have heq : derivationEqn K L Z =ᶠ[𝓝 q] fun q' => φ (T q') := by
    filter_upwards [hMvPolynomialIdentity_12, hClosedBallIdentity, hDerivEqMul_2] with q' h1 h2 h3
    exact derivationEqnEqT hK hsep h2 h1 h3
  exact hgd.congr_of_eventuallyEq heq


theorem eqnNatDegree : ArithmeticHyperbolicCondition_4 := by
  intro hL n Z
  obtain ⟨K1, L1, hK1, hsep⟩ := NormSubNormLeEqnTheory.tNeMvPolynomial Z
  obtain ⟨K2, L2, hK2, valuationAlgebraMap_5⟩ := NormSubNormLeEqnTheory.derivationLeNorm Z
  obtain ⟨tailInProof_10, hAddIdentity_32, hValueNonneg_114, hMvPolynomialLeNorm⟩ := StepProofs.ArithmeticHyperbolicCondition_5.DifferentiableAtApplyFunSumTheory.mvPolynomialLeNorm Z.metricStrictBound
  set d := Z.eqn.natDegree with hd
  set A := (L1 + hAddIdentity_32) * d with hA
  set κ : ℝ := 2 ^ A * ((4 * K1) ^ d + tailInProof_10 ^ d) with hLogIdentity_6
  have hκ : 0 < κ := by positivity
  obtain ⟨c0, hc0⟩ := pow_unbounded_of_one_lt tailInProof_10 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c1, hc1⟩ := pow_unbounded_of_one_lt ((2 * K1) ^ 2) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨c3Impl, hc3⟩ := pow_unbounded_of_one_lt (((n + 1 : ℝ) * κ * K2) ^ 2) (by norm_num : (1 : ℝ) < 2)
  have hkeyImpl : ∀ q : Space (n + 1), MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ≠ 0 →
      detIdentity (spaceInProof_8 κ A Z q) < 1 → ((4 * K1) ^ d + tailInProof_10 ^ d) * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ *
        (1 + ‖Fin.tail q‖) ^ ((L1 + hAddIdentity_32) * d) < ‖MvPolynomial.eval (Fin.tail q) Z.metricStrictBound‖ ^ d := by
    intro q h1 h2
    have h := derivationLtMvPolynomial_3 hκ h1 h2
    have hExpIdentity_9 : (0 : ℝ) < 2 ^ A := by positivity
    refine lt_of_mul_lt_mul_left ?_ hExpIdentity_9.le
    calc 2 ^ A * (((4 * K1) ^ d + tailInProof_10 ^ d) * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A)
        = κ * ‖derivationInProof_2 Z.eqn (Fin.tail q, q 0)‖ * (1 + ‖Fin.tail q‖) ^ A := by rw [hLogIdentity_6]; ring
      _ < _ := h
  have hSpaceMvPolynomial : ∀ ξ : Space n, MvPolynomial.eval ξ Z.metricStrictBound ≠ 0 → 0 < mvPolynomialEval_11 K1 L1 Z ξ := fun ξ hΔ => by
    unfold mvPolynomialEval_11; exact div_pos (norm_pos_iff.2 hΔ) (by positivity)
  refine ⟨{q | MvPolynomial.eval (Fin.tail q) Z.metricStrictBound ≠ 0 ∧ detIdentity (spaceInProof_8 κ A Z q) < 1}, derivationEqn K1 L1 Z,
    2 * (d + 1) + 2 * (L1 + (L2 + A)) + (c0 + hAddIdentity_32) + c1 + c3Impl + 1, ?_, ?_, ?_, ?_⟩
  · have hT : Continuous fun q : Space (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply i.succ
    exact IsClosedIicIsCompactEmptyTheory.detIdentityDistinct (g := fun q => MvPolynomial.eval (Fin.tail q) Z.metricStrictBound)
      hL ((MvPolynomial.continuous_eval Z.metricStrictBound).comp hT)
      (fun q _ => FunAddAnalyticAtFunSumTheory.analyticAtGtMvPolynomial_5 Z.metricStrictBound q) (fun q hq => analyticAtSpace_2 κ A Z hq)
  · intro q hq
    obtain ⟨t, ht, -, hlt⟩ := derivationEqNorm_2 hK1 hValueNonneg_114 hMvPolynomialLeNorm hq.1 (hkeyImpl q hq.1 hq.2)
    exact (differentiableAtDerivationEqn hK1 hsep hq.1 ht hlt).differentiableWithinAt
  · intro q hq
    obtain ⟨t, ht, h1, hlt⟩ := derivationEqNorm_2 hK1 hValueNonneg_114 hMvPolynomialLeNorm hq.1 (hkeyImpl q hq.1 hq.2)
    have hσ := hSpaceMvPolynomial _ hq.1
    rw [derivationEqnEqT hK1 hsep hq.1 ht (by linarith)]
    exact ⟨⟨ht, hq.1⟩, h1.le⟩
  · rintro ⟨ξ, t⟩ ⟨ht, hΔ⟩ s hs
    simp only [UniformlyEncardCondition.completionIdentity] at ht hΔ hs ⊢
    set M := 1 + ‖ξ‖ with hMdefImpl
    set δ := ‖MvPolynomial.eval ξ Z.metricStrictBound‖ with hAddIdentity_8
    have hδ : 0 < δ := norm_pos_iff.2 hΔ
    have hM1 : 1 ≤ M := by simp [M]
    have hContDiffEqContDiffId : 0 ≤ detIdentity ξ := Finset.sum_nonneg fun i _ => by positivity
    have hN : 2 ≤ 2 + detIdentity ξ := by linarith
    have hMN : M ≤ 2 + detIdentity ξ := by
      have hξ : ‖ξ‖ ≤ 1 + detIdentity ξ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        have hi : ‖ξ i‖ ^ 2 ≤ detIdentity ξ := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        nlinarith [norm_nonneg (ξ i)]
      simp only [M]; linarith
    have hPowBound_86 : δ ≤ (2 + detIdentity ξ) ^ (c0 + hAddIdentity_32) := by
      calc δ ≤ tailInProof_10 * M ^ hAddIdentity_32 := hMvPolynomialLeNorm ξ
        _ ≤ 2 ^ c0 * (2 + detIdentity ξ) ^ hAddIdentity_32 := by gcongr
        _ ≤ (2 + detIdentity ξ) ^ c0 * (2 + detIdentity ξ) ^ hAddIdentity_32 := by gcongr
        _ = (2 + detIdentity ξ) ^ (c0 + hAddIdentity_32) := (pow_add _ _ _).symm
    have hi := powStrictBound_27 (k := 1) (L := L1) (c := c1) (K := 2 * K1) hδ hN
      hPowBound_86 hM1 hMN (by positivity) hc1.le (by omega) hs
    have hii := powStrictBound_27 (k := 0) (L := 0) (c := 0) (K := 1) hδ hN
      hPowBound_86 hM1 hMN one_pos (by norm_num) (by omega) hs
    have hAddIdentity_63 := powStrictBound_27 (k := d) (L := L2 + A) (c := c3Impl) (K := (n + 1 : ℝ) * κ * K2)
      hδ hN hPowBound_86 hM1 hMN (by positivity) hc3.le (by omega) hs
    simp only [pow_zero, mul_one, pow_one] at hi hii
    have hExpBound_9 : ‖s - t‖ < mvPolynomialEval_11 K1 L1 Z ξ / 2 := by
      have : mvPolynomialEval_11 K1 L1 Z ξ / 2 = δ / (2 * K1 * M ^ L1) := by
        rw [mvPolynomialEval_11, ← hMdefImpl, div_div]; congr 1; ring
      rw [this, lt_div_iff₀ (by positivity)]; linarith
    have hP : ‖derivationInProof_2 Z.eqn (ξ, s)‖ ≤ K2 * M ^ L2 * ‖s - t‖ := valuationAlgebraMap_5 ξ t s ht hii.le
    have hw : ∀ j, ‖Function.update (Fin.cons s ξ : Space (n + 1)) 0 1 j‖ ≤ M := by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [M]
      · rw [Function.update_of_ne (Fin.succ_ne_zero i), Fin.cons_succ]
        exact (norm_le_pi_norm ξ i).trans (by simp [M])
    set X := κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A / δ ^ d with hAlgebraMapEqEval
    have hClosedBallMembership : 0 ≤ X := by positivity
    have hValuePos_32 : (n + 1 : ℝ) * X < 1 := by
      rw [hAlgebraMapEqEval, mul_div_assoc', div_lt_one (by positivity)]
      calc (n + 1 : ℝ) * (κ * (K2 * M ^ L2 * ‖s - t‖) * M ^ A)
          = ‖s - t‖ * ((n + 1 : ℝ) * κ * K2 * M ^ (L2 + A)) := by rw [pow_add]; ring
        _ < δ ^ d := hAddIdentity_63
    have hX1 : X ≤ 1 := by nlinarith
    have subfieldInProof_128 : ∀ j, ‖spaceInProof_8 κ A Z (Fin.cons s ξ) j‖ ≤ X := by
      intro j
      have hvalImpl : ‖spaceInProof_8 κ A Z (Fin.cons s ξ) j‖ = κ * ‖derivationInProof_2 Z.eqn (ξ, s)‖ *
          ‖Function.update (Fin.cons s ξ : Space (n + 1)) 0 1 j‖ ^ A / δ ^ d := by
        simp only [spaceInProof_8, Fin.tail_cons, Fin.cons_zero, norm_mul, norm_div, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hκ, δ, ← hd]
      rw [hvalImpl, hAlgebraMapEqEval]
      gcongr
      exact hw j
    refine ⟨⟨by simpa using hΔ, ?_⟩, derivationEqnEqT hK1 hsep (by simpa using hΔ) (by simpa using ht)
      (by simpa using hExpBound_9)⟩
    calc detIdentity (spaceInProof_8 κ A Z (Fin.cons s ξ)) ≤ ∑ _j : Fin (n + 1), X ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (subfieldInProof_128 j) 2
      _ = (n + 1 : ℝ) * X ^ 2 := by simp
      _ ≤ (n + 1 : ℝ) * X := by gcongr; nlinarith
      _ < 1 := hValuePos_32

end Arithmetic.Hyperbolic
