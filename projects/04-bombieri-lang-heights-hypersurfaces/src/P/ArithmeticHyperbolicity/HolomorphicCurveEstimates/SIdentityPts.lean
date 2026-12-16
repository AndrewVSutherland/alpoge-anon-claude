import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.SIdentity
import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.SeminormedAddCommGroupNormLeInsert
import P.ArithmeticHyperbolicity.HolomorphicCurveEstimates.PowBound

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic.Hyperbolic
open DifferentiableSndSeminormedAddCommTheory

variable {n : ℕ}

private theorem valueNonneg_9 (ξ : Space n) : 0 ≤ detIdentity ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem normLeDetIdentity_5 (ξ : Space n) : 1 + ‖ξ‖ ≤ 2 + detIdentity ξ := by
  have h0 := valueNonneg_9 ξ
  have h : ‖ξ‖ ≤ 1 + detIdentity ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ detIdentity ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem detIdentityBound_4 (ξ : Space n) : 2 ≤ 2 + detIdentity ξ := by
  linarith [valueNonneg_9 ξ]

private theorem powBoundInProof_439 {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (hIntegrableGtMul : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul hIntegrableGtMul ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans hIntegrableGtMul)

private theorem derivationEqMvPolynomial (c : MvPolynomial (Fin n) ℂ) (q : Space n × ℂ) :
    derivationInProof_2 (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem normEqMax_2 (x y : Space n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem normLeDerivation {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (subgroupEquiv_3 : ℝ) (TrdegOverCondition : ℕ), 1 ≤ subgroupEquiv_3 ∧ ∀ i (p₀ q q' : Space n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖derivationInProof_2 (Q i) p₀‖ ≤ subgroupEquiv_3 * (1 + ‖p₀‖) ^ TrdegOverCondition ∧
      ‖derivationInProof_2 (Q i) q - derivationInProof_2 (Q i) q'‖ ≤ subgroupEquiv_3 * (1 + ‖p₀‖) ^ TrdegOverCondition * ‖q - q'‖ := by
  choose C D hC hbdImpl using fun i => evalGt_11 (Q i)
  choose C' D' hC' hloc using fun i => (evalGt_11 (Q i)).powerSeriesEqMvPolynomial
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have indepInProof_40 : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have hDi : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((hbdImpl i p₀ p₀).1).trans
      (powBoundInProof_439 (hC i) indepInProof_40 (by linarith [norm_nonneg p₀]) le_rfl hDi)
  · have indepInProof_40 : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have hDi : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (powBoundInProof_439 (hC' i) indepInProof_40 (by linarith [norm_nonneg p₀]) le_rfl hDi) (norm_nonneg _))

private theorem ptsLeDetIdentity_2 (Z : UniformlyEncardCondition n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.pts,
    ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ≤ C * (2 + detIdentity p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + detIdentity p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := mvPolynomialGt_10 Z.metricStrictBound
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := evalEqNorm Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (powBoundInProof_439 hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (normLeDetIdentity_5 p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (powBoundInProof_439 hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (normLeDetIdentity_5 p.1) (by omega))

private theorem normBoundInProof_76 (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem powBoundInProof_1544 {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (hSubMemPow : ε ≤ 1) (hδ : δ = ε * M) (hLe_2 : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (hkeyImpl : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have hCoeffEqLeOfMulLeMulRight : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have hSqrtEqLeTrans : ε ≤ ε * M := by nlinarith
  have hEqn_2 : ε / 2 ≤ δ' := by rw [hδ] at hLe_2; linarith
  have hQParamIdentity : ε ≤ δ := by rw [hδ]; exact hSqrtEqLeTrans
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have hRangeEqOneLePow : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le hSubMemPow (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le hSubMemPow (by omega)
  have hPowEqBy_253 : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) hSubMemPow
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le hEqn_2 e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right hPowEqBy_253 (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this hRangeEqOneLePow hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le hQParamIdentity e) (pow_le_pow_left₀ hq.le hEqn_2 e) (by positivity)
        (pow_nonneg (hε.le.trans hQParamIdentity) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem pts_7 (Z : UniformlyEncardCondition n) : Z.pts.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Space n, MvPolynomial.eval ξ Z.metricStrictBound ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.powNeZero_2 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have hdegImpl : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hdegImpl
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [derivationInProof_2, Polynomial.eval_map] using hs


private theorem sIdentity_58 (Z : UniformlyEncardCondition n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {mvPolynomialInProof_1018 : Space n} {s₀ : ℂ} (hp : (mvPolynomialInProof_1018, s₀) ∈ Z.pts) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (hSubMemPow : ε ≤ 1) (hMvPolynomialEqMul : ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound‖ = ε * M)
    (hDerivationBound : ε ≤ ‖derivationInProof_2 Z.eqn.derivative (mvPolynomialInProof_1018, s₀)‖)
    (hkeyImpl : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (bindEqAlgebraMap : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖derivationInProof_2 Z.eqn q - derivationInProof_2 Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (spaceInProof_34 : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖derivationInProof_2 Z.eqn.derivative q - derivationInProof_2 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (spaceInProof_32 : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.metricStrictBound - MvPolynomial.eval q'.1 Z.metricStrictBound‖ ≤ M * ‖q - q'‖)
    (spaceInProof_35 : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.metricStrictBound ^ e - MvPolynomial.eval q'.1 Z.metricStrictBound ^ e‖ ≤ M * ‖q - q'‖)
    (matrixOfApply : ∀ i, ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖derivationInProof_2 (S i) q - derivationInProof_2 (S i) q'‖ ≤ M * ‖q - q'‖)
    (univIdentityMemSpan : ∀ i, ‖derivationInProof_2 (S i) (mvPolynomialInProof_1018, s₀)‖ ≤ M) :
    ∃ t : Space n → ℂ, ∃ ρ > 0, (Z.IsOpenDifferentiableOnCondition (ball mvPolynomialInProof_1018 r) t ∧ t mvPolynomialInProof_1018 = s₀ ∧
        ∀ ξ ∈ ball mvPolynomialInProof_1018 r, ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ∧
          ‖Z.matrixIdentity_3 S e (ξ, t ξ) - Z.matrixIdentity_3 S e (mvPolynomialInProof_1018, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball mvPolynomialInProof_1018 r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → derivationInProof_2 Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : derivationInProof_2 Z.eqn (mvPolynomialInProof_1018, s₀) = 0 := hp.1
  have hM0Impl : 0 < M := by linarith
  have hself : ‖(mvPolynomialInProof_1018, s₀) - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound‖ with mvPolynomialEval_50
  have hValueNonneg : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := derivationInProof_2 Z.eqn.derivative (mvPolynomialInProof_1018, s₀) with lamInProof_115
  have hLamNonneg_2 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at hDerivationBound; linarith
  have expInProof_148 : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have h2InProof_5 : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hSubMemPow (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h2InProof_5 (mul_pos (pow_pos hM0Impl 2) hr).le]
  have hLe_73 : ε ^ 2 ≤ ε := by nlinarith
  have hPowEqBy_161 : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos hM0Impl hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos hM0Impl 2) hr).le
    nlinarith
  have hMulIdentity_215 : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with faInProof_2
  have kInProof : 0 < ρ := div_pos hε0 (by linarith)
  have hRStrictBound_2 : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have algebraMapInProof_148 : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hLamEqBy_12 : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [faInProof_2]; field_simp
    linarith
  have hderImpl : ∀ x ∈ ball mvPolynomialInProof_1018 r, ∀ s ∈ closedBall s₀ ρ,
      ‖derivationInProof_2 Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (mvPolynomialInProof_1018, s₀)‖ ≤ ρ := by rw [normEqMax_2]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (mvPolynomialInProof_1018, s₀)‖ := spaceInProof_34 _ _ (hd.trans algebraMapInProof_148) hself
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd hM0Impl.le
      _ ≤ _ := hLamEqBy_12
  have pairInProof_27 : ∀ x y : Space n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [normEqMax_2, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have hstalk : ∀ x ∈ ball mvPolynomialInProof_1018 r, ‖derivationInProof_2 Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := bindEqAlgebraMap (x, s₀) (mvPolynomialInProof_1018, s₀) (by rw [pairInProof_27]; linarith) hself
    rw [hp1, sub_zero, pairInProof_27] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le hM0Impl.le)
  have hstart : ∀ x ∈ ball mvPolynomialInProof_1018 r, 2 * ‖derivationInProof_2 Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (hstalk x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [faInProof_2, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right hDerivationBound hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have h6Impl : 2 * ‖derivationInProof_2 Z.eqn (x, s₀)‖ * (4 * M) = ‖derivationInProof_2 Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball mvPolynomialInProof_1018 r, ∀ y ∈ ball mvPolynomialInProof_1018 r, ∀ s ∈ closedBall s₀ ρ,
      ‖derivationInProof_2 Z.eqn (x, s) - derivationInProof_2 Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 := by rw [normEqMax_2]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 := by rw [normEqMax_2]; exact max_le (by linarith) (by linarith)
    have := bindEqAlgebraMap _ _ h1 h2
    rwa [pairInProof_27] at this
  obtain ⟨t, htd, ht⟩ := EdistNeTopExistsFixedPointTheory.sIdentity_4 (F := fun q : Space n × ℂ => derivationInProof_2 Z.eqn q)
    (F' := fun q => derivationInProof_2 Z.eqn.derivative q) (evalGt_5 Z.eqn)
    (fun x s => hasDerivAtGtEval_2 Z.eqn x s) hLamNonneg_2 hderImpl hstart hlip
  have ht0Impl : t mvPolynomialInProof_1018 = s₀ := ((ht mvPolynomialInProof_1018 (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self kInProof.le) hp1).symm
  have hMvPolynomialEqBy_7 : ∀ ξ ∈ ball mvPolynomialInProof_1018 r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.metricStrictBound‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.metricStrictBound - MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound‖ ≤ M * ‖(ξ, s₀) - (mvPolynomialInProof_1018, s₀)‖ :=
      spaceInProof_32 (ξ, s₀) (mvPolynomialInProof_1018, s₀) (by rw [pairInProof_27]; linarith) hself
    rw [pairInProof_27] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound) (MvPolynomial.eval ξ Z.metricStrictBound)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - mvPolynomialInProof_1018‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le hM0Impl.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [hMvPolynomialEqMul]; linarith
    linarith
  have circleMapInProof_4 : Z.IsOpenDifferentiableOnCondition (ball mvPolynomialInProof_1018 r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := hMvPolynomialEqBy_7 ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, kInProof, ⟨circleMapInProof_4, ht0Impl, fun ξ hξ => ⟨hMvPolynomialEqBy_7 ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have hAevalIffEval := mem_ball_iff_norm.1 hξ
  have htbImpl := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := hstalk ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left hDerivationBound (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, UniformlyEncardCondition.matrixIdentity_3]
  have hFactorialIdentity : MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound ^ e ≠ 0 := pow_ne_zero _ hp.2
  have hPowBound_73 : MvPolynomial.eval ξ Z.metricStrictBound ^ e ≠ 0 := pow_ne_zero _ (circleMapInProof_4.2.2 ξ hξ).2
  refine (normBoundInProof_76 _ _ _ _ hFactorialIdentity hPowBound_73).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (mvPolynomialInProof_1018, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [normEqMax_2]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have valuationAlgebraMap_5 : ‖(ξ, t ξ) - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 := by
    rw [normEqMax_2]; exact max_le (by linarith) hτ1
  have ha := (matrixOfApply i (ξ, t ξ) (mvPolynomialInProof_1018, s₀) valuationAlgebraMap_5 hself).trans (mul_le_mul_of_nonneg_left hd hM0Impl.le)
  have hc : ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound ^ e - MvPolynomial.eval ξ Z.metricStrictBound ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound ^ e - MvPolynomial.eval ξ Z.metricStrictBound ^ e‖ ≤
        M * ‖(mvPolynomialInProof_1018, s₀) - (ξ, s₀)‖ := spaceInProof_35 (mvPolynomialInProof_1018, s₀) (ξ, s₀) hself (by rw [pairInProof_27]; linarith)
    rw [pairInProof_27, norm_sub_rev mvPolynomialInProof_1018 ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hAevalIffEval.le hM0Impl.le)
  exact powBoundInProof_1544 e hM1 hr.le hε0 hSubMemPow hMvPolynomialEqMul (by linarith [hMvPolynomialEqBy_7 ξ hξ]) hτ hkeyImpl (norm_nonneg _) ha (univIdentityMemSpan i)
    (norm_nonneg _) hc


private theorem tailIdentity_5 (Z : UniformlyEncardCondition n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.pts, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ^ K / (C * (2 + detIdentity p.1) ^ D) →
      ∃ t : Space n → ℂ, ∃ ρ > 0, (Z.IsOpenDifferentiableOnCondition (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.metricStrictBound‖ ∧
          ‖Z.matrixIdentity_3 S e (ξ, t ξ) - Z.matrixIdentity_3 S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → derivationInProof_2 Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.normIdentity_2
  obtain ⟨subgroupEquiv_3, TrdegOverCondition, hCm, hbdImpl⟩ := normLeDerivation
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.metricStrictBound, Polynomial.C (Z.metricStrictBound ^ e), B])
  obtain ⟨addSubgroupInProof_2, KillKillData, hCr, oneLeExpExp⟩ := evalEqNorm Z.eqn Z.monic
  have hAddNonneg_3 : 0 < subgroupEquiv_3 := by linarith
  refine ⟨2 ^ (e + 4) * (subgroupEquiv_3 * (2 + addSubgroupInProof_2) ^ TrdegOverCondition) ^ (2 * e + 4), (KillKillData + 1) * TrdegOverCondition * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos hAddNonneg_3 (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨mvPolynomialInProof_1018, s₀⟩ hp r hr hrle
  dsimp only at hrle ⊢
  have hp1 : derivationInProof_2 Z.eqn (mvPolynomialInProof_1018, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + detIdentity mvPolynomialInProof_1018 := detIdentityBound_4 mvPolynomialInProof_1018
  set u := 2 + detIdentity mvPolynomialInProof_1018 with starProjectionInProof
  set W := 1 + ‖(mvPolynomialInProof_1018, s₀)‖ with spaceInProof_39
  have hW1Impl : 1 ≤ W := by linarith [norm_nonneg (mvPolynomialInProof_1018, s₀)]
  have hIsUnitEqBy : W ≤ (2 + addSubgroupInProof_2) * u ^ (KillKillData + 1) := by
    have h1 : ‖(mvPolynomialInProof_1018, s₀)‖ ≤ ‖mvPolynomialInProof_1018‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg mvPolynomialInProof_1018])
    have h2 : 1 + ‖mvPolynomialInProof_1018‖ ≤ u := normLeDetIdentity_5 mvPolynomialInProof_1018
    have h3 : ‖s₀‖ ≤ addSubgroupInProof_2 * u ^ KillKillData :=
      (oneLeExpExp mvPolynomialInProof_1018 s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 KillKillData) hCr)
    have h4 : u ≤ u ^ (KillKillData + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (KillKillData + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : addSubgroupInProof_2 * u ^ KillKillData ≤ addSubgroupInProof_2 * u ^ (KillKillData + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hCr
    have h6Impl : 0 ≤ u ^ (KillKillData + 1) := by positivity
    nlinarith
  set M := subgroupEquiv_3 * W ^ TrdegOverCondition with infinitePlaceMult_12
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hCm (one_le_pow₀ hW1Impl)
  have hM0Impl : 0 < M := by linarith
  have boundedDegree_139 : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (subgroupEquiv_3 * (2 + addSubgroupInProof_2) ^ TrdegOverCondition) ^ (2 * e + 4) * u ^ ((KillKillData + 1) * TrdegOverCondition * (2 * e + 4)) := by
    have : M ≤ subgroupEquiv_3 * (2 + addSubgroupInProof_2) ^ TrdegOverCondition * u ^ ((KillKillData + 1) * TrdegOverCondition) := by
      rw [infinitePlaceMult_12, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hIsUnitEqBy TrdegOverCondition) hAddNonneg_3.le
    rw [mul_assoc, pow_mul _ ((KillKillData + 1) * TrdegOverCondition), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0Impl.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound‖ with mvPolynomialEval_50
  have hValueNonneg : 0 < δ := norm_pos_iff.mpr hp.2
  have hself : ‖(mvPolynomialInProof_1018, s₀) - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 := by simp
  have bindEqAlgebraMap : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖derivationInProof_2 Z.eqn q - derivationInProof_2 Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (hbdImpl (Sum.inr 0) (mvPolynomialInProof_1018, s₀) q q' hq hq').2
  have spaceInProof_34 : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖derivationInProof_2 Z.eqn.derivative q - derivationInProof_2 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (hbdImpl (Sum.inr 1) (mvPolynomialInProof_1018, s₀) q q' hq hq').2
  have spaceInProof_32 : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.metricStrictBound - MvPolynomial.eval q'.1 Z.metricStrictBound‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖derivationInProof_2 (Polynomial.C Z.metricStrictBound) q - derivationInProof_2 (Polynomial.C Z.metricStrictBound) q'‖ ≤ M * ‖q - q'‖ :=
      (hbdImpl (Sum.inr 2) (mvPolynomialInProof_1018, s₀) q q' hq hq').2
    rwa [derivationEqMvPolynomial, derivationEqMvPolynomial] at h
  have spaceInProof_35 : ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.metricStrictBound ^ e - MvPolynomial.eval q'.1 Z.metricStrictBound ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖derivationInProof_2 (Polynomial.C (Z.metricStrictBound ^ e)) q - derivationInProof_2 (Polynomial.C (Z.metricStrictBound ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (hbdImpl (Sum.inr 3) (mvPolynomialInProof_1018, s₀) q q' hq hq').2
    rwa [derivationEqMvPolynomial, derivationEqMvPolynomial, map_pow, map_pow] at h
  have matrixOfApply : ∀ i, ∀ q q' : Space n × ℂ, ‖q - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 → ‖q' - (mvPolynomialInProof_1018, s₀)‖ ≤ 1 →
      ‖derivationInProof_2 (S i) q - derivationInProof_2 (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (hbdImpl (Sum.inl i) (mvPolynomialInProof_1018, s₀) q q' hq hq').2
  have gBImpl : ‖derivationInProof_2 B (mvPolynomialInProof_1018, s₀)‖ ≤ M := (hbdImpl (Sum.inr 4) (mvPolynomialInProof_1018, s₀) _ _ hself hself).1
  have univIdentityMemSpan : ∀ i, ‖derivationInProof_2 (S i) (mvPolynomialInProof_1018, s₀)‖ ≤ M := fun i => (hbdImpl (Sum.inl i) (mvPolynomialInProof_1018, s₀) _ _ hself hself).1
  have hByIdentity_210 : δ ≤ M := by
    have h : ‖derivationInProof_2 (Polynomial.C Z.metricStrictBound) (mvPolynomialInProof_1018, s₀)‖ ≤ M := (hbdImpl (Sum.inr 2) (mvPolynomialInProof_1018, s₀) _ _ hself hself).1
    rwa [derivationEqMvPolynomial] at h
  set lam := derivationInProof_2 Z.eqn.derivative (mvPolynomialInProof_1018, s₀) with lamInProof_115
  have hrootsInProof_8 : MvPolynomial.eval mvPolynomialInProof_1018 Z.metricStrictBound = derivationInProof_2 B (mvPolynomialInProof_1018, s₀) * lam := by
    have h := congrArg (fun Q => derivationInProof_2 Q (mvPolynomialInProof_1018, s₀)) hAB
    simp only [derivationInProof_2, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have hlam : δ ≤ M * ‖lam‖ := by
    rw [mvPolynomialEval_50, hrootsInProof_8, norm_mul]; exact mul_le_mul_of_nonneg_right gBImpl (norm_nonneg _)
  have hLamNonneg_2 : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at hlam; linarith
  set ε := δ / M with hPowIdentity_24
  have hε0 : 0 < ε := div_pos hValueNonneg hM0Impl
  have hSubMemPow : ε ≤ 1 := (div_le_one hM0Impl).2 hByIdentity_210
  have hDerivationBound : ε ≤ ‖lam‖ := (div_le_iff₀ hM0Impl).2 (by linarith [hlam])
  have hMvPolynomialEqMul : δ = ε * M := by rw [hPowIdentity_24]; field_simp
  have hkeyImpl : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have hCuImpl : 0 < 2 ^ (e + 4) * (subgroupEquiv_3 * (2 + addSubgroupInProof_2) ^ TrdegOverCondition) ^ (2 * e + 4) * u ^ ((KillKillData + 1) * TrdegOverCondition * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos hAddNonneg_3 (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left boundedDegree_139 hr.le).trans ((le_div_iff₀ hCuImpl).1 hrle)
    rw [hMvPolynomialEqMul, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos hM0Impl _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact sIdentity_58 Z N e S hp hr hM1 hε0 hSubMemPow hMvPolynomialEqMul hDerivationBound hkeyImpl bindEqAlgebraMap spaceInProof_34 spaceInProof_32 spaceInProof_35 matrixOfApply univIdentityMemSpan

theorem sIdentityPts : PolynomialMvPolynomialCondition := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := tailIdentity_5 Z N e S
  obtain ⟨C₀, D₀, hValueNonneg_35⟩ := ptsLeDetIdentity_2 Z
  refine ⟨pts_7 Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ := norm_pos_iff.mpr hp.2
    have hu := detIdentityBound_4 p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ^ K / (C * (2 + detIdentity p.1) ^ D) := by
      have : 0 < 2 + detIdentity p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : Space n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ^ K /
          (C * (2 + detIdentity p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : Space n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.metricStrictBound‖ ^ K /
          (C * (2 + detIdentity p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : Space n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : Space n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : Space n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : Space n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨hq1Impl, hq2Impl, hq3, hq4⟩ hq
    rw [huniq q.1 hq1Impl q.2 hq2Impl hq.1, huniq q.1 hq1Impl (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [PowUnboundedOfOneLtPowLePowOfLeOneTheory.powBoundInProof_408 C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ := norm_pos_iff.mpr hp.2
    have hu := detIdentityBound_4 p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (hValueNonneg_35 p hp).1
    refine ⟨h2, (hValueNonneg_35 p hp).2.trans h1, ?_⟩
    have hMatrixBound : 0 < Z.completionIdentity a p.1 := by
      have : 0 < 2 + detIdentity p.1 := by linarith
      unfold UniformlyEncardCondition.completionIdentity; positivity
    obtain ⟨t, ρ, hρ, hprop, -⟩ := hloc p hp (Z.completionIdentity a p.1) hMatrixBound h3
    exact ⟨t, hprop⟩

end Arithmetic.Hyperbolic
