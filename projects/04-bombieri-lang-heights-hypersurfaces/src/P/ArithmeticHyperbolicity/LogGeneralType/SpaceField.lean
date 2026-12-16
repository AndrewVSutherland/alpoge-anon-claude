import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.HyperbolicCones.ArithmeticHyperbolic

noncomputable section

open Metric Complex Set Filter Topology MeasureTheory Arithmetic.Hyperbolic.StepProofs.EtaleCoordinatesCondition_5

namespace Arithmetic.Hyperbolic.Log

variable {N n : ℕ}

private theorem starLeNorm {k : ℕ} (u v : Space k) : ‖u ⬝ᵥ v‖ ≤ k * ‖u‖ * ‖v‖ := by
  calc ‖u ⬝ᵥ v‖ = ‖∑ i, u i * v i‖ := rfl
    _ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, ‖u‖ * ‖v‖ := by
        gcongr with i
        rw [norm_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
    _ = k * ‖u‖ * ‖v‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem smulApplySmulEqMulEq_2 {R P : ℕ} (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) (y : Space N) (a : ℂ)
    (c : Space R) : sumEqRange σ y (a • c) = a • sumEqRange σ y c := by
  funext l
  simp [sumEqRange, Finset.mul_sum, mul_assoc]

private theorem analyticAtGt_51 {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {R P : ℕ}
    (σ : Fin R → Fin P → MvPolynomial (Fin N) ℂ) {X : Z → Space N} {b : Z → Space R} {z : Z}
    (hX : AnalyticAt ℂ X z) (hb : AnalyticAt ℂ b z) : AnalyticAt ℂ (fun w => sumEqRange σ (X w) (b w)) z := by
  rw [analyticAt_pi_iff]
  intro l
  have h := Finset.analyticAt_sum (f := fun i w => b w i * MvPolynomial.eval (X w) (σ i l)) Finset.univ
    (fun i _ => (analyticAt_pi_iff.1 hb i).mul
      ((AnalyticOnNhd.eval_mvPolynomial (σ i l) (X z) trivial).comp hX))
  convert h using 1
  ext w
  simp [sumEqRange]

private theorem mLeNorm (C : Pair N n) (T : ℝ) : ∃ m > 0, ∀ (y : Space N) (ℓ : Space C.P),
    ‖ℓ‖ ≤ T → (ℓ ⬝ᵥ fun a => MvPolynomial.eval y (C.euler a)) = 1 → m ≤ ‖y‖ := by
  set g : Space N → Space C.P := fun y a => MvPolynomial.eval y (C.euler a) with hg
  have hgcImpl : Continuous g := continuous_pi fun a => MvPolynomial.continuous_eval (C.euler a)
  have hg0 : g 0 = 0 := by
    funext a
    show MvPolynomial.eval 0 (C.euler a) = 0
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    exact (C.degrees.2.2 a).coeff_eq_zero (by simp)
  obtain ⟨m, hm, hmgImpl⟩ := Metric.continuousAt_iff.1 hgcImpl.continuousAt (1 / (C.P * |T| + 1)) (by positivity)
  refine ⟨m, hm, fun y ℓ hℓ h1 => ?_⟩
  by_contra hlt
  have hgy : ‖g y‖ < 1 / (C.P * |T| + 1) := by
    have h := hmgImpl (x := y) (by rw [dist_zero_right]; exact not_le.1 hlt)
    rwa [hg0, dist_zero_right] at h
  have h1Impl : ℓ ⬝ᵥ g y = 1 := h1
  have h2 : (1 : ℝ) ≤ C.P * ‖ℓ‖ * ‖g y‖ := by
    have := starLeNorm ℓ (g y)
    rwa [h1Impl, norm_one] at this
  have h3 : C.P * ‖ℓ‖ * ‖g y‖ ≤ C.P * |T| * ‖g y‖ := by
    gcongr
    exact hℓ.trans (le_abs_self T)
  rw [lt_div_iff₀ (by positivity)] at hgy
  nlinarith [norm_nonneg (g y)]

private theorem normLeFderiv_4 {R P : ℕ} {Φ : Space N × Space R → Space P} {T ρ : ℝ}
    (hΦ : ∀ y : Space N, ‖y‖ ≤ T → ∀ c ∈ closedBall (0 : Space R) ρ, AnalyticAt ℂ Φ (y, c)) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ ∀ y : Space N, ‖y‖ ≤ T → ∀ c ∈ closedBall (0 : Space R) ρ,
      ‖Φ (y, c)‖ ≤ M₀ ∧ ‖fderiv ℂ Φ (y, c)‖ ≤ M₁ := by
  have hK : IsCompact (closedBall (0 : Space N) T ×ˢ closedBall (0 : Space R) ρ) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have ha : ∀ p ∈ closedBall (0 : Space N) T ×ˢ closedBall (0 : Space R) ρ, AnalyticAt ℂ Φ p :=
    fun p hp => hΦ p.1 (by simpa using hp.1) p.2 hp.2
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn fun p hp => (ha p hp).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn fun p hp =>
    (ha p hp).fderiv.continuousAt.continuousWithinAt
  refine ⟨max A 0, max B 0, le_max_right _ _, le_max_right _ _, fun y hy c hc => ⟨?_, ?_⟩⟩
  · exact (hA (y, c) ⟨by simpa using hy, hc⟩).trans (le_max_left _ _)
  · exact (hB (y, c) ⟨by simpa using hy, hc⟩).trans (le_max_left _ _)

private theorem normBoundInProof_261 {R P : ℕ} {Φ : Space N × Space R → Space P} {y : Space N} {ρ M : ℝ}
    (hΦ : ∀ c ∈ closedBall (0 : Space R) ρ, DifferentiableAt ℂ Φ (y, c) ∧ ‖fderiv ℂ Φ (y, c)‖ ≤ M)
    {c : Space R} (hc : c ∈ closedBall (0 : Space R) ρ) : ‖Φ (y, c) - Φ (y, 0)‖ ≤ M * ‖c‖ := by
  have h0 : (0 : Space R) ∈ closedBall (0 : Space R) ρ := mem_closedBall_self (dist_nonneg.trans hc)
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun c' => Φ (y, c'))
    (f' := fun c' => (fderiv ℂ Φ (y, c')).comp (ContinuousLinearMap.inr ℂ (Space N) (Space R)))
    (fun c' hc' => ((hΦ c' hc').1.hasFDerivAt.comp c' (hasFDerivAt_prodMk_right y c')).hasFDerivWithinAt)
    (fun c' hc' => (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      calc ‖fderiv ℂ Φ (y, c')‖ * ‖ContinuousLinearMap.inr ℂ (Space N) (Space R)‖ ≤ M * 1 :=
            mul_le_mul (hΦ c' hc').2 (ContinuousLinearMap.norm_inr_le_one ℂ (Space N) (Space R)) (norm_nonneg _)
              ((norm_nonneg _).trans (hΦ c' hc').2)
        _ = M := mul_one M))
    (convex_closedBall 0 ρ) h0 hc
  simpa using h

private theorem derivLeFderiv_3 {R P : ℕ} {Φ : Space N × Space R → Space P} {X : ℂ → Space N}
    {c : ℂ → Space R} {z : ℂ} (hX : DifferentiableAt ℂ X z) (hc : DifferentiableAt ℂ c z)
    (hΦ : DifferentiableAt ℂ Φ (X z, c z)) :
    ‖deriv (fun w => Φ (X w, c w)) z‖ ≤ ‖fderiv ℂ Φ (X z, c z)‖ * (‖deriv X z‖ + ‖deriv c z‖) := by
  have h := hΦ.hasFDerivAt.comp_hasDerivAt z (hX.hasDerivAt.prodMk hc.hasDerivAt)
  rw [show deriv (fun w => Φ (X w, c w)) z = _ from h.deriv]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  rw [Prod.norm_def]
  exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

private theorem integrableOnGtDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {f : ℂ → F} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) :=
  ((hf.deriv.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    ball_subset_closedBall

private theorem ballLeVolume {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {R : ℕ}
    {f : ℂ → F} {X : ℂ → Space N} {b : ℂ → Space R} {T a : ℝ} (hX : AnalyticOnNhdClosedBallCondition T X) (hb : AnalyticOnNhdClosedBallCondition T b)
    (hf : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ a * (‖deriv X z‖ + ‖deriv b z‖ + 1)) :
    ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 ≤ 3 * a ^ 2 * (2 * T + volume.real (ball (0 : ℂ) 1)) := by
  have iX := integrableOnGtDeriv hX.1
  have ib := integrableOnGtDeriv hb.1
  have i1Impl : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (ball 0 1) :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hIntegrableOnIdentity_5 : IntegrableOn (fun z => ‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2) (ball 0 1) := iX.add ib
  have hsum : IntegrableOn (fun z => 3 * a ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2 + 1)) (ball 0 1) :=
    ((iX.add ib).add i1Impl).const_mul (3 * a ^ 2)
  calc ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2
      ≤ ∫ z in ball (0 : ℂ) 1, 3 * a ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2 + 1) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) hsum ?_
        refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
        have hx := norm_nonneg (deriv X z)
        have hy := norm_nonneg (deriv b z)
        have h3 : (‖deriv X z‖ + ‖deriv b z‖ + 1) ^ 2 ≤ 3 * (‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2 + 1) := by
          nlinarith [sq_nonneg (‖deriv X z‖ - ‖deriv b z‖), sq_nonneg (‖deriv X z‖ - 1),
            sq_nonneg (‖deriv b z‖ - 1)]
        calc ‖deriv f z‖ ^ 2 ≤ (a * (‖deriv X z‖ + ‖deriv b z‖ + 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hf z hz) 2
          _ = a ^ 2 * (‖deriv X z‖ + ‖deriv b z‖ + 1) ^ 2 := by ring
          _ ≤ a ^ 2 * (3 * (‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2 + 1)) := by gcongr
          _ = 3 * a ^ 2 * (‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2 + 1) := by ring
    _ = 3 * a ^ 2 * ((∫ z in ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2) + (∫ z in ball (0 : ℂ) 1, ‖deriv b z‖ ^ 2) +
          volume.real (ball (0 : ℂ) 1)) := by
        rw [integral_const_mul, integral_add (μ := volume.restrict (ball (0 : ℂ) 1))
          (f := fun z => ‖deriv X z‖ ^ 2 + ‖deriv b z‖ ^ 2) (g := fun _ => (1 : ℝ)) hIntegrableOnIdentity_5 i1Impl,
          integral_add (μ := volume.restrict (ball (0 : ℂ) 1)) (f := fun z => ‖deriv X z‖ ^ 2)
          (g := fun z => ‖deriv b z‖ ^ 2) iX ib, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ 3 * a ^ 2 * (2 * T + volume.real (ball (0 : ℂ) 1)) := by
        have := hX.2.2
        have := hb.2.2
        gcongr
        linarith

private theorem derivIdentity_15 {R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    {E : Space N × Space R → Space N} {y : Space N} {c : Space R} (z : ℂ)
    (hd : DifferentiableAt ℂ E (y, 0)) (hfd : ∀ c, fderiv ℂ E (y, 0) (0, c) = sumEqRange σ y c) :
    deriv (fun s : ℂ => E (y, (s * z) • c)) 0 = z • sumEqRange σ y c := by
  have hLogBound_36 : HasDerivAt (fun s : ℂ => ((y, (s * z) • c) : Space N × Space R)) ((0 : Space N), z • c) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id' (0 : ℂ)).mul_const z).smul_const c
  have hd' : HasFDerivAt E (fderiv ℂ E (y, 0)) (y, ((0 : ℂ) * z) • c) := by
    rw [zero_mul, zero_smul]; exact hd.hasFDerivAt
  refine (hd'.comp_hasDerivAt (0 : ℂ) hLogBound_36).deriv.trans ?_
  rw [hfd, smulApplySmulEqMulEq_2]

private theorem derivIdentity_23 {R : ℕ} (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ)
    {E : Space N × Space R → Space N} {X : ℂ → Space N} {b : ℂ → Space R} (t : ℂ)
    (hX : AnalyticAt ℂ X 0) (hb : AnalyticAt ℂ b 0) (hE0 : ∀ᶠ z in 𝓝 0, E (X z, 0) = X z)
    (hd : DifferentiableAt ℂ E (X 0, 0)) (hfd : ∀ c, fderiv ℂ E (X 0, 0) (0, c) = sumEqRange σ (X 0) c) :
    deriv (fun z => E (X z, (t * z) • b z)) 0 = deriv X 0 + t • deriv (fun z => z • sumEqRange σ (X z) (b z)) 0 := by
  have hX' := hX.differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun z : ℂ => (t * z) • b z) ((t * 0) • deriv b 0 + (t * 1) • b 0) 0 :=
    ((hasDerivAt_id' (0 : ℂ)).const_mul t).smul hb.differentiableAt.hasDerivAt
  rw [mul_zero, zero_smul, zero_add, mul_one] at hc
  have hEImpl : HasFDerivAt E (fderiv ℂ E (X 0, 0)) (X 0, (t * 0) • b 0) := by
    rw [mul_zero, zero_smul]; exact hd.hasFDerivAt
  have h1 : fderiv ℂ E (X 0, 0) (deriv X 0, 0) = deriv X 0 := by
    have hg0 : HasDerivAt (fun z => ((X z, (0 : Space R)) : Space N × Space R)) (deriv X 0, 0) 0 :=
      hX'.prodMk (hasDerivAt_const _ _)
    have h3 : HasDerivAt X (fderiv ℂ E (X 0, 0) (deriv X 0, 0)) 0 := by
      refine (hd.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hg0).congr_of_eventuallyEq ?_
      filter_upwards [hE0] with z hz
      exact hz.symm
    exact h3.unique hX'
  have hV : HasDerivAt (fun w : ℂ => w • sumEqRange σ (X w) (b w))
      ((0 : ℂ) • deriv (fun w => sumEqRange σ (X w) (b w)) 0 + (1 : ℂ) • sumEqRange σ (X 0) (b 0)) 0 :=
    (hasDerivAt_id' (0 : ℂ)).smul (analyticAtGt_51 σ hX hb).differentiableAt.hasDerivAt
  have hsplit : ((deriv X 0, t • b 0) : Space N × Space R) = (deriv X 0, 0) + (0, t • b 0) := by simp
  refine (hEImpl.comp_hasDerivAt (0 : ℂ) (hX'.prodMk hc)).deriv.trans ?_
  rw [hV.deriv, zero_smul, zero_add, one_smul, hsplit, map_add, h1, hfd, smulApplySmulEqMulEq_2]

theorem spaceField_2 : EtaleCoordinatesCondition_5 := by
  intro hAevalIffMembership N n C T
  obtain ⟨ρ, hρ, E, hE⟩ := hAevalIffMembership N n C T
  obtain ⟨M₀, M₁, hOneBound_23, hM₁, hM⟩ := normLeFderiv_4 (Φ := E) (T := T) (ρ := ρ)
    fun y hy c hc => ((hE y hy).2.2 c hc).1
  obtain ⟨_, hDerivInProof_16, _, hDerivInProof_15, hΦ⟩ := normLeFderiv_4
    (Φ := fun p : Space N × Space C.R => sumEqRange C.field p.1 p.2) (T := T) (ρ := T)
    fun y _ c _ => analyticAtGt_51 C.field analyticAt_fst analyticAt_snd
  obtain ⟨m, hm, subringIdentity_57⟩ := mLeNorm C T
  set T₁ : ℝ := |T| + 1 with hT₁
  have hLtOfLtOfLeIdentity_9 : 0 < T₁ := by positivity
  set ρ' : ℝ := min ρ (m / (2 * (M₁ + 1))) with hLamBound_4
  have hValuePos_38 : 0 < ρ' := lt_min hρ (by positivity)
  set r : ℝ := ρ' / (2 * T₁) with aevalCoeff_6
  have hr : 0 < r := by positivity
  have realInProof_70 : 2 * r * T₁ = ρ' := by rw [aevalCoeff_6]; field_simp
  set K : ℝ := M₁ * (1 + r * T₁) with derivInProof_4
  have hK : 0 ≤ K := by positivity
  have hvol : 0 ≤ volume.real (ball (0 : ℂ) 1) := measureReal_nonneg
  set D : ℝ := 2 * T₁ + volume.real (ball (0 : ℂ) 1) with hD
  have hD0 : 0 ≤ D := by positivity
  set T' : ℝ := M₁ * T₁ + 3 * (M₁ * T₁ + hDerivInProof_16) ^ 2 * D + 4 * M₀ / r ^ 2 + 8 * M₀ / r ^ 3 +
    3 * (4 * K / r ^ 2) ^ 2 * D + 3 * (8 * K / r ^ 3) ^ 2 * D with hT'
  have hp1 : 0 ≤ M₁ * T₁ := by positivity
  have hp2 : 0 ≤ 3 * (M₁ * T₁ + hDerivInProof_16) ^ 2 * D := by positivity
  have hp3 : 0 ≤ 4 * M₀ / r ^ 2 := by positivity
  have hPowEqZeroLe : 0 ≤ 8 * M₀ / r ^ 3 := by positivity
  have hPBound : 0 ≤ 3 * (4 * K / r ^ 2) ^ 2 * D := by positivity
  have hMulDivisibility : 0 ≤ 3 * (8 * K / r ^ 3) ^ 2 * D := by positivity
  have hMinLeLeftIdentity : ρ' ≤ ρ := min_le_left _ _
  have primesInProof_24 : ρ' ≤ m / (2 * (M₁ + 1)) := min_le_right _ _
  clear_value T₁ ρ' r K D T'
  refine ⟨r, hr, T', fun X c L b hB hb => ?_⟩
  have hX := hB.2.1
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hT : 0 ≤ T := (norm_nonneg _).trans (hX.2.1 0 h0)
  have hTT : T ≤ T₁ := by rw [hT₁, abs_of_nonneg hT]; linarith
  have hNormLeT : ∀ z ∈ closedBall (0 : ℂ) 1, ‖X z‖ ≤ T := hX.2.1
  have hbT : ∀ z ∈ closedBall (0 : ℂ) 1, ‖b z‖ ≤ T := hb.2.1
  have hXm : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ ‖X z‖ := fun z hz => by
    refine subringIdentity_57 (X z) (L z 0) ((norm_le_pi_norm (L z) 0).trans (hB.2.2.2.2.1 z hz)) ?_
    simpa [Pair.finrankEqLogHeight] using (hB.1 z hz).2 0 0
  have finsuppSingle_53 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      (s * z) • b z ∈ closedBall (0 : Space C.R) ρ' := by
    intro s hs z hz
    rw [mem_closedBall_zero_iff, norm_smul, norm_mul]
    have hs' : ‖s‖ ≤ 2 * r := by simpa using hs
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    calc ‖s‖ * ‖z‖ * ‖b z‖ ≤ 2 * r * 1 * T₁ := by
          gcongr
          exact (hbT z hz).trans hTT
      _ = ρ' := by rw [mul_one, realInProof_70]
  have hbig : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      (s * z) • b z ∈ closedBall (0 : Space C.R) ρ := fun s hs z hz =>
    closedBall_subset_closedBall hMinLeLeftIdentity (finsuppSingle_53 s hs z hz)
  have hptImpl : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ E (X z, (s * z) • b z) ∧ ‖E (X z, (s * z) • b z)‖ ≤ M₀ ∧
        ‖fderiv ℂ E (X z, (s * z) • b z)‖ ≤ M₁ ∧ E (X z, (s * z) • b z) ≠ 0 := by
    intro s hs z hz
    have hEqInProof_43 := hE (X z) (hNormLeT z hz)
    obtain ⟨h1, h2⟩ := hM (X z) (hNormLeT z hz) _ (hbig s hs z hz)
    refine ⟨(hEqInProof_43.2.2 _ (hbig s hs z hz)).1, h1, h2, fun hzeroImpl => ?_⟩
    have algebraMapInProof_147 := normBoundInProof_261 (Φ := E) (y := X z) (ρ := ρ) (M := M₁)
      (fun c' hc' => ⟨(hEqInProof_43.2.2 c' hc').1.differentiableAt, (hM (X z) (hNormLeT z hz) c' hc').2⟩) (hbig s hs z hz)
    rw [hzeroImpl, hEqInProof_43.1, zero_sub, norm_neg] at algebraMapInProof_147
    have hcnImpl : ‖(s * z) • b z‖ ≤ m / (2 * (M₁ + 1)) :=
      (mem_closedBall_zero_iff.1 (finsuppSingle_53 s hs z hz)).trans primesInProof_24
    have h3 : M₁ * ‖(s * z) • b z‖ ≤ M₁ * (m / (2 * (M₁ + 1))) := mul_le_mul_of_nonneg_left hcnImpl hM₁
    have h4 : M₁ * (m / (2 * (M₁ + 1))) < m := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [hXm z hz]
  have hMap_2 : ∀ s ∈ closedBall (0 : ℂ) (2 * r), ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => E (X p.2, (p.1 * p.2) • b p.2)) (s, z) := by
    intro s hs z hz
    have hX2 : AnalyticAt ℂ (fun p : ℂ × ℂ => X p.2) (s, z) := (hX.1 z hz).comp analyticAt_snd
    have hb2 : AnalyticAt ℂ (fun p : ℂ × ℂ => b p.2) (s, z) := (hb.1 z hz).comp analyticAt_snd
    have hm2Impl : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1 * p.2) (s, z) := analyticAt_fst.mul analyticAt_snd
    exact AnalyticAt.comp (g := E) (f := fun p : ℂ × ℂ => (X p.2, (p.1 * p.2) • b p.2)) (hptImpl s hs z hz).1
      (hX2.prod (hm2Impl.smul hb2))
  obtain ⟨W, R, hWa, hsizeInProof_2, hR⟩ := IsOpenAnalyticAtMemThickeningIffTheory.analyticOnNhdLeDeriv
    (F := fun s z => E (X z, (s * z) • b z)) hr hMap_2
    (fun s hs z hz => (hptImpl s (closedBall_subset_closedBall (by linarith) hs) z hz).2.1)
  have hF0 : ∀ z ∈ closedBall (0 : ℂ) 1, E (X z, ((0 : ℂ) * z) • b z) = X z := fun z hz => by
    rw [zero_mul, zero_smul]; exact (hE (X z) (hNormLeT z hz)).1
  have hF1Impl : ∀ z ∈ closedBall (0 : ℂ) 1,
      deriv (fun s : ℂ => E (X z, (s * z) • b z)) 0 = z • sumEqRange C.field (X z) (b z) := fun z hz =>
    derivIdentity_15 C.field z ((hE (X z) (hNormLeT z hz)).2.2 0 (mem_closedBall_self hρ.le)).1.differentiableAt
      (hE (X z) (hNormLeT z hz)).2.1
  have hderImpl : ∀ z ∈ ball (0 : ℂ) 1, ∀ s ∈ closedBall (0 : ℂ) r,
      ‖deriv (fun w => E (X w, (s * w) • b w)) z‖ ≤ K * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by
    intro z hz s hs
    have hz' := ball_subset_closedBall hz
    have hs2Impl : s ∈ closedBall (0 : ℂ) (2 * r) := closedBall_subset_closedBall (by linarith) hs
    have hcd : HasDerivAt (fun w => (s * w) • b w) ((s * z) • deriv b z + (s * 1) • b z) z :=
      ((hasDerivAt_id' z).const_mul s).smul (hb.1 z hz').differentiableAt.hasDerivAt
    have h := derivLeFderiv_3 (Φ := E) (X := X) (c := fun w => (s * w) • b w)
      (hX.1 z hz').differentiableAt hcd.differentiableAt (hptImpl s hs2Impl z hz').1.differentiableAt
    rw [hcd.deriv] at h
    have hs' : ‖s‖ ≤ r := by simpa using hs
    have hz1Impl : ‖z‖ ≤ 1 := by simpa using hz'
    have hnc : ‖(s * z) • deriv b z + (s * 1) • b z‖ ≤ r * ‖deriv b z‖ + r * T := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, norm_mul]
        calc ‖s‖ * ‖z‖ * ‖deriv b z‖ ≤ r * 1 * ‖deriv b z‖ := by gcongr
          _ = r * ‖deriv b z‖ := by ring
      · rw [norm_smul, mul_one]
        exact mul_le_mul hs' (hbT z hz') (norm_nonneg _) hr.le
    have hx := norm_nonneg (deriv X z)
    have hy := norm_nonneg (deriv b z)
    have coefficientNormInProof : 1 ≤ T₁ := by rw [hT₁]; linarith [abs_nonneg T]
    have key : ‖deriv X z‖ + (r * ‖deriv b z‖ + r * T) ≤ (1 + r * T₁) * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by
      linarith [mul_nonneg (mul_nonneg hr.le hLtOfLtOfLeIdentity_9.le) hx, mul_nonneg (mul_nonneg hr.le (sub_nonneg.2 coefficientNormInProof)) hy,
        mul_nonneg hr.le (sub_nonneg.2 hTT)]
    refine h.trans ?_
    calc ‖fderiv ℂ E (X z, (s * z) • b z)‖ * (‖deriv X z‖ + ‖(s * z) • deriv b z + (s * 1) • b z‖)
        ≤ M₁ * (‖deriv X z‖ + (r * ‖deriv b z‖ + r * T)) := by
          gcongr
          exact (hptImpl s hs2Impl z hz').2.2.1
      _ ≤ M₁ * ((1 + r * T₁) * (‖deriv X z‖ + ‖deriv b z‖ + 1)) := mul_le_mul_of_nonneg_left key hM₁
      _ = K * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by rw [derivInProof_4]; ring
  have hPolynomialEqZero_2 : ∀ z ∈ closedBall (0 : ℂ) 1, AnalyticAt ℂ (fun w => sumEqRange C.field (X w) (b w)) z :=
    fun z hz => analyticAtGt_51 C.field (hX.1 z hz) (hb.1 z hz)
  have hG : ∀ z ∈ closedBall (0 : ℂ) 1, ‖sumEqRange C.field (X z) (b z)‖ ≤ M₁ * T := fun z hz => by
    rw [← (hE (X z) (hNormLeT z hz)).2.1 (b z)]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    · exact (hM (X z) (hNormLeT z hz) 0 (mem_closedBall_self hρ.le)).2
    · rw [Prod.norm_def]
      exact max_le (by rw [norm_zero]; exact hT) (hbT z hz)
  have hDerivBound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (fun w : ℂ => w • sumEqRange C.field (X w) (b w)) z‖ ≤
      (M₁ * T₁ + hDerivInProof_16) * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have differentiableAtInProof_33 := (hPolynomialEqZero_2 z hz').differentiableAt.hasDerivAt
    have hV : HasDerivAt (fun w : ℂ => w • sumEqRange C.field (X w) (b w))
        (z • deriv (fun w => sumEqRange C.field (X w) (b w)) z + (1 : ℂ) • sumEqRange C.field (X z) (b z)) z :=
      (hasDerivAt_id' z).smul differentiableAtInProof_33
    rw [hV.deriv]
    have hG' : ‖deriv (fun w => sumEqRange C.field (X w) (b w)) z‖ ≤ hDerivInProof_16 * (‖deriv X z‖ + ‖deriv b z‖) :=
      (derivLeFderiv_3 (Φ := fun p : Space N × Space C.R => sumEqRange C.field p.1 p.2) (X := X) (c := b)
        (hX.1 z hz').differentiableAt (hb.1 z hz').differentiableAt
        (analyticAtGt_51 C.field analyticAt_fst analyticAt_snd).differentiableAt).trans
        (mul_le_mul_of_nonneg_right (hΦ (X z) (hNormLeT z hz') (b z)
          (mem_closedBall_zero_iff.2 (hbT z hz'))).2 (by positivity))
    have hz1Impl : ‖z‖ ≤ 1 := by simpa using hz'
    have hx := norm_nonneg (deriv X z)
    have hy := norm_nonneg (deriv b z)
    have hn := norm_nonneg (deriv (fun w => sumEqRange C.field (X w) (b w)) z)
    calc ‖z • deriv (fun w => sumEqRange C.field (X w) (b w)) z + (1 : ℂ) • sumEqRange C.field (X z) (b z)‖
        ≤ ‖z‖ * ‖deriv (fun w => sumEqRange C.field (X w) (b w)) z‖ + ‖sumEqRange C.field (X z) (b z)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, one_smul]
      _ ≤ 1 * (hDerivInProof_16 * (‖deriv X z‖ + ‖deriv b z‖)) + M₁ * T := by
          gcongr
          exact hG z hz'
      _ ≤ (M₁ * T₁ + hDerivInProof_16) * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by
          linarith [mul_nonneg hp1 (add_nonneg hx hy), mul_le_mul_of_nonneg_left hTT hM₁]
  refine ⟨⟨fun z hz => (show AnalyticAt ℂ (fun w : ℂ => w) z from analyticAt_id).smul (hPolynomialEqZero_2 z hz), fun z hz => ?_, ?_⟩,
    fun s z => E (X z, (s * z) • b z), ⟨fun t ht z hz => ⟨hMap_2 t ?_ z hz, ?_⟩, W, R, ⟨hWa, fun z hz => ?_, ?_⟩,
      fun t ht => ?_⟩, fun t ht z hz hinImpl => ?_⟩

  · have hz1Impl : ‖z‖ ≤ 1 := by simpa using hz
    rw [norm_smul]
    calc ‖z‖ * ‖sumEqRange C.field   (X z) (b z)‖ ≤ 1 * (M₁ * T₁) := by
          gcongr
          exact (hG z hz).trans   (mul_le_mul_of_nonneg_left hTT hM₁)
      _ ≤ T' := by rw [one_mul,   hT']; linarith
  · have h := ballLeVolume hX hb hDerivBound
    have : 3 * (M₁ * T₁ + hDerivInProof_16) ^ 2 * (2 * T + volume.real (ball (0 : ℂ) 1)) ≤
        3 * (M₁ * T₁ + hDerivInProof_16) ^ 2 * D := by
      rw [hD]; gcongr
    rw [hT']; linarith
  · exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)
  · have hs2Impl : t ∈ closedBall (0 : ℂ) (2 * r) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)
    exact (Set.mem_insert_iff.1 (((hE (X z) (hNormLeT z hz)).2.2 _ (hbig t hs2Impl z hz)).2.1 (hB.1 z hz).1)).resolve_left
      (hptImpl t hs2Impl z hz).2.2.2
  · exact (hsizeInProof_2 z hz).trans (by rw [hT']; linarith)
  · have h := ballLeVolume (f := W) (a := 4 * K / r ^ 2) hX hb fun z hz => by
      have := ((hR 0 (mem_ball_self hr)).2.2 z hz _ (hderImpl z hz)).1
      calc ‖deriv W z‖ ≤ 4 * (K * (‖deriv X z‖ + ‖deriv b z‖ + 1)) / r ^ 2 := this
        _ = 4 * K / r ^ 2 * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by ring
    have : 3 * (4 * K / r ^ 2) ^ 2 * (2 * T + volume.real (ball (0 : ℂ) 1)) ≤ 3 * (4 * K / r ^ 2) ^ 2 * D := by
      rw [hD]; gcongr
    rw [hT']; linarith
  · obtain ⟨hRLeA, toExtInProof_20, hInsertNotMem⟩ := hR t ht
    refine ⟨⟨hRLeA, fun z hz => (toExtInProof_20 z hz).1.trans (by rw [hT']; linarith), ?_⟩, fun z hz => ?_, ?_, ?_⟩
    · have h := ballLeVolume (f := R t) (a := 8 * K / r ^ 3) hX hb fun z hz => by
        have := (hInsertNotMem z hz _ (hderImpl z hz)).2
        calc ‖deriv (R t) z‖ ≤ 8 * (K * (‖deriv X z‖ + ‖deriv b z‖ + 1)) / r ^ 3 := this
          _ = 8 * K / r ^ 3 * (‖deriv X z‖ + ‖deriv b z‖ + 1) := by ring
      have : 3 * (8 * K / r ^ 3) ^ 2 * (2 * T + volume.real (ball (0 : ℂ) 1)) ≤
          3 * (8 * K / r ^ 3) ^ 2 * D := by
        rw [hD]; gcongr
      rw [hT']; linarith
    · have := (toExtInProof_20 z hz).2
      beta_reduce at this
      rw [hF0 z hz, hF1Impl z hz] at this
      exact this
    · show E (X 0, (t * 0) • b 0) = X 0
      rw [mul_zero, zero_smul]
      exact (hE (X 0) (hNormLeT 0 h0)).1
    · exact derivIdentity_23 C.field t (hX.1 0 h0) (hb.1 0 h0)
        (Filter.mem_of_superset (closedBall_mem_nhds (0 : ℂ) one_pos) fun z hz => (hE (X z) (hNormLeT z hz)).1)
        ((hE (X 0) (hNormLeT 0 h0)).2.2 0 (mem_closedBall_self hρ.le)).1.differentiableAt (hE (X 0) (hNormLeT 0 h0)).2.1
  · have hs2Impl : t ∈ closedBall (0 : ℂ) (2 * r) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall ht)
    exact (Set.mem_insert_iff.1 (((hE (X z) (hNormLeT z hz)).2.2 _ (hbig t hs2Impl z hz)).2.2 hinImpl)).resolve_left
      (hptImpl t hs2Impl z hz).2.2.2

end Arithmetic.Hyperbolic.Log
