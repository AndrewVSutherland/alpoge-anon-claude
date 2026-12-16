import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.UpperSemicontinuousAtUpperTheory
open Arithmetic.Hyperbolic
variable {n : ℕ} (Z : UniformlyEncardCondition n) {Ω : Set (Space (n + 1))} {root : Space (n + 1) → ℂ}

private theorem continuousTail : Continuous fun q : Space (n + 1) => Fin.tail q :=
  continuous_pi fun i => continuous_apply i.succ

theorem rootEqTail (hS : PolynomialMvPolynomialCondition) (mvPowerSeriesPderiv : IsOpen Ω) (oneLeExpExp : DifferentiableOn ℂ root Ω)
    (hpts : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.pts) {U : Set (Space n)} {t : Space n → ℂ} (ht : Z.IsOpenDifferentiableOnCondition U t)
    {q : Space (n + 1)} (hq : q ∈ Ω) (hLogLeU : Fin.tail q ∈ U) (hqt : root q = t (Fin.tail q)) :
    ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') := by
  have hp : (Fin.tail q, root q) ∈ Z.pts := hpts q hq
  have h2 := (hS n 0 0 Z Fin.elim0).2.1 _ hp U t ht hLogLeU hqt.symm
  have hcont : ContinuousAt (fun q' : Space (n + 1) => (Fin.tail q', root q')) q :=
    continuousTail.continuousAt.prodMk (oneLeExpExp.continuousOn.continuousAt (mvPowerSeriesPderiv.mem_nhds hq))
  have hT : Tendsto (fun q' : Space (n + 1) => (Fin.tail q', root q')) (𝓝 q) (𝓝[Z.pts] (Fin.tail q, root q)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, Filter.eventually_of_mem (mvPowerSeriesPderiv.mem_nhds hq) fun q' hq' => hpts q' hq'⟩
  filter_upwards [hT.eventually h2] with q' h using h.symm

theorem existsMemBallSelfMvPolynomial (hS : PolynomialMvPolynomialCondition) {p : Space n × ℂ} (hp : p ∈ Z.pts) :
    ∃ U t, Z.IsOpenDifferentiableOnCondition U t ∧ p.1 ∈ U ∧ t p.1 = p.2 := by
  obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
  obtain ⟨-, -, t, ht, htp, -⟩ := ha p hp
  refine ⟨_, t, ht, mem_ball_self ?_, htp⟩
  have hd : 0 < ‖MvPolynomial.eval p.1 Z.metricStrictBound‖ := norm_pos_iff.mpr hp.2
  have hn : 0 ≤ detIdentity p.1 := Finset.sum_nonneg fun i _ => by positivity
  unfold UniformlyEncardCondition.completionIdentity
  exact pow_pos (div_pos hd (pow_pos (by linarith) _)) _

private theorem tailIdentity_5 (hS : PolynomialMvPolynomialCondition) (mvPowerSeriesPderiv : IsOpen Ω) (oneLeExpExp : DifferentiableOn ℂ root Ω)
    (hpts : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.pts) (w : Space n × ℂ → ℝ) {q : Space (n + 1)} (hq : q ∈ Ω) :
    ∃ U t, Z.IsOpenDifferentiableOnCondition U t ∧ Fin.tail q ∈ U ∧
      ∀ᶠ q' in 𝓝 q, w (Fin.tail q', root q') = w (Fin.tail q', t (Fin.tail q')) := by
  obtain ⟨U, t, ht, hU, cardLeOfAddLeRight⟩ := existsMemBallSelfMvPolynomial Z hS (hpts q hq)
  refine ⟨U, t, ht, hU, ?_⟩
  filter_upwards [rootEqTail Z hS mvPowerSeriesPderiv oneLeExpExp hpts ht hq hU cardLeOfAddLeRight.symm] with q' h
  rw [h]

private def aevalNeIdeal (q v : Space (n + 1)) : Space 1 → Space (n + 1) :=
  fun s => q + (ContinuousLinearMap.smulRight (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) s

private theorem addIdentity_715 (q v : Space (n + 1)) (s : Space 1) : aevalNeIdeal q v s = q + s 0 • v := rfl

theorem tailGt_5 (hS : PolynomialMvPolynomialCondition) (hL : SpaceContDiffAtCondition) (hP : SpaceIsOpenCondition_4) (mvPowerSeriesPderiv : IsOpen Ω)
    (oneLeExpExp : DifferentiableOn ℂ root Ω) (hpts : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.pts) {w : Space n × ℂ → ℝ}
    (hw : Z.ExpConditionCondition w) : ExpConditionClosedBallCondition Ω fun q => w (Fin.tail q, root q) := by
  set W : Space (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with hWdef
  have finrankInProof_23 : ExpCondition Ω W := by
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · obtain ⟨U, t, ht, hU, heq⟩ := tailIdentity_5 Z hS mvPowerSeriesPderiv oneLeExpExp hpts w hq
      have hf : UpperSemicontinuousAt (fun ξ => w (ξ, t ξ)) (Fin.tail q) :=
        fun y hy => by
          have h0 := (hw U t ht).1.1 _ hU y hy
          rwa [nhdsWithin_eq_nhds.mpr (ht.1.mem_nhds hU)] at h0
      have hc : UpperSemicontinuousAt ((fun ξ => w (ξ, t ξ)) ∘ fun q : Space (n + 1) => Fin.tail q) q :=
        hf.comp continuousTail.continuousAt
      refine UpperSemicontinuousAt.upperSemicontinuousWithinAt _ ?_
      intro y hy
      have hy' : (fun ξ => w (ξ, t ξ)) (Fin.tail q) < y := by
        have h0 := heq.self_of_nhds
        change w (Fin.tail q, root q) < y at hy
        rw [h0] at hy; exact hy
      filter_upwards [hc y hy', heq] with q' h1 h2
      simp only [Function.comp_apply] at h1
      change w (Fin.tail q', root q') < y
      rw [h2]; exact h1
    · obtain ⟨U, t, ht, hU, heq⟩ := tailIdentity_5 Z hS mvPowerSeriesPderiv oneLeExpExp hpts w hq
      obtain ⟨b, hb⟩ := (hw U t ht).1.2 _ hU
      refine ⟨b, ?_⟩
      filter_upwards [continuousTail.continuousAt.eventually hb, heq] with q' h1 h2
      rw [hWdef]; dsimp only; rw [h2]; exact h1
  refine (hP (n + 1) Ω W mvPowerSeriesPderiv finrankInProof_23).mp ?_
  intro q hq ψ hψ hmax v
  obtain ⟨U, t, ht, hU, heq⟩ := tailIdentity_5 Z hS mvPowerSeriesPderiv oneLeExpExp hpts w hq
  set f : Space n → ℝ := fun ξ => w (ξ, t ξ) with hfdefImpl
  have hTailInProof_5 : ExpConditionClosedBallCondition U f := (hP n U f ht.1 (hw U t ht).1).mp (hw U t ht).2
  set ℓ : Space 1 → Space n := fun s => Fin.tail q + s 0 • Fin.tail v with hℓ
  have hContinuousEqContinuousConst : Continuous ℓ := continuous_const.add ((continuous_apply 0).smul continuous_const)
  obtain ⟨ε, hε, hεU⟩ : ∃ ε > 0, ball (0 : Space 1) ε ⊆ ℓ ⁻¹' U :=
    Metric.isOpen_iff.mp (ht.1.preimage hContinuousEqContinuousConst) 0 (by simpa [hℓ] using hU)
  set Ω₁ : Set (Space 1) := ball 0 ε
  set u : Space 1 → ℝ := f ∘ ℓ with hudef
  have hTailIdentity_2 : ∀ s, Fin.tail (aevalNeIdeal q v s) = ℓ s := fun s => rfl
  have hAddEqTail : ∀ (y₁ v₁ : Space 1) (ζ : ℂ), ℓ (y₁ + ζ • v₁) = ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) := by
    intro y₁ v₁ ζ; ext i; simp only [hℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huw : ExpCondition Ω₁ u := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · have h1 : UpperSemicontinuousWithinAt f U (ℓ s) := hTailInProof_5.1.1 _ (hεU hs)
      intro y hy
      have := (h1 y hy)
      exact (hContinuousEqContinuousConst.continuousWithinAt.tendsto_nhdsWithin (fun s' hs' => hεU hs')).eventually this
    · obtain ⟨b, hb⟩ := hTailInProof_5.1.2 _ (hεU hs)
      exact ⟨b, hContinuousEqContinuousConst.continuousAt.eventually hb⟩
  have hByIdentity_859 : ExpConditionClosedBallCondition Ω₁ u := by
    refine ⟨huw, fun y₁ v₁ hdisc => ?_⟩
    have hinImpl : ∀ ζ ∈ closedBall (0 : ℂ) 1, ℓ y₁ + ζ • (v₁ 0 • Fin.tail v) ∈ U := by
      intro ζ hζ; rw [← hAddEqTail]; exact hεU (hdisc ζ hζ)
    have := hTailInProof_5.2 (ℓ y₁) (v₁ 0 • Fin.tail v) hinImpl
    simpa only [hudef, Function.comp_apply, hAddEqTail] using this
  have hBallIdentity_12 : ContDiffIsLocalMaxCondition Ω₁ u := (hP 1 Ω₁ u isOpen_ball huw).mpr hByIdentity_859
  have hLc : Continuous (aevalNeIdeal q v) := by
    unfold aevalNeIdeal; fun_prop
  have hL0Impl : aevalNeIdeal q v 0 = q := by simp [addIdentity_715]
  have hAlgebraMapIdentity_25 : ContDiff ℝ ∞ (ψ ∘ aevalNeIdeal q v) := by
    refine hψ.comp ?_
    unfold aevalNeIdeal
    exact contDiff_const.add (ContinuousLinearMap.contDiff ((ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v).restrictScalars ℝ))
  have hMaxOrderEqIdentity : IsLocalMax (u - ψ ∘ aevalNeIdeal q v) 0 := by
    have h1 : ∀ᶠ s in 𝓝 (0 : Space 1), (W - ψ) (aevalNeIdeal q v s) ≤ (W - ψ) q := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, hL0Impl] at this
      exact this.eventually hmax
    have h2 : ∀ᶠ s in 𝓝 (0 : Space 1), W (aevalNeIdeal q v s) = u s := by
      have := hLc.continuousAt (x := 0)
      rw [ContinuousAt, hL0Impl] at this
      filter_upwards [this.eventually heq] with s hs
      exact hs
    have hq0Impl : W q = u 0 := by
      have := heq.self_of_nhds
      simp only [hudef, Function.comp_apply, hℓ, Pi.zero_apply, zero_smul, add_zero]
      exact this
    filter_upwards [h1, h2] with s hs1 hs2Impl
    simp only [Pi.sub_apply, Function.comp_apply] at hs1 ⊢
    rw [← hs2Impl, ← hq0Impl, hL0Impl]; exact hs1
  have key := hBallIdentity_12 0 (mem_ball_self hε) (ψ ∘ aevalNeIdeal q v) hAlgebraMapIdentity_25 hMaxOrderEqIdentity (Pi.single 0 1)
  have hchain := hL.2.1 (Space 1) (Space (n + 1)) ψ (aevalNeIdeal q v) 0 (Pi.single 0 1)
    ((hψ.contDiffAt).of_le (by simp)) (by
      unfold aevalNeIdeal
      exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _))
  have hd : fderiv ℂ (aevalNeIdeal q v) 0 (Pi.single 0 1) = v := by
    have : HasFDerivAt (aevalNeIdeal q v) (ContinuousLinearMap.smulRight
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) v) 0 := by
      unfold aevalNeIdeal
      exact (ContinuousLinearMap.hasFDerivAt _).const_add q
    rw [this.fderiv]; simp
  rw [hchain, hL0Impl, hd] at key
  exact key

end Arithmetic.Hyperbolic.UpperSemicontinuousAtUpperTheory
