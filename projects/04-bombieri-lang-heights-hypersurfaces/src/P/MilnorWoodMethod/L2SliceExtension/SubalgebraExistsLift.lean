import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

theorem hyperbolicNonneg_2 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ Hyperbolic.detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem subalgebraExistsLift : SchemeSmoothCurveCondition := by
  classical
  intro evalEqPow subInProof_19 arithmeticCondition_32 density placeDistinct arithmeticCondition_59 arithmeticConditionDensity
  obtain ⟨c0, hc0⟩ := arithmeticConditionDensity
  intro n
  refine ⟨c0, ?_⟩
  intro X _ U a ι _ g c m hU hΔ hg hc hm f hf
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨C, hgood, hp, hbase, t2SpaceInProof_4, hENNRealGt⟩ := placeDistinct (n + 1) X U hU
  have aevalEqZero_7 := evalEqPow.germ (n + 1) U.Ω C hgood
  have hdom : ∀ x : U.Ω, x ∈ C.mvPolynomialEqAdjoin := by
    intro x
    show C.p x ∈ C.base
    rw [hbase, hp]
    exact hU.2.1 x x.2
  have hcont : ∀ h : U.Ω → ℂ, C.OpensDifferentiableAtToMulData h → Continuous h := by
    intro h hh
    have h1 := (aevalEqZero_7.smooth ℂ h (aevalEqZero_7.differentiableAtGtTop h hh).1).1
    have h2 : C.mvPolynomialEqAdjoin = Set.univ := Set.eq_univ_of_forall hdom
    rw [h2] at h1
    exact continuousOn_univ.1 h1
  have hq0Impl : ∀ x : X, 0 ≤ sNeMass g x := fun x => hyperbolicNonneg_2 _
  have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let φ : ℕ → U.Ω → ℝ := fun k x =>
    c * Real.log (((k : ℝ) + 1)⁻¹ + sNeMass g (x : X)) + ((m : ℝ) - 1) * C.α x
  set M : NNReal := ((U.slice a).eNNRealLeMetric fun x => ‖f x‖ₑ ^ 2 * (U.slice a).charpolyIdentity g c m x).toNNReal
    with hM
  have cexpInProof_23 : ∀ k, C.SubmoduleAnalyticOnNhdAnalyticAtIs (φ k) := by
    intro k
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have main : ∀ x ∈ C.mvPolynomialEqAdjoin, ∃ ψ : Hyperbolic.Space (n + 1) → ℝ,
        (φ k ∘ C.sec x =ᶠ[nhds (C.p x)] ψ) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ (C.p x) ∧ ∀ v, 0 ≤ Hyperbolic.fderivInProof ψ (C.p x) v := by
      intro x hx
      let G : Hyperbolic.Space (n + 1) → ι → ℂ := fun z i => g i (C.sec x z : X)
      have hG : ∀ i, AnalyticAt ℂ (fun z => G z i) (C.p x) := fun i =>
        (aevalEqZero_7.differentiableAtGtTop (fun y : U.Ω => g i y) ((t2SpaceInProof_4 (g i)).1 (hg i))).2.1 x hx
      have L1 := (arithmeticCondition_32 (n + 1) (C.p x) _ hδ).1 ι G hG
      have L2 := (arithmeticCondition_32 (n + 1) (C.p x) 1 one_pos).1 (Fin (n + 1)) (fun z => z)
        (fun i =>
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt _)
      refine ⟨fun z => c * Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic.detIdentity (G z)) +
          ((m : ℝ) - 1) * Real.log (1 + Hyperbolic.detIdentity (fun i => z i)), ?_, ?_, ?_⟩
      · filter_upwards [aevalEqZero_7.hSecIdentity x hx] with ξ hξ
        simp only [Function.comp_apply, φ, MvPolynomialSubmoduleSubgroupData.α, hξ.2.1]
        try rfl
      · exact (contDiffAt_const.mul L1.1).add (contDiffAt_const.mul L2.1)
      · intro v
        have h1 : ContDiffAt ℝ 2
            (fun z => Real.log (((k : ℝ) + 1)⁻¹ + Hyperbolic.detIdentity (G z))) (C.p x) :=
          L1.1.of_le (by simp)
        have h2 : ContDiffAt ℝ 2 (fun z : Hyperbolic.Space (n + 1) =>
            Real.log (1 + Hyperbolic.detIdentity (fun i => z i))) (C.p x) :=
          L2.1.of_le (by simp)
        have e1 := (evalEqPow.second.spaceContDiffAt (n + 1) _ _ c (C.p x) v h1 h1).2.2.1
        have e2 := (evalEqPow.second.spaceContDiffAt (n + 1) _ _ ((m : ℝ) - 1) (C.p x) v h2 h2).2.2.1
        have e3Impl := (evalEqPow.second.spaceContDiffAt (n + 1) _ _ 0 (C.p x) v
          ((contDiffAt_const (c := c)).mul h1)
          ((contDiffAt_const (c := (m : ℝ) - 1)).mul h2)).1
        beta_reduce at e1 e2 e3Impl
        rw [e3Impl, e1, e2]
        exact add_nonneg (mul_nonneg hc (L1.2 v)) (mul_nonneg hm1 (L2.2 v))
    refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
    · obtain ⟨ψ, he, hψ, -⟩ := main x hx
      exact hψ.congr_of_eventuallyEq he
    · obtain ⟨ψ, he, -, hl⟩ := main x hx
      show 0 ≤ Hyperbolic.fderivInProof (φ k ∘ C.sec x) (C.p x) v
      rw [(evalEqPow.second.spaceInProof_2 (n + 1) _ _ (C.p x) v).2 he]
      exact hl v
  have hanti : Antitone φ := by
    intro k l existsDenCast x
    simp only [φ]
    have := hq0Impl (x : X)
    gcongr
  have hsh : C.DifferentiableOnSupIdentityCondition a fun x => f x := (arithmeticCondition_59 n X U C a hp).1 f hf.1
  have hsmImpl : ∀ k, C.supIdentity_6 a (wt (fun x => f x) (φ k + C.α)) ≤ M := by
    intro k
    refine le_trans ((arithmeticCondition_59 n X U C a hp).2 _ (fun x => ‖f x‖ₑ ^ 2 * (U.slice a).charpolyIdentity g c m x)
      fun x => ?_) (le_of_eq (ENNReal.coe_toNNReal (ne_of_lt hf.2.2)).symm)
    have ht : (0 : ℝ) < 1 + Hyperbolic.detIdentity (C.p x) := by
      have := hyperbolicNonneg_2 (C.p x); linarith
    have hd := density (f x) (sNeMass g (x : X)) c (1 + Hyperbolic.detIdentity (C.p x)) m (hq0Impl x) hc ht
    calc wt (fun y : U.Ω => f y) (φ k + C.α) x
        = ENNReal.ofReal (‖f x‖ ^ 2 * Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + sNeMass g (x : X)) +
            m * Real.log (1 + Hyperbolic.detIdentity (C.p x))))) := by
          simp only [wt, φ, Pi.add_apply, MvPolynomialSubmoduleSubgroupData.α]
          congr 3
          ring_nf
      _ ≤ _ := le_iSup (fun k : ℕ => ENNReal.ofReal (‖f x‖ ^ 2 *
            Real.exp (-(c * Real.log (((k : ℝ) + 1)⁻¹ + sNeMass g (x : X)) +
              m * Real.log (1 + Hyperbolic.detIdentity (C.p x)))))) k
      _ = _ := hd
      _ ≤ _ := by
          simp only [SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity, SpaceMvPolynomialIsCoveringMapOnData.slice]
          rw [← hp x]
          have h1 := (subInProof_19 n a).1 (C.p x)
          have h2 := hyperbolicNonneg_2 (Fin.tail (C.p x) : Hyperbolic.Space n)
          have h3 : Hyperbolic.detIdentity (Fin.tail (C.p x) : Hyperbolic.Space n) ≤
              Hyperbolic.detIdentity (C.p x) := by
            rw [h1.2.2.2]; nlinarith [norm_nonneg (C.p x 0)]
          gcongr
  obtain ⟨F', hDensity, hExistsMeasurableLeLintegralEq, hCone_19⟩ :=
    hc0 n U.Ω C a U.Δ φ (fun x => f x) M hgood hbase cexpInProof_23 hanti hsh hsmImpl
  let F : X → ℂ := fun x => if h : x ∈ U.Ω then F' ⟨x, h⟩ else 0
  have hstalk : (fun x : U.Ω => F x) = F' := by
    funext x
    simp [F, x.2]
  have hBoundedDegreeEqBy := hcont F' hDensity
  have hgcImpl : ∀ i, Continuous fun x : U.Ω => g i x := fun i => hcont _ ((t2SpaceInProof_4 (g i)).1 (hg i))
  have hqc : Continuous fun x : U.Ω => sNeMass g (x : X) := by
    simp only [sNeMass, Hyperbolic.detIdentity]
    exact continuous_finsetSum _ fun i _ => ((hgcImpl i).norm.pow 2)
  have hpc : Continuous fun x : U.Ω => U.p x := by
    have : (fun x : U.Ω => U.p x) = C.p := funext fun x => (hp x).symm
    rw [this]
    exact hgood.cont
  have key : ∀ x : U.Ω, ⨆ k, wt F' (φ k + 2 • C.α) x = ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x := by
    intro x
    have ht : (0 : ℝ) < 1 + Hyperbolic.detIdentity (C.p x) := by
      have := hyperbolicNonneg_2 (C.p x); linarith
    have hd := density (F' x) (sNeMass g (x : X)) c (1 + Hyperbolic.detIdentity (C.p x)) (m + 1) (hq0Impl x) hc ht
    have hHasSumEqHasSumSubtypeIffOfSupport : F x = F' x := congrFun hstalk x
    rw [hHasSumEqHasSumSubtypeIffOfSupport]
    simp only [SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity]
    rw [← hp x, ← hd]
    have hexpImpl : ∀ k : ℕ, (φ k + 2 • C.α) x = c * Real.log (((k : ℝ) + 1)⁻¹ + sNeMass g (x : X)) +
        ((m + 1 : ℕ) : ℝ) * Real.log (1 + Hyperbolic.detIdentity (C.p x)) := by
      intro k
      simp only [φ, Pi.add_apply, Pi.smul_apply]
      simp only [MvPolynomialSubmoduleSubgroupData.α, nsmul_eq_mul]
      push_cast
      ring
    simp only [wt, hexpImpl]
  have hmeas : Measurable fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x := by
    rw [show (fun x : U.Ω => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x) =
      fun x : U.Ω => ‖F' x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x from
        funext fun x => by rw [← congrFun hstalk x]]
    simp only [SpaceMvPolynomialIsCoveringMapOnData.charpolyIdentity]
    have h1 : Measurable fun x : U.Ω => ENNReal.ofReal (sNeMass g (x : X)) ^ (-c) :=
      (ENNReal.continuous_rpow_const.comp (ENNReal.continuous_ofReal.comp hqc)).measurable
    have h2 : Measurable fun x : U.Ω =>
        ENNReal.ofReal ((1 + Hyperbolic.detIdentity (U.p x)) ^ (m + 1))⁻¹ := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.inv
      apply Continuous.measurable
      simp only [Hyperbolic.detIdentity]
      fun_prop
    exact (hBoundedDegreeEqBy.measurable.enorm.pow_const 2).mul (h1.mul h2)
  have hbound : U.eNNRealLeMetric (fun x => ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x) ≤
      c0 * ENNReal.ofReal (1 + Hyperbolic.detIdentity a) *
        (U.slice a).eNNRealLeMetric fun x => ‖f x‖ₑ ^ 2 * (U.slice a).charpolyIdentity g c m x := by
    rw [hENNRealGt _ hmeas, ← ENNReal.coe_toNNReal (ne_of_lt hf.2.2), ← hM]
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 * U.charpolyIdentity g c (m + 1) x ∂C.μ
        = ∫⁻ x, ⨆ k, wt F' (φ k + 2 • C.α) x ∂C.μ :=
          MeasureTheory.lintegral_congr fun x => (key x).symm
      _ ≤ _ := hCone_19
  refine ⟨F, ⟨(t2SpaceInProof_4 F).2 (by rw [hstalk]; exact hDensity), fun x hx => by simp [F, hx],
    lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top) hf.2.2)⟩,
    fun x hx => ?_, hbound⟩
  obtain ⟨icc_27, hx0⟩ := hx
  have := hExistsMeasurableLeLintegralEq ⟨x, icc_27⟩ (hdom _) (by
    rw [hp]
    simp only [normLeN]
    exact sub_eq_zero.mpr hx0)
  simp [F, icc_27]
  exact this

end Arithmetic.MilnorWood.L2Extension
