import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace hchainFderiv

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
open Hyperbolic (Space detIdentity fderivInProof)

def maxMin_6 (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.smoothTransition s

lemma hasDerivAtMaxMin (x : ℝ) : HasDerivAt maxMin_6 (Real.smoothTransition x) x :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma derivEqSmoothTransition : deriv maxMin_6 = Real.smoothTransition :=
  funext fun x => (hasDerivAtMaxMin x).deriv

lemma contDiffMaxMin : ContDiff ℝ ∞ maxMin_6 := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (hasDerivAtMaxMin x).differentiableAt, ?_⟩
  rw [derivEqSmoothTransition]
  exact Real.smoothTransition.contDiff

lemma maxMinEqZero_2 {x : ℝ} (hx : x ≤ 0) : maxMin_6 x = 0 := by
  unfold maxMin_6
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
  · simp
  intro s hs
  rw [Set.uIcc_of_ge hx] at hs
  exact Real.smoothTransition.zero_of_nonpos hs.2

lemma maxMinNonneg_2 (x : ℝ) : 0 ≤ maxMin_6 x := by
  rcases le_total x 0 with hx | hx
  · rw [maxMinEqZero_2 hx]
  · exact intervalIntegral.integral_nonneg hx fun s _ => Real.smoothTransition.nonneg s

lemma subLeMaxMin {x : ℝ} (hx : 1 ≤ x) : x - 1 ≤ maxMin_6 x := by
  unfold maxMin_6
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.intervalIntegrable _ _)]
  have h1 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.smoothTransition s :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => Real.smoothTransition.nonneg s
  have h2 := intervalIntegral.integral_mono_on hx
    (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (Real.smoothTransition.continuous.intervalIntegrable 1 x)
    (fun s hs => (Real.smoothTransition.one_of_one_le hs.1).ge)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

lemma logHeightLeLog : (2 : WithTop ℕ∞) ≤ ∞ := by simp

lemma contDiffGt (n : ℕ) : ContDiff ℝ ∞ (fun y : Space n => detIdentity y) := by
  unfold detIdentity
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

lemma valueNonneg_9 {n : ℕ} (v : Space n) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end hchainFderiv

theorem hchainFderiv : ArithmeticCondition_458 := by
  intro evalEqPow n B Q hB hQ hQLeB
  obtain ⟨isOpenInProof_33, ρ, hLogEqS, hPowEqPowLePowOfLeOne, continuousInProof_99⟩ := hB
  obtain ⟨-, -, hchain, hContDiffEqContDiffId⟩ := evalEqPow.fderivInProof
  have h2 := hchainFderiv.logHeightLeLog
  have hN := hchainFderiv.contDiffGt n
  have hrs := hLogEqS.add hN.contDiffOn
  have hrc : ContinuousOn (fun y => ρ y + Hyperbolic.detIdentity y) B := hrs.continuousOn
  obtain ⟨c, hc⟩ := hQ.bddAbove_image (hrc.mono hQLeB)
  have hBoundedDegreeIdentity_3 : ∀ y ∈ Q, ρ y + Hyperbolic.detIdentity y ≤ c := fun y hy => hc (Set.mem_image_of_mem _ hy)
  set G : Set (Hyperbolic.Space n) := B ∩ (fun y => ρ y + Hyperbolic.detIdentity y) ⁻¹' Set.Iio (c + 2)
    with hGdef
  have hK := continuousInProof_99 (c + 2)
  have depInProof_135 : {y ∈ B | ρ y ≤ c + 2} ⊆ B := fun y hy => hy.1
  have hIsCompactEqImageOfContinuousOn : IsClosed ({y ∈ B | ρ y ≤ c + 2} ∩
      (fun y => ρ y + Hyperbolic.detIdentity y) ⁻¹' Set.Iic (c + 2)) :=
    (hrc.mono depInProof_135).preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic
  have hK' := hK.of_isClosed_subset hIsCompactEqImageOfContinuousOn Set.inter_subset_left
  have hGK : G ⊆ {y ∈ B | ρ y ≤ c + 2} ∩ (fun y => ρ y + Hyperbolic.detIdentity y) ⁻¹' Set.Iic (c + 2) := by
    intro y hy
    have h0 := hchainFderiv.valueNonneg_9 y
    have h1 : ρ y + Hyperbolic.detIdentity y < c + 2 := hy.2
    exact ⟨⟨hy.1, by linarith⟩, Set.mem_Iic.2 h1.le⟩
  have hclG := closure_minimal hGK hIsCompactEqImageOfContinuousOn
  have hBallMembership_4 : ∀ y ∈ B, ∀ v,
      Hyperbolic.fderivInProof (fun z => hchainFderiv.maxMin_6 (ρ z + Hyperbolic.detIdentity z - c)) y v =
      Real.smoothTransition (ρ y + Hyperbolic.detIdentity y - c) *
        (Hyperbolic.fderivInProof ρ y v + Hyperbolic.detIdentity v) +
      deriv Real.smoothTransition (ρ y + Hyperbolic.detIdentity y - c) *
        ‖Hyperbolic.endInProof_2 (fun z => ((ρ z + Hyperbolic.detIdentity z - c : ℝ) : ℂ)) y v‖ ^ 2 := by
    intro y hy v
    have aevalInProof_88 : ContDiffAt ℝ 2 ρ y := (hLogEqS.contDiffAt (isOpenInProof_33.mem_nhds hy)).of_le h2
    have indepInProof_45 : ContDiffAt ℝ 2 (fun z : Hyperbolic.Space n => Hyperbolic.detIdentity z) y :=
      hN.contDiffAt.of_le h2
    have hryImpl : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic.detIdentity z) y := aevalInProof_88.add indepInProof_45
    have e1 := evalEqPow.second.spaceContDiffAt n (fun z => ρ z + Hyperbolic.detIdentity z) (fun _ => c) c y v hryImpl
      contDiffAt_const
    have e2 := evalEqPow.second.spaceContDiffAt n ρ Hyperbolic.detIdentity c y v aevalInProof_88 indepInProof_45
    have e3Impl : Hyperbolic.fderivInProof (fun z => ρ z + Hyperbolic.detIdentity z - c) y v =
        Hyperbolic.fderivInProof ρ y v + Hyperbolic.detIdentity v := by
      have := e1.2.1
      rw [e1.2.2.2.1, e2.1, (hContDiffEqContDiffId n y v).1] at this
      calc Hyperbolic.fderivInProof (fun z => ρ z + Hyperbolic.detIdentity z - c) y v = _ := this
        _ = _ := by ring
    have hfy : ContDiffAt ℝ 2 (fun z => ρ z + Hyperbolic.detIdentity z - c) y := hryImpl.sub contDiffAt_const
    have e4 := hchain (Hyperbolic.Space n) hchainFderiv.maxMin_6 (fun z => ρ z + Hyperbolic.detIdentity z - c) y v
      hfy (hchainFderiv.contDiffMaxMin.contDiffAt.of_le h2)
    rw [hchainFderiv.derivEqSmoothTransition, e3Impl] at e4
    exact e4
  refine ⟨G, fun y => hchainFderiv.maxMin_6 (ρ y + Hyperbolic.detIdentity y - c),
    hrc.isOpen_inter_preimage isOpenInProof_33 isOpen_Iio, ?_, hK'.of_isClosed_subset isClosed_closure hclG,
    fun y hy => (hclG hy).1.1, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact ⟨hQLeB hy, show ρ y + Hyperbolic.detIdentity y < c + 2 by linarith [hBoundedDegreeIdentity_3 y hy]⟩
  · exact hchainFderiv.contDiffMaxMin.comp_contDiffOn (hrs.sub contDiffOn_const)
  · intro y hy
    exact hchainFderiv.maxMinEqZero_2 (by linarith [hBoundedDegreeIdentity_3 y hy])
  · intro y hy
    refine ⟨hchainFderiv.maxMinNonneg_2 _, fun v => ?_⟩
    rw [hBallMembership_4 y hy v]
    have h1 := Real.smoothTransition.nonneg (ρ y + Hyperbolic.detIdentity y - c)
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic.detIdentity y - c)
    have h3 := hPowEqPowLePowOfLeOne y hy v
    have h4 := hchainFderiv.valueNonneg_9 v
    exact add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg hd (sq_nonneg _))
  · intro y hy
    have hy2 : 2 ≤ ρ y + Hyperbolic.detIdentity y - c := by
      have h : ¬ (ρ y + Hyperbolic.detIdentity y < c + 2) := fun h => hy.2 ⟨hy.1, h⟩
      linarith [not_lt.1 h]
    have hr1 := hchainFderiv.subLeMaxMin (by linarith : (1 : ℝ) ≤ ρ y + Hyperbolic.detIdentity y - c)
    refine ⟨by linarith, fun v => ?_⟩
    rw [hBallMembership_4 y hy.1 v, Real.smoothTransition.one_of_one_le (by linarith)]
    have hd := Real.smoothTransition.monotone.deriv_nonneg (x := ρ y + Hyperbolic.detIdentity y - c)
    have h3 := hPowEqPowLePowOfLeOne y hy.1 v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _)))
    linarith

end Arithmetic.MilnorWood.L2Extension
