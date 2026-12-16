import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace regularCondition_6

open MeasureTheory Filter Hyperbolic

theorem cardFiniteDimensional : RegularCondition_7 := by
  intro evalEqPow algebraMapIdentity_3 ap ws coeffIffRange n Y _ _ C φ F s v hC hpc hφ hs hs0 hvImpl hF hVolumeIdentity
  have hG : C.RestrictIsOpenBaseSecData := evalEqPow.germ n Y C hC
  have hM : C.FiniteIsCompactBaseSecData := evalEqPow.mass n Y C hC
  have isLocalRingResidue_5 : C.SubgroupCoreConditionCondition := evalEqPow.form n Y C hC
  have hsdImpl : ∀ y ∈ C.base, ContDiffAt ℝ 2 s y := fun y hy =>
    (hs.contDiffAt (hC.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
  have tendstoAtTop_25 : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 3 - s z - Real.exp (s z)) C.base :=
    (contDiffOn_const.sub hs).sub hs.exp
  have hasCompactSupportInProof_5 : ContinuousOn (fun z => 4 * Real.exp (-s z)) C.base :=
    continuousOn_const.mul hs.continuousOn.neg.rexp
  have hpos : ∀ y ∈ C.base, 0 < 3 - s y - Real.exp (s y) ∧ 0 < 4 * Real.exp (-s y) := by
    intro y hy
    have h1 := hs0 y hy
    have h2 : Real.exp (s y) ≤ 1 := Real.exp_le_one_iff.mpr h1
    exact ⟨by linarith, by positivity⟩
  have hcondImpl : ∀ x ∈ C.mvPolynomialEqAdjoin, 0 ≤ F x ∧ ∀ a,
      0 ≤ (3 - s (C.p x) - Real.exp (s (C.p x))) * C.subMembership φ x a
        - fderivInProof (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖fderivInProof_3 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2 / (4 * Real.exp (-s (C.p x))) ∧
      ‖evalEqZero (v x) a‖ ^ 2 ≤ F x * ((3 - s (C.p x) - Real.exp (s (C.p x))) * C.subMembership φ x a
        - fderivInProof (fun z => 3 - s z - Real.exp (s z)) (C.p x) a
        - ‖fderivInProof_3 (fun z => 3 - s z - Real.exp (s z)) (C.p x) a‖ ^ 2
          / (4 * Real.exp (-s (C.p x)))) := by
    intro x hx
    obtain ⟨hF0, hFa⟩ := hVolumeIdentity x hx
    refine ⟨hF0, fun a => ?_⟩
    obtain ⟨h0, hle⟩ := hFa a
    have key := (algebraMapIdentity_3 n s (C.p x) a (C.subMembership φ x a) (hsdImpl _ hx) (hs0 _ hx)).2 (hφ.2 x hx a) h0
    exact ⟨h0.trans key, hle.trans (mul_le_mul_of_nonneg_left key hF0)⟩
  have hExpIdentity_87 := ap n Y C φ F (fun z => 3 - s z - Real.exp (s z)) (fun z => 4 * Real.exp (-s z)) v
    hC hpc hφ tendstoAtTop_25 hasCompactSupportInProof_5 hpos hvImpl hF hcondImpl
  have hφc : ContinuousOn φ C.mvPolynomialEqAdjoin := (hG.smooth ℝ φ hφ.1).1
  have hContinuousWithinAtIdentity : ContinuousOn (fun x => s (C.p x)) C.mvPolynomialEqAdjoin :=
    hs.continuousOn.comp hC.cont.continuousOn (fun x hx => hx)
  have hwc : ContinuousOn (fun x => ((3 - s (C.p x) - Real.exp (s (C.p x)))
      + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x)) C.mvPolynomialEqAdjoin :=
    (((continuousOn_const.sub hContinuousWithinAtIdentity).sub hContinuousWithinAtIdentity.rexp).add
      (continuousOn_const.mul hContinuousWithinAtIdentity.neg.rexp)).mul hφc.rexp
  have hPosIffNeZeroIdentity : ∀ x ∈ C.mvPolynomialEqAdjoin, 0 < ((3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)))
      * Real.exp (φ x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hpos _ hx
    positivity
  have hM0Impl : 0 ≤ ∫ x, F x * Real.exp (-φ x) ∂C.μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hM.hXMembership] with x hx
    exact mul_nonneg (hVolumeIdentity x hx).1 (Real.exp_pos _).le
  obtain ⟨u, hu, evalPderiv_4⟩ := ws n Y C _ v _ hC hwc hPosIffNeZeroIdentity (isLocalRingResidue_5.exact v hvImpl).1 hM0Impl hExpIdentity_87
  obtain ⟨u', aevalElim_16, hae⟩ := coeffIffRange n Y C u v hC hvImpl evalPderiv_4
  refine ⟨u', aevalElim_16, ?_⟩
  calc ∫⁻ x, wt u' (fun x => φ x - s (C.p x)) x ∂C.μ
      ≤ ∫⁻ x, 8 * ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ := by
        apply lintegral_mono_ae
        filter_upwards [hM.hXMembership, hae] with x hx hxu
        rw [wt, hxu, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨coefficientNormInProof, hT2Impl⟩ := hpos _ hx
        have h8Impl := (algebraMapIdentity_3 n s (C.p x) 0 0 (hsdImpl _ hx) (hs0 _ hx)).1
        have hT : 0 < (3 - s (C.p x) - Real.exp (s (C.p x))) + 4 * Real.exp (-s (C.p x)) := by
          linarith
        have he : Real.exp (s (C.p x)) ≤ 8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
            + 4 * Real.exp (-s (C.p x))) := by
          rw [le_div_iff₀ hT]; linarith
        have hE := Real.exp_pos (φ x)
        rw [show -(φ x - s (C.p x)) = s (C.p x) - φ x by ring, Real.exp_sub]
        calc ‖u x‖ ^ 2 * (Real.exp (s (C.p x)) / Real.exp (φ x))
            ≤ ‖u x‖ ^ 2 * ((8 / ((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x)))) / Real.exp (φ x)) := by gcongr
          _ = 8 * (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
                + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) := by
              rw [div_div, mul_div_assoc', mul_div_assoc', mul_comm (‖u x‖ ^ 2) 8]
    _ = 8 * ∫⁻ x, ENNReal.ofReal (‖u x‖ ^ 2 / (((3 - s (C.p x) - Real.exp (s (C.p x)))
          + 4 * Real.exp (-s (C.p x))) * Real.exp (φ x))) ∂C.μ :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ 8 * ENNReal.ofReal (∫ x, F x * Real.exp (-φ x) ∂C.μ) := by gcongr
    _ = ENNReal.ofReal (8 * ∫ x, F x * Real.exp (-φ x) ∂C.μ) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end regularCondition_6

theorem regularCondition_6 : RegularCondition_7 := by
  exact regularCondition_6.cardFiniteDimensional

end Arithmetic.MilnorWood.L2Extension
