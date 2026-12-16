import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace rootArithmetic_8

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

theorem continuousDetIdentity {m : ℕ} : Continuous fun z : Space m => detIdentity z := by
  unfold detIdentity
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem continuousInProof_66 {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : MvPolynomialSubmoduleSubgroupData Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + detIdentity (C.p x))
  refine Continuous.log (continuous_const.add (continuousDetIdentity.comp hp)) fun x => ?_
  have : 0 ≤ detIdentity (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem expBound_14 {m : ℕ} (a : Space (m + 1)) (B N Ω : Set (Space (m + 1)))
    (hK : IsCompact (closure B)) (hClosureInclusion : closure B ⊆ Ω) (hN : IsOpen N)
    (hzeroImpl : ∀ z ∈ Ω, normLeN a z = 0 → z ∈ N) (hcont : Continuous (normLeN a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖normLeN a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra integerInProof_16
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, integerInProof_16⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, hz0Impl, hminImpl⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖normLeN a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact hz0Impl.2 (hzeroImpl z0 (hClosureInclusion hz0Impl.1) h0)
    refine ⟨min ‖normLeN a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra integerInProof_16
    have hm : ‖normLeN a z0‖ ≤ ‖normLeN a z‖ :=
      isMinOn_iff.mp hminImpl z ⟨subset_closure hz.1, integerInProof_16⟩
    have hlt : ‖normLeN a z‖ < ‖normLeN a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem eNNRealBound_48 (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem rangeEqIdeal : ArithmeticCondition_587 := by
  intro evalEqPow subInProof_19 _ existsElimMulComm ofRealInProof_12
  obtain ⟨c, hc⟩ := ofRealInProof_12
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc hClosureInclusion hφ hf hM
  have aevalEqZero_7 : C.RestrictIsOpenBaseSecData := evalEqPow.germ (n + 1) Y C hC
  have hIicFilter : B ⊆ C.base := subset_closure.trans hClosureInclusion
  have hφc : ContinuousOn φ C.mvPolynomialEqAdjoin := (aevalEqZero_7.smooth ℝ φ hφ.1).1
  have finsuppSingle_55 : ContinuousOn (φ + C.α) C.mvPolynomialEqAdjoin :=
    hφc.add (continuousInProof_66 C hC.cont).continuousOn
  obtain ⟨N, g, hNo, hValuationEqBy_18, hOfReal_9, hg, hgf, hMatrixPolyBound⟩ := existsElimMulComm n Y C a (φ + C.α) f hC finsuppSingle_55 hf
  have hell : Continuous (normLeN a) :=
    continuous_iff_continuousAt.2 fun z => ((subInProof_19 n a).1 z).1.continuousAt
  obtain ⟨ε, hε, hSubMemPow, hCsubN⟩ := expBound_14 a B N C.base hBc hClosureInclusion hNo hOfReal_9 hell
  set S := B ∩ {z | ‖normLeN a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have hBaseEqHCsubN : S ⊆ C.base := hCsubN.trans hValuationEqBy_18
  have hCB : (C.restrictImpl B).ValuationCondition := aevalEqZero_7.restrict B hB.1 hIicFilter
  have hCS : (C.restrictImpl S).ValuationCondition := aevalEqZero_7.restrict S hSo hBaseEqHCsubN
  have hCNImpl : (C.restrictImpl N).ValuationCondition := aevalEqZero_7.restrict N hNo hValuationEqBy_18
  have hRestrictEqGerm : (C.restrictImpl N).RestrictIsOpenBaseSecData := evalEqPow.germ (n + 1) Y (C.restrictImpl N) hCNImpl
  have hRestrictEqMass : (C.restrictImpl S).FiniteIsCompactBaseSecData := evalEqPow.mass (n + 1) Y (C.restrictImpl S) hCS
  have hgcImpl : ContinuousOn g (C.restrictImpl N).mvPolynomialEqAdjoin :=
    (hRestrictEqGerm.smooth ℂ g (hRestrictEqGerm.differentiableAtGtTop g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.restrictImpl S).mvPolynomialEqAdjoin := by
    have hsub : (C.restrictImpl S).mvPolynomialEqAdjoin ⊆ (C.restrictImpl N).mvPolynomialEqAdjoin := fun x hx => hCsubN hx
    have hsubImpl : (C.restrictImpl S).mvPolynomialEqAdjoin ⊆ C.mvPolynomialEqAdjoin := fun x hx => hBaseEqHCsubN hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((hgcImpl.mono hsub).norm.pow 2).mul (finsuppSingle_55.mono hsubImpl).neg.rexp)
  have hENNRealGt : ∫⁻ x in (C.restrictImpl B).p ⁻¹' ((C.restrictImpl B).base ∩ {z | ‖normLeN a z‖ < ε}),
      wt g (φ + (C.restrictImpl B).α) x ∂(C.restrictImpl B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have hValuationIdentity_2 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.restrictImpl B).μ).restrict
        ((C.restrictImpl B).p ⁻¹' ((C.restrictImpl B).base ∩ {z | ‖normLeN a z‖ < ε})) =
          (C.restrictImpl S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict hValuationIdentity_2, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (hRestrictEqMass.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.restrictImpl S).base, ∑' x : (C.restrictImpl S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {supIdentity a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => hMatrixPolyBound ξ (hCsubN hξ)
      _ ≤ ∫⁻ ξ in {z | ‖normLeN a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {supIdentity a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {supIdentity a η}, wt f (φ + C.α) x :=
          (subInProof_19 n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {supIdentity a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.supIdentity_6 a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (eNNRealBound_48 ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have hBBound_14 : (C.restrictImpl B).SubmoduleAnalyticOnNhdAnalyticAtIs φ :=
    ⟨fun x hx => hφ.1 x (hIicFilter hx), fun x hx v => hφ.2 x (hIicFilter hx) v⟩
  have hgSImpl : ((C.restrictImpl B).restrictImpl ((C.restrictImpl B).base ∩ {z | ‖normLeN a z‖ < ε})).OpensDifferentiableAtToMulData g :=
    fun x hx => hg x (hCsubN hx)
  obtain ⟨F, hF, hFg, hOfReal_8⟩ :=
    hc n Y (C.restrictImpl B) a φ g ε (10 * M) hCB hB hBBound_14 hε hSubMemPow hgSImpl hENNRealGt
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (hIicFilter hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.restrictImpl B).α) x ∂(C.restrictImpl B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + detIdentity a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := hOfReal_8
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + detIdentity a) * M := by push_cast; ring

end rootArithmetic_8

theorem rootArithmetic_8 : ArithmeticCondition_587 := by
  exact _root_.Arithmetic.MilnorWood.L2Extension.rootArithmetic_8.rangeEqIdeal

end Arithmetic.MilnorWood.L2Extension
