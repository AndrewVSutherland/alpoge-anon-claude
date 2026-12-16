module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IsChainCmp

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace MonotoneOnToRealTheory

omit [Infinite K] in
theorem integrableGtStep_4 (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrableGtSub c.anti c.fin
    (fun a ha => le_antisymm (constBound _) (hlo.symm.trans_le (c.anti ha)))
    (fun a ha => le_antisymm ((c.anti ha).trans_eq hhi) (constBound_2 _)) χ h₀

omit [Infinite K] in
theorem integrableGtStep_6 (c : SaturatedFiltration M) : Integrable fun a => (c.step a).degree := by
  simpa [(SaturatedFamily.constEqZero ⊤).2] using integrableGtStep_4 c SaturatedFamily.degree (SaturatedFamily.constEqZero ⊥).2

def rootSharpMordellConjecture_4 (y : submonoidEnd Λ M) (fin : (range y.step).Finite) (F : submonoidEnd_2 Λ M → SaturatedFamily M)
    (mono : MonotoneOn F (range y.step))
    (deg : ∀ a, (F (y.step a)).HasFiniteDegree) (top : F ⊤ = SaturatedFamily.const ⊤)
        (bot : F ⊥ = SaturatedFamily.const ⊥) : SaturatedFiltration M where
  step a := F (y.step a)
  fin := (fin.image F).subset (by rintro _ ⟨a, rfl⟩; exact mem_image_of_mem F (mem_range_self a))
  deg := deg
  anti a b h := mono (mem_range_self b) (mem_range_self a) (y.anti h)
  left a := by
    obtain ⟨b, hb, e⟩ := L2Filtration.stepIdentity_19 fin a
    exact ⟨a - b, sub_pos.2 hb, fun s hs => congrArg F
      (le_antisymm ((y.anti (by linarith [hs.1] : b ≤ s)).trans_eq e) (y.anti hs.2))⟩
  low := by
    obtain ⟨R, hR⟩ := L2Filtration.existsHxStep fin
    exact ⟨-R, (congrArg F (hR.low _ le_rfl)).trans top⟩
  high := by
    obtain ⟨R, hR⟩ := L2Filtration.existsHxStep fin
    exact ⟨R + 1, (congrArg F (hR.high _ (by linarith))).trans bot⟩

theorem submonoidEndIdentity_8 {f : ℕ} {𝔟 : SaturatedFamily M} {S : M.Sub Unit} (e : 𝔟 = SaturatedFamily.const S) (h : 𝔟.HasFiniteDegree) :
    submonoidEnd_2.gen Λ f 𝔟 h = submonoidEnd_2.coeffEqSupport Λ S := by
  subst e
  exact submonoidEnd_2.ext fun s => congrFun (submonoidEndIdentity_7 f S h) s

theorem distLeAdd_34 {y : submonoidEnd Λ M} (fin : (range y.step).Finite)
    (hy : ∀ a, (y.step a).ringHomEqSupport ≠ ∞) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist y (c.submonoidEnd_3 Λ f) ≤ ε ∧ c.ringHomEqSupport / Λ.Q f ≤
        y.ringHomEqSupport + ε := by
  obtain ⟨R, hR⟩ := L2Filtration.existsHxStep fin
  have hR₀ : (0 : ℝ) ≤ R := R.2
  obtain ⟨δ, hδ, hMvPolynomialEqMul⟩ := exists_pos_mul_lt (lt_min (pow_pos hε 2) hε) (16 * (R : ℝ) ^ 2 + 2 * R)
  have δ₁ : 16 * (R : ℝ) ^ 2 * δ ≤ ε ^ 2 :=
      by nlinarith [min_le_left (ε ^ 2) ε, mul_nonneg hR₀ hδ.le]
  have δ₂ : 2 * (R : ℝ) * δ ≤ ε :=
      by nlinarith [min_le_right (ε ^ 2) ε, mul_nonneg (sq_nonneg (R : ℝ)) hδ.le]
  have hs : ∀ x ∈ fin.toFinset, x.ringHomEqSupport ≠ ∞ := fun x hx => by
    obtain ⟨a, rfl⟩ := fin.mem_toFinset.1 hx
    exact hy a
  have chain : IsChain (· ≤ ·) (fin.toFinset : Set (submonoidEnd_2 Λ M)) := by
    rw [fin.coe_toFinset]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
    rcases le_total a b with h | h
    exacts [Or.inr (y.anti h), Or.inl (y.anti h)]
  filter_upwards [monotoneOnEqConst fin.toFinset chain hs hδ] with f ⟨F, mono, good, top, bot⟩
  rw [fin.coe_toFinset] at mono
  have valuationSubringRed : ∀ a, ValuationCondition (y.step a) f (F (y.step a)) δ := fun a =>
      good _ (fin.mem_toFinset.2 (mem_range_self a))
  let c := rootSharpMordellConjecture_4 y fin F mono (fun a => (valuationSubringRed a).fin) top bot
  have step : ∀ a, (c.submonoidEnd_3 Λ f).step a = submonoidEnd_2.gen Λ f (F (y.step a)) (valuationSubringRed a).fin := fun a =>
      IsL2Filtration.stepEqApp _ a
  refine ⟨c, ?_, ?_⟩
  ·
    have hW : L2Filtration.LowStepFtopData (c.submonoidEnd_3 Λ f) R :=
      ⟨fun a ha => by rw [step, submonoidEndIdentity_8 ((congrArg F (hR.low a ha)).trans top), submonoidEnd_2.subEqTop_4],
        fun a ha => by rw [step, submonoidEndIdentity_8 ((congrArg F (hR.high a ha)).trans bot), submonoidEnd_2.subEqBot_7]⟩
    refine (L2Filtration.distBound_35 (ε := δ) hR₀ hR hW (fun a => ?_) (fun a => ?_)).trans ?_
    · rw [step]
      exact (relBound_10 _ _).trans (valuationSubringRed a).isOpenMemTarget
    · rw [step]
      exact (relBound_10 _ _).trans ((supCommInfCommEq _ _).trans_le (valuationSubringRed a).isOpenMemTarget)
    · exact (Real.sqrt_le_sqrt δ₁).trans_eq (Real.sqrt_sq hε.le)
  ·
    have distInProof_13 : y.ringHomEqSupport = ∫ a, (y.step a).ringHomEqSupport.toReal := by
      rw [submonoidEnd.ringHomEqSupport, matrixEqENNReal fin hy,
          ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
    have isIntegralZMod : Integrable fun a => (y.step a).ringHomEqSupport.toReal := by
      simpa [submonoidEndEqZero_2] using integrableGtSub y.anti fin (fun a ha => hR.low a ha)
        (fun a (ha : (R : ℝ) + 1 ≤ a) => hR.high a (by linarith)) (fun x : submonoidEnd_2 Λ M => x.ringHomEqSupport.toReal)
            (by simp [botIdentity_7])
    have ii : Integrable ((Ioc (-(R : ℝ)) R).indicator fun _ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    rw [SaturatedFiltration.ringHomEqSupport, ← integral_div]
    refine (integral_mono (g := fun a =>
        (y.step a).ringHomEqSupport.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a)
      ((integrableGtStep_6 c).div_const _) (isIntegralZMod.add ii) fun a => ?_).trans ?_
    · change (F (y.step a)).degree / (Λ.Q f : ℝ) ≤
        (y.step a).ringHomEqSupport.toReal + (Ioc (-(R : ℝ)) R).indicator (fun _ => δ) a
      by_cases ha : a ∈ Ioc (-(R : ℝ)) R
      · rw [indicator_of_mem ha]
        exact (valuationSubringRed a).dg
      · rw [indicator_of_notMem ha, add_zero]
        obtain ⟨S, e⟩ : ∃ S, F (y.step a) = SaturatedFamily.const S := (not_and_or.1 ha).elim
          (fun h => ⟨⊤, (congrArg F (hR.low a (not_lt.1 h))).trans top⟩)
          fun h => ⟨⊥, (congrArg F (hR.high a (not_le.1 h))).trans bot⟩
        rw [e, (SaturatedFamily.constEqZero S).2, zero_div]
        exact ENNReal.toReal_nonneg
    · rw [integral_add isIntegralZMod ii, ← distInProof_13, integral_indicator_const _ measurableSet_Ioc,
        Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      linarith

theorem distBound_134 (ξ : submonoidEnd Λ M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε := by
  obtain ⟨y, fin, hy, d⟩ := existsIsAlgebraicEval ξ (half_pos hε)
  filter_upwards [distLeAdd_34 fin hy (half_pos hε)] with f ⟨c, hc, _⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith)⟩

theorem distLeAdd_24 {ξ : submonoidEnd Λ M} (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f in atTop, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε := by
  obtain ⟨y, fin, hy, d, hd⟩ := rangeStrictBound_3 h (half_pos hε)
  filter_upwards [distLeAdd_34 fin hy (half_pos hε)] with f ⟨c, hc, hcd⟩
  exact ⟨c, (dist_triangle _ y _).trans (by linarith), by linarith⟩

end MonotoneOnToRealTheory
end BinaryForms
end ArithmeticProofFramework
