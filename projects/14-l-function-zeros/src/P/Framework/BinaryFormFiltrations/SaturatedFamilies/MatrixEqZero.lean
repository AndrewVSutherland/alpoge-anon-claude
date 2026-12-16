module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ToOrderHomToOrderEmbedding
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.RootSharpMordellConjecture

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace submonoidEnd
variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F)
theorem isAdmissibleEqRange {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c c' : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ dist η (c'.submonoidEnd_3 Λ f) ≤ ε :=
  ((eventually_ge_atTop f₀).and ((MonotoneOnToRealTheory.distBound_134 ξ hε).and
    (MonotoneOnToRealTheory.distBound_134 η hε))).exists.imp
      fun _ ⟨hf, ⟨c, hc⟩, c', hc'⟩ => ⟨hf, c, c', hc, hc'⟩
theorem distLeAdd_15 (h : ξ.MatrixSubmonoidEndCondition) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ c : SaturatedFiltration M, dist ξ (c.submonoidEnd_3 Λ f) ≤ ε ∧ c.ringHomEqSupport / Λ.Q f ≤ ξ.ringHomEqSupport + ε :=
  ((eventually_ge_atTop f₀).and (MonotoneOnToRealTheory.distLeAdd_24 h hε)).exists
theorem matrixLeLiminf (x : ℕ → submonoidEnd Λ M) (h : Tendsto x atTop (𝓝 ξ)) : ξ.matrixInProof_16 ≤ liminf (fun n => (x n).matrixInProof_16) atTop :=
  le_of_forall_lt_imp_le_of_dense fun d hd =>
    le_liminf_of_le (h := (h.eventually (MonotoneOnToRealTheory.lowerSemicontinuousMatrix ξ d hd)).mono fun _ => le_of_lt)
theorem arithmeticActionDistinct_2 : (ξ.ringHomBound s).rankMeasure = ξ.rankMeasure := L2Filtration.stepIdentityEq _ _ _ ξ
theorem matrixIdentityMatrixEq : radius (ξ.ringHomBound s) = radius ξ := (L2Filtration.matrixIdentity_18 _ _ _ ξ ξ).2
theorem matrixMatrixIdentityEq (a : ℝ≥0) : (a • ξ).ringHomBound s = a • ξ.ringHomBound s := L2Filtration.lipschitzWithMkOneEq _ _ _ a ξ
theorem matrixBound_5 : conePairing ξ η ≤ conePairing (ξ.ringHomBound s) (η.ringHomBound s) := (L2Filtration.matrixIdentity_18 _ _ _ ξ η).1
theorem distBound_21 : dist (ξ.ringHomBound s) (η.ringHomBound s) ≤ dist ξ η := by
  simpa [submonoidEnd.ringHomBound] using (L2Filtration.lipschitzWithInProof (submonoidEnd_2.ev s) (submonoidEnd_2.aevalEqEval_2 s) (submonoidEnd_2.submonoidEndEqTop s)).dist_le_mul ξ η
theorem tendstoGtMatrix : Tendsto (fun s => conePairing (ξ.ringHomBound s) (η.ringHomBound s)) cofinite (𝓝 (conePairing ξ η)) :=
  L2Filtration.tendstoGtMatrix_8 (fun s : OnePoint K => submonoidEnd_2.ev (Λ := Λ) (M := M) s) submonoidEnd_2.aevalEqEval_2 submonoidEnd_2.submonoidEndEqTop
    submonoidEnd_2.tendstoGt_2 ξ η
theorem antisymmMatrixBoundEq_2 (h : conePairing (ξ.ringHomBound s) (η.ringHomBound s) ≤ conePairing ξ η) : ringHomBound (ξ ⊞₂ η) s = ξ.ringHomBound s ⊞₂ η.ringHomBound s :=
  L2Filtration.distIdentityEq _ _ _ ξ η (h.antisymm (matrixBound_5 ξ η s))
theorem submonoidEndStepEq (h : ∀ s, ξ.ringHomBound s = η.ringHomBound s) : ξ = η :=
  L2Filtration.ext (funext fun a => submonoidEnd_2.ext fun s => congrArg (L2Filtration.step · a) (h s))
theorem zIdentity_3 : (coeffEqSupport Λ z).ringHomBound s = z := L2Filtration.ext (funext fun a => (L2Filtration.stepIdentity_2 _ _ _ _ a).trans rfl)
theorem matrixIdentity_67 : conePairing (coeffEqSupport Λ z) (coeffEqSupport Λ z') = conePairing z z' := L2Filtration.matrixIdentity_92 _ _ _ (fun a b => submonoidEnd_2.isGLBUniqueEq a b) z z'
theorem matrixLintegralCongrEq (a : ℝ≥0) : coeffEqSupport Λ (a • z) = a • coeffEqSupport Λ z := L2Filtration.lipschitzWithMkOneEq _ _ _ a z
theorem matrixEqZero_9 : (coeffEqSupport Λ z).matrixInProof_16 = 0 :=
  (lintegral_congr fun a => submonoidEnd_2.valueEqZero_43 (z.step a)).trans lintegral_zero
end submonoidEnd
namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M) (f : ℕ)
theorem matrixTendstoNhdsUniqueEq (s : OnePoint K) : (c.submonoidEnd_3 Λ f).ringHomBound s = c.fiber (homogeneousCoords (Λ.down f s)) :=
  L2Filtration.ext (funext fun a => (L2Filtration.stepIdentity_2 _ _ _ _ a).trans rfl)
theorem matrixIdentity_123 : conePairing (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) = c.limUnderCofinite c' := by
  have inj : Function.Injective fun s : K => Λ.up f s := fun a b e => by
    simpa [Frobenius.sIdentity_7] using congrArg (Λ.down f) e
  have lim := (submonoidEnd.tendstoGtMatrix (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f)).comp inj.tendsto_cofinite
  rw [SaturatedFiltration.limUnderCofinite]
  refine (lim.congr fun s => ?_).limUnder_eq.symm
  simp [matrixTendstoNhdsUniqueEq, Frobenius.sIdentity_7]
  rfl
theorem constSubmonoidEndEq (s : OnePoint K) (z : M.F) :
    submonoidEnd.isIntegralToSubring s z (c.submonoidEnd_3 Λ f) = c.isIntegralToSubring (toZeroMatrix (Λ.down f s)) (Λ.Q f • z) / Λ.Q f := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := by simp [Frobenius.Q, Λ.q_pos.ne']
  set g := toZeroMatrix (Λ.down f s)
  have e : ∀ a, (c.step a).isIntegralToSubring g (Λ.Q f • z) = submonoidEnd_2.isIntegralToSubring s z ((c.submonoidEnd_3 Λ f).step
      a) * Λ.Q f := fun a => by
    simp [g, SaturatedFiltration.submonoidEnd_3, submonoidEnd_2.genIdentity_4, SaturatedFamily.submonoidEndSupportMonomial, hQ]
  have coeffEqSupport : ∀ a S, c.step a = SaturatedFamily.const S → (SaturatedFamily.const S).isIntegralToSubring g (Λ.Q f • z) = Λ.Q f * conePairing (L2Filtration.ofLatticeElement
      S) z :=
    fun a S hS => by
      rw [← hS, e]
      simp [SaturatedFiltration.submonoidEnd_3, MonotoneOnToRealTheory.submonoidEndIdentity_8 hS, submonoidEnd_2.matrixIdentity_50, mul_comm]
  obtain ⟨a₀, h₀⟩ := c.low
  obtain ⟨a₁, h₁⟩ := c.high
  have top := (coeffEqSupport a₀ ⊤ h₀).trans (by rw [L2Filtration.topIdentity_3])
  have bot : (SaturatedFamily.const ⊥ : SaturatedFamily M).isIntegralToSubring g (Λ.Q f • z) = 0 := by simp [coeffEqSupport a₁ ⊥ h₁, L2Filtration.botEqZero]
  have eq : ∀ a, submonoidEnd_2.isIntegralToSubring s z ((c.submonoidEnd_3 Λ f).step a) - (if a ≤ 0 then submonoidEnd_2.isIntegralToSubring s z (⊤ : submonoidEnd_2 Λ M) else
      0) =
      ((c.step a).isIntegralToSubring g (Λ.Q f • z) - if a ≤ 0 then (SaturatedFamily.const ⊤ : SaturatedFamily M).isIntegralToSubring g (Λ.Q f • z) else
          0) / Λ.Q f :=
    fun a => by
      rw [e, top, ← submonoidEnd_2.subEqTop_4, submonoidEnd_2.matrixIdentity_50, L2Filtration.topIdentity_3]
      split_ifs <;> simp [sub_div, hQ]
  have int := (MonotoneOnToRealTheory.integrableGtStep_4 c (fun b => b.isIntegralToSubring g (Λ.Q f • z)) bot).div_const (Λ.Q f
      : ℝ)
  rw [submonoidEnd.isIntegralToSubring, L2Filtration.degIdentity_2 (int.congr (ae_of_all _ fun a => (eq a).symm)), SaturatedFiltration.isIntegralToSubring, ←
      integral_div]
  refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun a (ha : a ≠ 0) => ?_)
  beta_reduce
  rw [eq, top, L2Filtration.mulIdentity_2]
  rcases ha.lt_or_gt with h | h <;> simp [h, h.le, h.not_ge, h.le.not_gt]
theorem matrixENNRealLe : (c.submonoidEnd_3 Λ f).MatrixSubmonoidEndCondition ∧ (c.submonoidEnd_3 Λ f).ringHomEqSupport ≤ c.ringHomEqSupport / Λ.Q f := by
  have le : (c.submonoidEnd_3 Λ f).matrixInProof_16 ≤ ENNReal.ofReal (c.ringHomEqSupport / Λ.Q f) := by
    rw [SaturatedFiltration.ringHomEqSupport, ← integral_div, ofReal_integral_eq_lintegral_ofReal ((MonotoneOnToRealTheory.integrableGtStep_6
        c).div_const _)
      (ae_of_all _ fun a => div_nonneg (c.step a).valueNonneg_33 (Λ.Q f).coe_nonneg)]
    exact lintegral_mono fun a => submonoidEnd_2.genLeENNReal f _ (c.deg a)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top le, ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (integral_nonneg fun a => (c.step a).valueNonneg_33) (Λ.Q f).coe_nonneg) le⟩
end SaturatedFiltration
end BinaryForms
end ArithmeticProofFramework
