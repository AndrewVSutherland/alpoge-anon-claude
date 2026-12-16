module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.EqvGt
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel AeTendstoAverageClosedBallEqIccTheory
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}

def aMemT (p : ℕ) (x : ℝ) : ℝ := if x < p then x else x / p
omit [Fact p.Prime] in
theorem measurableInProof_22 : Measurable (aMemT p) := by
  unfold aMemT
  exact Measurable.ite measurableSet_Iio measurable_id (measurable_id.div_const _)

omit [Fact p.Prime] in
theorem icoMembership_5 {lo x : ℝ} (h₁ : 1 < lo) (h₂ : lo < p) (hx : x ∈ Icc lo (p * lo)) :
    aMemT p x ∈ Ico (1 : ℝ) p := by
  have hp : (0 : ℝ) < p := by linarith
  unfold aMemT
  split_ifs with h
  · exact ⟨by linarith [hx.1], h⟩
  · exact ⟨(one_le_div hp).2 (not_lt.1 h), (div_lt_iff₀ hp).2 (by nlinarith [hx.2])⟩

def pull (γ : BoundedWeight (p := p)) (x : ℝ) : ℝ := γ.1 (aMemT p x) * x⁻¹

namespace Spec
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X : PointHyperplaneModel a} {lo : ℝ} (S : Spec X lo)
def m : Measure ℝ := (S.n.withDensity fun x => (x⁻¹ * x⁻¹).toNNReal).map (aMemT p)
theorem pullMeasurable (γ γ' : BoundedWeight (p := p)) :
    ∫ x, pull γ x * pull γ' x ∂S.n = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂S.m := by
  have hγ : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) :=
    γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [Spec.m, integral_map measurableInProof_22.aemeasurable hγ.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul
      (show Measurable fun x : ℝ => (x⁻¹ * x⁻¹).toNNReal by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [pull, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (mul_self_nonneg x⁻¹)]
  ring

theorem indicatorGt_3 [IsAlgClosed K] (hM : M.mass = 1) {A : Set ℝ} (hA : MeasurableSet A) :
    (S.J.I (A.indicator fun _ => 1)).IsStarExtremal := by
  have h1 : IntegralIdentityLogCondition S.n fun _ => (1 : ℝ) := .const zero_le_one
  refine IsStarExtremal.zMemRange hM (S.J.boxCondition_4 (h1.indicatorInProof hA) (h1.indicatorInProof hA.compl) h1
    (ae_of_all _ fun x => ?_)) ?_ S.placeInProof
  · by_cases hx : x ∈ A <;> simp [hx]
  · rw [S.J.matrixInProof (h1.indicatorInProof hA) (h1.indicatorInProof hA.compl)]
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by by_cases hx : x ∈ A <;> simp [hx])

variable (h₁ : 1 < lo) (h₂ : lo < p)
include h₁ h₂
theorem pullMeasurable_2 (γ : BoundedWeight (p := p)) : IntegralIdentityLogCondition S.n (pull γ) := by
  obtain ⟨B, hB⟩ := γ.2.2
  refine .memLpOfBound ((γ.2.1.comp measurableInProof_22).coe_nnreal_real.mul measurable_inv) B
    (S.supp.mono fun x hx => ?_)
  have hx1 : 1 ≤ x := h₁.le.trans hx.1
  have hγ : γ.1 (aMemT p x) ≤ B := hB ⟨_, icoMembership_5 h₁ h₂ hx, rfl⟩
  exact ⟨mul_nonneg (NNReal.coe_nonneg _) (inv_nonneg.2 (by linarith)),
    (mul_le_of_le_one_right (NNReal.coe_nonneg _) (inv_le_one_of_one_le₀ hx1)).trans hγ⟩

theorem indicatorToNNReal_5 [IsAlgClosed K] (hM : M.mass = 1) (I : Set ℝ) (γ : BoundedWeight (p := p))
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) : (S.J.I (pull γ)).IsStarExtremal := by
  set G := aMemT p ⁻¹' {μ | γ.1 μ ≠ 0}
  have hG : MeasurableSet G := measurableInProof_22 (γ.2.1 (measurableSet_singleton 0)).compl
  have h1 : IntegralIdentityLogCondition S.n fun _ => (1 : ℝ) := .const zero_le_one
  set c : ℝ≥0 := (p : ℝ≥0) ^ (-1 : ℤ)
  have hP : MeasurableSet (Iio (p : ℝ)) := measurableSet_Iio
  have hA := h1.indicatorInProof (hG.inter hP)
  have hB := h1.indicatorInProof (hG.diff hP)
  have hB' := hB.smul c
  have hX := S.indicatorGt_3 hM (hG.inter hP)
  refine IsStarExtremal.mprInProof hM (S.J.boxCondition_4 hA hB' (S.pullMeasurable_2 h₁ h₂ γ) ?_) ?_ hX
    (IsStarExtremal.congr hM ((S.indicatorGt_3 hM (hG.diff hP)).powGe_2 hM (-1))
      (eqvInProof (S.J.eqvSmul c hB hB' (ae_of_all _ fun _ => rfl))))
  · filter_upwards [S.supp] with x hx
    have hw := icoMembership_5 h₁ h₂ hx
    have hw0 : 0 < aMemT p x := by linarith [hw.1]
    have e : aMemT p x = if x < p then x else x / p := rfl
    have hx0 : x ≠ 0 := by linarith [hx.1]
    by_cases hI : aMemT p x ∈ I <;> by_cases hxp : x < p <;>
      simp [G, pull, c, h, hI, hxp, hw0, max_eq_left hw0.le] <;> simp [e, hxp] <;>
      field_simp
  · rw [S.J.matrixInProof hA hB']
    exact integral_eq_zero_of_ae (ae_of_all _ fun x => by
      by_cases hx : x ∈ G ∩ Iio (p : ℝ) <;> simp_all)

include S in
theorem outPrime [IsAlgClosed K] (hM : M.mass = 1) : Nonempty (SpectralRepresentation X) := by
  have hlo : 0 < lo := by linarith
  have hi := S.measurableInvSuppGt hlo
  have : IsFiniteMeasure (S.n.withDensity fun x => ((x⁻¹ * x⁻¹).toNNReal : ENNReal)) :=
    isFiniteMeasure_withDensity_ofReal (hi.integrableGtGaussianReal hi).2
  have hadm := S.pullMeasurable_2 h₁ h₂
  exact ⟨{
    m := S.m
    fin := by unfold Spec.m; infer_instance
    supp := by
      rw [Spec.m, Measure.map_apply measurableInProof_22 measurableSet_Ico.compl]
      exact withDensity_absolutelyContinuous _ _
        (ae_iff.1 (S.supp.mono fun x hx => icoMembership_5 h₁ h₂ hx))
    ofWeight := fun γ => S.J.I (pull γ)
    add := fun γ γ' bsInProof_2 h => S.J.boxCondition_4 (hadm γ) (hadm γ') (hadm bsInProof_2)
      (ae_of_all _ fun x => by simp [pull, h, add_mul])
    smul := fun c γ γ' h => S.J.eqvSmul c (hadm γ) (hadm γ')
      (ae_of_all _ fun x => by simp [pull, h, mul_assoc])
    pairing_ofWeight_eq_integral := fun γ γ' => (S.J.matrixInProof (hadm γ) (hadm γ')).trans (S.pullMeasurable γ γ')
    one := eqvE (S.J.comapAlgebraMap_2 (S.measurableInvSuppGt hlo) (hadm _)
      (ae_of_all _ fun x => by simp [pull, BoundedWeight.const])) (S.eqvGt hlo)
    isStarExtremal_indicator := fun I γ h => S.indicatorToNNReal_5 h₁ h₂ hM I γ h }⟩

end Spec

end ArithmeticProofFramework.ResidueGeometry.CompatPerfectRingTheory
