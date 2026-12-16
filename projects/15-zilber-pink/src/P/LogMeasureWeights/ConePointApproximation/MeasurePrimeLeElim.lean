module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim
public import P.PrimeDigitModels.WeightApproximation.HUIoo

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem measurePrimeLeElim (hW : IooCondition) (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (hLe_2 : 0 ≤ δ') {U : ι → Set ℝ} (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
      ∑ i, (elimInProof_15 n U A C m i : ℝ) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (gam (U i)) +
        δ' * (B * p * (logMeasure p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (logMeasure p) := ArithmeticProofFramework.PrimePowerModules.SubalgebraEndIdemSupportIdentityData_3.instIsFiniteMeasureMeasure
  obtain ⟨measurableSetInProof_34, hUdImpl, hUc, -, hSubmoduleIdentity_6⟩ := hU
  have hIooIdentity : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hMeasurableSetEqMeasurableSetIoo : MeasurableSet (windowRange p) := by rw [hIooIdentity]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ windowRange p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨fMemTop, hBA⟩ := hA.2.1
  have hCutEqMin : ∀ (γ : ℝ → ℝ≥0) μ, ZeroFreeHalfPlane.aevalEqRange p γ μ ≤ γ μ := by
    intro γ μ
    unfold ZeroFreeHalfPlane.aevalEqRange
    by_cases h : μ ∈ windowRange p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hgam : ∀ i μ, (gam (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold gam
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [hIooIdentity] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have lamBinEntropy : Measurable fun μ => (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) := (hg.indicator hMeasurableSetEqMeasurableSetIoo).coe_nnreal_real
  have hMeasurableIdentity_5 : Measurable fun μ => (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator hMeasurableSetEqMeasurableSetIoo).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (gam (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (measurableSetInProof_34 i)).coe_nnreal_real
  have iL : Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ)) (logMeasure p) := by
    refine (integrable_const ((B : ℝ) * fMemTop)).mono' (lamBinEntropy.mul hMeasurableIdentity_5).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) ≤ B := by exact_mod_cast (hCutEqMin g μ).trans (hB μ)
    have h2 : (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ) ≤ fMemTop := by
      exact_mod_cast (hCutEqMin _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (gam (U i) μ : ℝ)) (logMeasure p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (lamBinEntropy.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) ≤ B := by exact_mod_cast (hCutEqMin g μ).trans (hB μ)
    exact mul_le_mul h1 (hgam i μ) (by positivity) (by positivity)
  have key : ∀ μ, (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ) ≤
      ∑ i, (elimInProof_15 n U A C m i : ℝ) * ((ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (gam (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ windowRange p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [hIooIdentity] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (elimInProof_15 n U A C m j : ℝ) * ((ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (gam (U j) μ : ℝ)) =
          (elimInProof_15 n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, gam, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (hUdImpl hj) h hi
          simp only [gam, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (elimInProof_15 n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [elimInProof_15, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [hIooIdentity] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have hIntegrableConst := (hAC m x hxI).1
        have ho := hSubmoduleIdentity_6 (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [elimIndicator, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub hIntegrableConst, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((elimInProof_15 n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp hLe_2
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((elimInProof_15 n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (elimInProof_15 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (elimInProof_15 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : ZeroFreeHalfPlane.aevalEqRange p g μ = 0 := by simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg hLe_2 (by positivity)
  have algebraMapIdeal : Integrable (fun μ => ∑ i, (elimInProof_15 n U A C m i : ℝ) *
      ((ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (gam (U i) μ : ℝ))) (logMeasure p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold weightInner
  calc ∫ μ, (ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ) ∂logMeasure p
      ≤ ∫ μ, (∑ i, (elimInProof_15 n U A C m i : ℝ) * ((ZeroFreeHalfPlane.aevalEqRange p g μ : ℝ) * (gam (U i) μ : ℝ)) +
          δ' * (B * p)) ∂logMeasure p := integral_mono iL (algebraMapIdeal.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add algebraMapIdeal (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
