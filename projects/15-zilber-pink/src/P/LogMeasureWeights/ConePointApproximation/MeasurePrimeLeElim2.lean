module
public import P.LogMeasureWeights.ConePointApproximation.SpanRangeElim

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

theorem measurePrimeLeElim_2 (hW : IooCondition) (hA : MeasurableCondition n A) (hC : MeasurableCondition n C)
    (hAC : ∀ m, ∀ μ ∈ windowRange p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {fMemTop : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ fMemTop)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ windowRange p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (hLe_2 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : MeasurableSetPairwiseCondition p δ' (elimIndicator p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hSubMemPow : ε ≤ 1) :
    (1 - 4 * n * ε) * weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) ≤
      ∑ i, (elimInProof_15 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * weightMass p (gam (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + fMemTop * p) + (2 * n + 3) * fMemTop * p ^ 2) * (logMeasure p).real Set.univ) := by
  classical
  obtain ⟨measurableSetInProof_34, hUdImpl, hUc, -, hSubmoduleIdentity_6⟩ := hU
  have hIooIdentity : windowRange p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hMeasurableSetEqMeasurableSetIoo : MeasurableSet (windowRange p) := by rw [hIooIdentity]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ windowRange p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hIntegrableConst_2 : (0 : ℝ) ≤ fMemTop := fMemTop.2
  set w : ι → ℝ := fun i => (elimInProof_15 n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (gam (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (ZeroFreeHalfPlane.aevalEqRange p (ρ j m) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have hptImpl : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + fMemTop) ∧ f μ ≤ fMemTop * p := by
    intro μ
    by_cases hμ : μ ∈ windowRange p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [hIooIdentity] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [gam, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (hUdImpl hk) h hi
          simp only [gam, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : elimInProof_15 n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [elimInProof_15, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have hw2Impl : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, elimInProof_15, hm, ↓reduceIte, NNReal.coe_iInf]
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
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have hr2Impl : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := hSubmoduleIdentity_6 (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [elimIndicator, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have realInProof_127 : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have kInProof : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ fMemTop := by
        have h1 : (A m μ : ℝ) ≤ fMemTop := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have hSubEqBy_4 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have hMulEqMulNonneg_40 : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 hMulEqMulNonneg_40 kInProof
      · have hMulEqMulPos_6 : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (realInProof_127.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right hr2Impl hSubEqBy_4
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * fMemTop :=
              add_le_add (mul_le_mul_of_nonneg_left hw2Impl (hr0 i)) (mul_le_mul_of_nonneg_left hAB hLe_2)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * fMemTop := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * fMemTop := by
              linarith [mul_le_mul_of_nonneg_left hMulEqMulPos_6 hLe_2]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + fMemTop) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * fMemTop :=
              mul_le_mul (realInProof_127.trans hμp) hAB hSubEqBy_4 (by linarith)
          _ = fMemTop * p := by ring
    · have rEqZero : f μ = 0 := by simp only [hf, ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [gam, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [rEqZero, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (logMeasure p) := by
    constructor
    unfold logMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have memSupportIffCoeffSum : Measurable f :=
    (((hρ j m).1.indicator hMeasurableSetEqMeasurableSetIoo).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator hMeasurableSetEqMeasurableSetIoo).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (gam (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (measurableSetInProof_34 i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (gam (U i) μ : ℝ)) (logMeasure p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold gam
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [hIooIdentity] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have hOneMulVecIdentity : ∀ i, Integrable (fun μ => w i * (r i * (gam (U i) μ : ℝ))) (logMeasure p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have algebraMapIdeal : Integrable s (logMeasure p) := integrable_finsetSum _ fun i _ => hOneMulVecIdentity i
  have fractionRingMvPolynomial_13 : Integrable f (logMeasure p) := by
    refine (integrable_const ((fMemTop : ℝ) * p)).mono' memSupportIffCoeffSum.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((hptImpl μ).1.trans (hptImpl μ).2.1)]
    exact (hptImpl μ).2.2.2
  set M : ℝ := (logMeasure p).real Set.univ with hM
  have hM0Impl : 0 ≤ M := measureReal_nonneg
  have hL : weightInner p (ZeroFreeHalfPlane.aevalEqRange p (ρ j m)) (ZeroFreeHalfPlane.aevalEqRange p (A m - C m)) = ∫ μ, f μ ∂logMeasure p := rfl
  have hS : ∫ μ, s μ ∂logMeasure p = ∑ i, w i * (r i * weightMass p (gam (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => hOneMulVecIdentity i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have hSLImpl : ∫ μ, s μ ∂logMeasure p ≤ ∫ μ, f μ ∂logMeasure p := integral_mono algebraMapIdeal fractionRingMvPolynomial_13 fun μ => (hptImpl μ).2.1
  have hBallMembership : ∫ μ, f μ ∂logMeasure p ≤ ∫ μ, s μ ∂logMeasure p + δ' * (p ^ 2 + fMemTop) * M := by
    have : ∫ μ, f μ ∂logMeasure p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + fMemTop)) ∂logMeasure p :=
      integral_mono fractionRingMvPolynomial_13 (algebraMapIdeal.add (integrable_const (δ' * (p ^ 2 + fMemTop)))) fun μ => (hptImpl μ).2.2.1
    rw [integral_add algebraMapIdeal (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have hlowerEq : ∫ μ, f μ ∂logMeasure p ≤ fMemTop * p * M := by
    have := integral_mono fractionRingMvPolynomial_13 (integrable_const ((fMemTop : ℝ) * p)) fun μ => (hptImpl μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂logMeasure p := integral_nonneg fun μ => (hptImpl μ).1
  have hsum : ∑ i, (elimInProof_15 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * weightMass p (gam (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂logMeasure p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂logMeasure p with hLdef
  set S := ∫ μ, s μ ∂logMeasure p with hSdef
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * fMemTop * p ^ 2 * M * δ' := by
    have hSp : S ≤ fMemTop * p ^ 2 * M := by
      have : fMemTop * p * M ≤ fMemTop * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this hIntegrableConst_2
        exact mul_le_mul_of_nonneg_right this hM0Impl
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + fMemTop) * M ≤ (1 + 4 * n) * (p ^ 2 + fMemTop * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + fMemTop ≤ (1 + 4 * n) * (p ^ 2 + fMemTop * p) := by
      have : (fMemTop : ℝ) ≤ fMemTop * p := le_mul_of_one_le_right hIntegrableConst_2 hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg hM0Impl hLe_2)
    nlinarith
  nlinarith

end ZeroFreeHalfPlane.Cone.MeasurableSetConeTheory
