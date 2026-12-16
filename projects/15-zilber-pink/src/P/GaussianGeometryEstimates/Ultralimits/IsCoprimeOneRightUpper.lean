module
public import P.GaussianGeometryEstimates.Ultralimits.FilterLeFin

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
namespace DivAtTopTendstoConstNhdsTheory
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}

def FilterExpCondition_3 (R : UltrafilterFilterAtTopUniformOnData) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)

theorem FilterExpCondition_3.logBound {w w' : ℕ → ℝ} (h : FilterExpCondition_3 R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, (R.hJImpl.mono_left R.hU).eventually_ge_atTop 1] with i hi hui hJImpl
  have e := Real.exp_pos (w' i)
  have p : (0 : ℝ) ≤ R.P₀ i := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hui (by linarith : (0 : ℝ) ≤ R.J i), mul_nonneg (mul_nonneg p e.le)
    (by nlinarith : (0 : ℝ) ≤ R.J i * (R.J i - 1))]

theorem FilterExpCondition_3.logBound_298 {w w' : ℕ → ℝ} (h : FilterExpCondition_3 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  filter_upwards [h, (R.hJImpl.mono_left R.hU).eventually_ge_atTop 1] with i hi hJImpl
  have p : (1 : ℝ) ≤ R.P₀ i := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have e := Real.exp_pos (w' i)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i) e.le]

omit [DecidableEq σ] in
theorem FilterExpCondition_3.addGtLog (h : FilterExpCondition_3 R (z α) (z γ)) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) : R.MeasureUniformOnCondition (Z α + coeffEqSupport P • Z γ) (z α) := by
  refine hZImpl.monoOfForall hNeInProof ((h.logBound (u := fun i => (P i : ℝ)) (hP.mono fun i hi => ?_)).mono fun i hi => by simpa)
  simp only [UltrafilterFilterAtTopUniformOnData.subInProof, Finset.mem_filter, Finset.mem_Icc] at hi
  have : P i ≤ 2 * R.P₀ i := hi.1.2.trans (Nat.floor_le_of_le (by
    push_cast [UltrafilterFilterAtTopUniformOnData.P₀]; linarith [Nat.le_ceil (R.J i ^ 10)]))
  exact_mod_cast this

def oneInProof (S : IndepCondition R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.inlConditionLeDist a z₀) + √(2 * m / k)

theorem tendstoGtLam_7 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => oneInProof S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have clip := tendsto_iff_dist_tendsto_zero.1 ((S.tendstoGtAtTop_11 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
  simpa [oneInProof, dist_comm z₀, Function.comp_def] using clip.add root

theorem finGt_3 (hn : 0 < R.n) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) (completionIdentity : FilterExpCondition_3 R (z α) (z γ))
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.FilterCondition fun P =>
    idealEqLog (S.K Z w) ^ 2 - 6 * oneInProof S (S.K Z w) (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)) k a *
      idealEqLog (S.K Z w) ≤
    S.valuationLePow_3.limUnderAtTop (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupport P • Z γ)) w) (S.valuationLePow_3.ν (.fin P) (S.K Z w)) := by
  have hN : Function.Injective fun v : Fin k => -((v : ℕ) + 1 : ℤ) := fun v v' e => Fin.ext (by simpa using e)
  have neg : ∀ v : Fin k, -((v : ℕ) + 1 : ℤ) < 0 := fun v => by omega
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeInProof completionIdentity.logBound_298 w hN a
  have subMemSubmodule_4 : R.FilterExpCondition_2 1 := ⟨0, .of_forall fun i => by simp⟩
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl
  have e0 : (1 : uniformOnInProof) • Z α + (0 : uniformOnInProof) • Z γ = Z α := by rw [one_smul, zero_smul, add_zero]
  obtain ⟨x₀, y₀, inlDep, hInlDep, -, hInlDep_2, distLeMul_2⟩ := S.distInlCondition hn F hZImpl hNeInProof (by omega) hN hw 0 1
    ⟨0, .of_forall fun i => by simp⟩ subMemSubmodule_4
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    (by rw [e0]; exact ⟨_, hZImpl.addGtLog α⟩)
  rw [e0, Function.update_eq_self] at distLeMul_2
  have con := filterLeFin F hk neg inlDep (hInlDep.mono fun i hi => hi.1)
  refine ((con.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFilter).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨⟨hc, hIcoInclusion⟩, hok⟩ => ?_
  have ePImpl : (1 : uniformOnInProof) • Z α + coeffEqSupport P • Z γ = Z α + coeffEqSupport P • Z γ := by rw [one_smul]
  obtain ⟨x, y, rep, fib, -, -, isOpenMemTarget⟩ := S.distInlCondition hn F hZImpl hNeInProof (by omega) hN hw (coeffEqSupport P) 1 hok.2.1 subMemSubmodule_4
    (.of_forall fun i => ⟨by simp, isCoprime_one_right, fun v => by have := neg v; simp only [Pi.one_apply, mul_one, coeffEqSupport]; omega⟩)
    (by rw [ePImpl]; exact ⟨_, completionIdentity.addGtLog hZImpl hNeInProof hIcoInclusion⟩)
  rw [ePImpl] at isOpenMemTarget
  have hx : idealEqLog ((k : ℝ≥0)⁻¹ • x₀) ≤ idealEqLog (S.K Z w) := by
    rw [MetricSpaceZeroMulActionCombClass.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hInlDep_2
  refine S.valuationLePow_3.powBoundInProof_276 hok (S.valuationLePow_3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeInProof ⟨_, completionIdentity.addGtLog hZImpl hNeInProof hIcoInclusion⟩) w) hx distLeMul_2
    isOpenMemTarget (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.shortLipschitzWithLe a _) ?_
  have h := mul_le_mul_of_nonneg_left (hc x y rep (fib.mono fun i hi => hi.1)) (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) k))
  rw [S.valuationLePow_3.natAbsEqMul _ _ _ _ hok, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast]
  refine le_of_eq_of_le ?_ h
  ring

theorem finGt (hn : 0 < R.n) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) (completionIdentity : FilterExpCondition_3 R (z α) (z γ)) :
    R.FilterCondition fun P => S.valuationLePow_3.UpdateCondition_3 (.fin P) (coeffEqSupport P) Z α γ := by
  obtain ⟨T, hTs, isPreconnectedInProof_12, hTcl⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {a : σ × Fin R.n → ℝ≥0 | SubMembershipCondition (fun j => a (α, j)) fun j => a (γ, j)}).exists_countable_dense_subset
  have powNeZero := UltrafilterFilterAtTopUniformOnData.FilterCondition.tailGt isPreconnectedInProof_12 fun a ha => UltrafilterFilterAtTopUniformOnData.FilterCondition.all fun j : ℕ =>
    finGt_3 (S := S) (w := a) hn hZImpl hNeInProof completionIdentity (hTs ha) (k := j + 2) (by omega) j
  refine ((powNeZero.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFilter).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFin).mono fun P ⟨⟨hb, hIcoInclusion⟩, hok⟩ => ?_
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl
  have hs : ∃ y, R.MeasureUniformOnCondition (Z α + coeffEqSupport P • Z γ) y := ⟨_, completionIdentity.addGtLog hZImpl hNeInProof hIcoInclusion⟩
  refine S.valuationLePow_3.updateCondition_3 hok evalEqZero_3 hNeInProof hs hTcl fun a ha => ?_
  have lim := tendsto_const_nhds (x := idealEqLog (S.K Z a) ^ 2).sub
    (((tendstoGtLam_7 (S := S) (S.K Z a)
      (eNNRealLeMetric R.n S.κ (fun j => a (α, j)) - eNNRealLeMetric R.n S.κ fun j => a (γ, j))).const_mul 6).mul_const (idealEqLog (S.K Z a)))
  rw [mul_zero, zero_mul, sub_zero] at lim
  have le := le_of_tendsto' lim fun j => hb a ha j
  have d := S.valuationLePow_3.hDistBound_4 (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupport P • Z γ)) a) (S.valuationLePow_3.ν (.fin P) (S.K Z a)) hok
  rw [S.valuationLePow_3.hDistIdentity_3 _ _ hok, S.valuationLePow_3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeInProof hs) a] at d
  exact (dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end DivAtTopTendstoConstNhdsTheory
end ArithmeticProofFramework.Ultralimits
