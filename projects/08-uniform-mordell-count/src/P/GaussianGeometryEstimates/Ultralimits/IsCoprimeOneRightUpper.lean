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
  filter_upwards [h, hu, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1] with i hi hu hJImpl
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hJImpl two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

theorem FilterExpCondition_3.logBound_298 {w w' : ℕ → ℝ} (h : FilterExpCondition_3 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hJImpl := UltrafilterFilterAtTopUniformOnData.tendstoFilter (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hJImpl.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.logBound one, hJImpl] with i hi hJImpl
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]

omit [DecidableEq σ] in
theorem FilterExpCondition_3.addGtLog (h : FilterExpCondition_3 R (z α) (z γ)) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subInProof i) : R.MeasureUniformOnCondition (Z α + coeffEqSupport P • Z γ) (z α) := by
  refine hZImpl.monoOfForall hNeInProof (h.logBound ?_)
  filter_upwards [hP, UltrafilterFilterAtTopUniformOnData.tendstoFilter.eventually_ge_atTop 1] with i hi hJImpl
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.primeLePow hi hJImpl).2.2.2

def oneInProof (S : IndepCondition R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.inlConditionLeDist a z₀) + √(2 * m / k)

theorem tendstoGtLam_7 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => oneInProof S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendstoGtAtTop_11 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [oneInProof, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root

theorem finGt_3 (hn : 0 < R.n) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) (completionIdentity : FilterExpCondition_3 R (z α) (z γ))
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.FilterCondition fun P =>
    idealEqLog (S.K Z w) ^ 2 - 6 * oneInProof S (S.K Z w) (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)) k a *
      idealEqLog (S.K Z w) ≤
    S.valuationLePow_3.limUnderAtTop (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupport P • Z γ)) w) (S.valuationLePow_3.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeInProof completionIdentity.logBound_298 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, distLeMul_2⟩ := S.distInlCondition hn F hZImpl hNeInProof pos inj hw 0 1 (UltrafilterFilterAtTopUniformOnData.cGt 0)
    (UltrafilterFilterAtTopUniformOnData.cGt 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hZImpl.addGtLog α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at distLeMul_2
  refine ((filterLeFin F hk neg hy₀ (e₀.mono fun _ => And.left)).depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFilter).mono
    fun P ⟨stepBoundInProof_2, subInProof⟩ => ?_
  have hP := UltrafilterFilterAtTopUniformOnData.finInProof_4 subInProof
  have size := completionIdentity.addGtLog hZImpl hNeInProof subInProof
  obtain ⟨x, y, hy, e, -, -, isOpenMemTarget⟩ := S.distInlCondition hn F hZImpl hNeInProof pos inj hw (coeffEqSupport P) 1 hP.2.1 (UltrafilterFilterAtTopUniformOnData.cGt 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at isOpenMemTarget
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.valuationLePow_3.powBoundInProof_276 hP (S.valuationLePow_3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeInProof ⟨_, size⟩) w) ?_ distLeMul_2 isOpenMemTarget
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.shortLipschitzWithLe a _) ?_
  · rw [MetricSpaceZeroMulActionCombClass.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.valuationLePow_3.natAbsEqMul _ _ _ _ hP, MetricSpaceZeroMulActionCombClass.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (stepBoundInProof_2 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring

theorem finGt (hn : 0 < R.n) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ) (completionIdentity : FilterExpCondition_3 R (z α) (z γ)) :
    R.FilterCondition fun P => S.valuationLePow_3.UpdateCondition_3 (.fin P) (coeffEqSupport P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)}
  have rangeBiUnion := UltrafilterFilterAtTopUniformOnData.FilterCondition.tailGt count fun w hw => UltrafilterFilterAtTopUniformOnData.FilterCondition.all fun j : ℕ =>
    finGt_3 (S := S) hn hZImpl hNeInProof completionIdentity (sub hw) (Nat.le_add_left 2 j) j
  refine (rangeBiUnion.depGt UltrafilterFilterAtTopUniformOnData.filterConditionGtFilter).mono fun P ⟨h, subInProof⟩ => ?_
  have hP := UltrafilterFilterAtTopUniformOnData.finInProof_4 subInProof
  have size := completionIdentity.addGtLog hZImpl hNeInProof subInProof
  have evalEqZero_3 := ConeActMulActionDepthData.FamImpl.famInProof_2 hZImpl
  refine S.valuationLePow_3.updateCondition_3 hP evalEqZero_3 hNeInProof ⟨_, size⟩ dense fun w hw => ?_
  refine S.valuationLePow_3.distLeAntisymmEq hP (S.valuationLePow_3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeInProof ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendstoGtLam_7 (S.K Z w) _).const_mul 6).mul_const (idealEqLog (S.K Z w))).const_sub (idealEqLog (S.K Z w) ^ 2)

end DivAtTopTendstoConstNhdsTheory
end ArithmeticProofFramework.Ultralimits
