module

public import P.LocalDegreesAtPrimes.WordMatrices.Points
public import P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver
public import P.LocalDegreesAtPrimes.WordMatrices.ClosedMemMonoGt
public import P.LocalDegreesAtPrimes.WordMatrices.WordFromCols

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace UltrafilterFilterAtTopExpNonnegData
variable {σ : UltrafilterFilterAtTopExpNonnegData} {m m' : ℕ → ℕ}
def FilterCondition_3 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem oneBound_229 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := by
  exact σ.tendstoGtHyperfilter.eventually_ge_atTop 1
theorem FilterCondition_3.mono (h : σ.FilterCondition_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCondition_3 m' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun J hJImpl => le_trans (by gcongr; exact le J) hJImpl⟩
theorem FilterCondition_3.add (h : σ.FilterCondition_3 m) (h' : σ.FilterCondition_3 m') : σ.FilterCondition_3 fun J => m J + m' J := by
  exact WordFromColsTheory.SubmoduleSubmoduleConditionCondition_2.add h h'
theorem FilterCondition_3.algebraMapInProof_6 (h : σ.FilterCondition_3 m) (k : ℕ) : σ.FilterCondition_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJImpl => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJImpl (by positivity)
theorem filterConditionGtOne (σ : UltrafilterFilterAtTopExpNonnegData) : σ.FilterCondition_3 fun _ => 1 := by
  exact WordFromColsTheory.kGt σ 1
theorem FilterCondition_3.tendstoGt_6 (h : σ.FilterCondition_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEntropy (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have hC := (SubMatrixWordWordData.tendstoGtMul h).const_mul |C|
  rw [mul_zero] at hC
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [hf, WordFromColsTheory.lamBound_2 σ] with J hJImpl pos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos pos, mul_div_assoc']
  gcongr
  exact hJImpl.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (mul_nonneg (Nat.cast_nonneg _) (valueNonneg_22 _)))
theorem FilterCondition_3.tendstoGtMul (h : σ.FilterCondition_3 m) : Tendsto (fun J => lamBinEntropy (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [WordFromColsTheory.SubmoduleSubmoduleConditionCondition_2.logBound_25 h (half_pos hε), WordFromColsTheory.lamBound_2 σ] with J hJImpl pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (valueNonneg_22 _) pos.le), div_lt_iff₀ pos]
  linarith [mul_pos hε pos]
end UltrafilterFilterAtTopExpNonnegData

namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {l : SubMatrixWordWordData A σ} {S : ℕ → A.M.Sub Unit}

theorem belowIff_8 {hS : ∀ J, A.IsStepGenerated (S J)} {ϑ : ℝ} :
    mvPolynomialPolynomial_2 ϑ (intermediateFieldGt S hS) ≤ l ↔ BelowInProof σ S (fun J => expInProof_19 (σ.u J) ϑ • 1) l.S l.t := by
  exact belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expInProof_19 (σ.u J) ϑ • 1)
    fun _ => Fintype.equivFin Unit)
variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)
theorem tendstoGtMatrix_13 (h : l.WordCondition) (hS : ∀ J, A.IsStepGenerated (S J)) (φ : ℝ) :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (l.S J) (S J))
      (Matrix.fromCols (l.t J) (expInProof_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatticeSystem.logIndex (R.U l ⊔ R.C.scale (-φ) (R.U (intermediateFieldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPolynomialPolynomial_2 φ (intermediateFieldGt S hS)))).U R).2.2
  have e : R.U (mvPolynomialPolynomial_2 φ (intermediateFieldGt S hS)) = R.C.scale (-φ) (R.U (intermediateFieldGt S hS)) := R.hEqInProof_6 φ _
  rw [supLeMonoEq R, e] at lim
  refine lim.congr fun J => congrArg (· / σ.u J) ((equivFinEquivEq d J).trans ?_)
  refine submoduleSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit))
    (submoduleSystemDirectSumSubmodules (l.word J) (hS J)) (fun x => ?_) ?_
  · change _ ∧ _ ↔ _ ∧ _
    exact and_congr Iff.rfl iffSub
  · rintro k (a | u) <;> rfl
end SubMatrixWordWordData
end ArithmeticProofFramework
