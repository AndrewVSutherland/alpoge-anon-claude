module
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.NodeOnePoint

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
open RadialMetricAction BinaryForms

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] {α : Type*} {l : Filter α}

theorem xEqY_20 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendstoGt_17 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [dist_smul_eq_mul, dist_smul_smul_eq_abs_sub])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem tendstoGeDist [IsCompleteCAT0 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact tendstoGt_17 tendsto_const_nhds
    (IsCompleteCAT0.tendstoGt_7 hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem tendstoGtAtTop_37 (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (tendstoGtAtTop_19 p)

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem botIdentity_12 {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) :
    IsIntegerStepWithin (d.mapFiltration z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [FiniteMassSubmoduleSystem.LaxHom.stepEqApp]
  · exact congrArg _ (h1 a)
  · rw [h2, d.app_top]
  · rw [h3, d.subEqBot_9]

end ArithmeticProofFramework.ResidueGeometry.TendstoNatFloorMulDivAtTopTendstoTheory
