module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.AsymptoticDist

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {Ξ x y z : M.F}

theorem IsAsymptotic.reflImpl (Ξ x : M.F) : IsAsymptotic Ξ x x :=
  le_antisymm ((distMeasureLeDist Ξ x x).trans_eq (dist_self x)) (distMeasureNonneg Ξ x x)
theorem IsAsymptotic.symm (h : IsAsymptotic Ξ x y) : IsAsymptotic Ξ y x := (distMeasureIdentity_2 Ξ y x).trans h
theorem IsAsymptotic.trans (h : IsAsymptotic Ξ x y) (h' : IsAsymptotic Ξ y z) : IsAsymptotic Ξ x z :=
  le_antisymm ((distMeasureBound Ξ x y z).trans_eq (by rw [h, h', add_zero])) (distMeasureNonneg Ξ x z)
theorem IsAsymptotic.smul (h : IsAsymptotic Ξ x y) (c : ℝ≥0) : IsAsymptotic Ξ (c • x) (c • y) := by
  unfold IsAsymptotic at h ⊢
  rw [distMeasureIdentity, h, mul_zero]
theorem tendstoIff_3 :
    IsAsymptotic Ξ x y ↔ Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 0) :=
  ⟨fun h => h ▸ tendstoGeDist_2 Ξ x y, fun h => tendsto_nhds_unique (tendstoGeDist_2 Ξ x y) h⟩
theorem IsAsymptotic.distIdentity_28 (h : IsAsymptotic Ξ x y) (z : M.F) : asymptoticDist Ξ x z = asymptoticDist Ξ y z := by
  have h₁ := distMeasureBound Ξ x y z
  have h₂ := distMeasureBound Ξ y x z
  have h₃ : asymptoticDist Ξ y x = 0 := h.symm
  unfold IsAsymptotic at h
  linarith

end ArithmeticProofFramework.ResidueGeometry
