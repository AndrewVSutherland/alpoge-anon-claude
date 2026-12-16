module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

private theorem xEqY_2 (lim : PrimeSubfieldCondition_2) {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, CondSuccCondition x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => CondSuccCondition.reflImpl x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem subfieldGe {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (ResidueGeometry.PrimeFieldClosure p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : CondSuccCondition x y c) : CondSuccCondition (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [RadialMetricAction.valueEqZero_3, RadialMetricAction.valueEqZero_3]
    exact CondSuccCondition.reflImpl _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [L2Filtration.stepBoundInProof ht, L2Filtration.stepBoundInProof ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem matrixInProof_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    OrthonormalCondition (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α => Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold OrthonormalCondition
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem limRule_2 : ArithmeticAllDegreesFormCondition_11 := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hZImpl hw => ?_, fun {A σ} _ _ _ Z w t a hZImpl hw => ?_⟩
  · obtain ⟨E, hE, isOpenMemTarget⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hZImpl hw
      fun _ => matrixInProof_136
    refine xEqY_2 lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := isOpenMemTarget ε hε
    have n0 := hN 0
    have n1 := hN 1
    have n2Impl := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 n2Impl
    rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity] at n2Impl
    have := n2Impl.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, isOpenMemTarget⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hZImpl hw
      fun _ => matrixInProof_136
    refine xEqY_2 lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := isOpenMemTarget ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [isHomogeneousInProof, FiniteMassSubmoduleSystem.coneIdentity_2] at n1
    have := n1.symm.trans (subfieldGe t n0)
    exact this.mono (by nlinarith)

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
