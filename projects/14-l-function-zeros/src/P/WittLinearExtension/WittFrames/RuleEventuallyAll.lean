module

public import P.WittLinearExtension.WittFrames.MatrixDetCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.GaussianModelRealization.PartitionPaths.ResidueGaussianGeometry
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe
public import P.Framework.SubmoduleSystems.MeasuredSystems.FiniteMassSubmoduleSystemSub
public import P.Framework.SubmoduleSystems.FiniteMassSystems.FinrankLeMinpoly

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SubfieldMatrixCondition

variable {p : ℕ} [Fact p.Prime]

theorem isUnitMatrix {B : Type} [Fintype B] [DecidableEq B] (l : B) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ) :
    IsUnit (Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p)))).det := by
  rw [Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one fun k _ => ?_
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self]
    exact t.isUnit.map (WittVector.teichmuller p)
  · rw [Function.update_of_ne hk]
    exact isUnit_one

theorem matrixIdentity_202 {A σ : Type} [Fintype A] [DecidableEq A] (l : A) (t : (ResidueGeometry.PrimeFieldClosure p)ˣ)
    (w : Matrix σ A (WittVectorSubfieldCarrier p)) :
    w * Matrix.diagonal (Function.update 1 l (WittVector.teichmuller p (t : ResidueGeometry.PrimeFieldClosure p))) = matrixInProof_90 l t w := by
  ext α k
  rw [Matrix.mul_diagonal, matrixInProof_90, Matrix.of_apply]
  rcases eq_or_ne k l with rfl | hk
  · rw [Function.update_self, ite_eq_left rfl, mul_comm]
  · rw [Function.update_of_ne hk, ite_eq_right hk, Pi.one_apply, mul_one]

theorem isHomogeneousIdentity_3 {W : ResidueGeometry.ResidueGaussianGeometry p} (u : (ArithmeticProofFramework.PrimePowerModules.mvPolynomialMatrix W.M)ˣ) :
    ∃ (Φ : W.M.toSubmoduleSystem.Hom W.M.toSubmoduleSystem) (hΦ : FiniteMassSubmoduleSystem.SubAppCondition Φ), ∀ x, isHomogeneousInProof hΦ x = ArithmeticProofFramework.PrimePowerModules.subgroupSub u • x := by
  obtain ⟨Φ, hΦ, app⟩ := FiniteMassSubmoduleSystem.appIdentity_12 u
  exact ⟨Φ, hΦ, fun x => L2Filtration.ext (funext fun s => by rw [ArithmeticProofFramework.PrimePowerModules.isHomogeneousEqApp, ArithmeticProofFramework.PrimePowerModules.subgroupSubEqStep, app])⟩

theorem powBoundInProof_241 (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ D : ℕ in atTop, c / (p : ℝ) ^ D ≤ ε :=
  (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))).eventually (ge_mem_nhds hε)

end SubfieldMatrixCondition

open SubfieldMatrixCondition in
theorem ruleEventuallyAll : SubfieldMatrixCondition := by
  intro p _ _ _ _ _ ξ _ _ _ _ rule _ _ _ l t
  refine ⟨isUnitMatrix l t, fun Z I τ _ _ L a hZImpl hL => ⟨Z, hZImpl, fun ε hε => ?_⟩⟩
  obtain ⟨N, -, tendstoGtEval⟩ := rule.submoduleLeSum Z l hZImpl
  choose c hc using fun i => tendstoGtEval (L i) (a i) t (hL i)
  obtain ⟨D, hD⟩ := ((eventually_all.2 hc).and (eventually_all.2 fun i => powBoundInProof_241 (p := p) (c i) hε)).exists
  obtain ⟨Φ, hΦ, polynomialAeval_27⟩ := isHomogeneousIdentity_3 (N.tor p D (adjoinRoot D t))
  obtain ⟨Ψ, hΨ, hSingleIdentity_3⟩ := isHomogeneousIdentity_3 (N.tor p D (adjoinRoot D t))⁻¹
  refine ⟨Φ, Ψ, hΦ, hΨ, fun y => ?_, fun i => ?_⟩
  · rw [hSingleIdentity_3, polynomialAeval_27, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  · rw [polynomialAeval_27, matrixIdentity_202]
    exact (hD.1 i).mono (hD.2 i)

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
