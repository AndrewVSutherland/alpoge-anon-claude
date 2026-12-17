import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition
import P.AbcPolynomialMethod.GeneralPosition.DepDepIdentity

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules ArithmeticProofFramework.PrimePowerModules.WittCellGeometry ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure ResidueGaussianGeometry)

section Zero
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResidueGaussianGeometry p} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem eIdentity_32 {A M : Type} [Semiring A] [AddCommMonoid M] [Module A M] (E : G.matrixInProof_2 dep → M) :
    G.finrankIdentity dep (0 : ι → A) E = E := by
  funext ⟨β, b⟩
  cases b <;> simp [G.finrankIdentity]

omit [Fintype ι] [NeZero p] in
private theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp only [Matrix.of_apply, valuationDistinct_6, Pi.single_apply, Matrix.one_apply]
  by_cases h : α = γ
  · simp [h]
  · simp [h, Ne.symm h]

variable {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)}
  (hξ : BaseSubmoduleZModBotData ζ ξ κ) (hE : IsUniformLocal fun ω α => E α ω) (σ : ℝ)
include hξ hE

private theorem valuationDistinctEqProdGt (s t : G.FamElimInrDepNilData dep → ℝ≥0) (c : ℝ) :
    subInProof_29 ξ E (valuationDistinct_6 dep p) σ ⟨0, s, t, c⟩ = G.prodGt_2 ζ E σ ⟨0, s, t, c⟩ := by
  simp only [subInProof_29, G.prodGt_2, eIdentity_32, matrixEqOne_46, hξ.base E _ hE]

private theorem depInProof_98 (hB : Nonempty (G.FamElimInrDepNilData dep)) (s : UltrafilterTendstoAtTopRepData) :
    (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt_2 ζ E σ) := by
  refine eq_of_forall_le_iff fun S => ?_
  rw [G.AtomsMeasurableSetBiInterTheory.sLeDep s _ hB S, G.AtomsMeasurableSetBiInterTheory.sLeDep s _ hB S]
  simp only [G.UltrafilterTendstoAtTopRepData.depInProof_7, G.UltrafilterTendstoAtTopRepData.integralIdentity, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, valuationDistinctEqProdGt hξ hE]

private theorem depInProof_115 (hB : Nonempty (G.FamElimInrDepNilData dep)) (s : UltrafilterTendstoAtTopRepData) :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt_2 ζ E σ) := by
  rw [G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries, G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.evalIdentity_20, depInProof_98 hξ hE σ hB s]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  simp only [submoduleInProof_6.submoduleIffEval, List.forall_mem_map, submoduleInProof_6.atomIdentity, G.UltrafilterTendstoAtTopRepData.aevalEqRange, G.UltrafilterTendstoAtTopRepData.integralIdentity, valuationDistinctEqProdGt hξ hE]
end Zero

theorem depWeight : DepPrimeCondition_3 := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E d P s σ hC hB hA hN hΔ z T θ
  have weight : (fun β : G.FamElimInrDepNilData dep => if G.FamElimInrDepNilData.submatrixIdentity β ∈ T then (1 : ℝ≥0) else 0) = aevalIdentity_3 (aevalEqZero_3 dep T) := by
    funext β
    by_cases h : β.1.1 ∈ T <;> simp [aevalIdentity_3, aevalEqZero_3, G.FamElimInrDepNilData.submatrixIdentity, h]
  have scale : ((G.subgroupEquivEval dep T : ℝ) * s.A - θ * s.N) * σ = ((aevalEqZero_3 dep T).card * P.A - θ * P.N) * 1 := by
    rw [G.AtomsMeasurableSetBiInterTheory.depIdentity_3, hA, hN]
    ring
  simp only [G.UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, depInProof_98 hC.matrixNeZero d.valuationIdentity_2 σ hB s,
    depInProof_115 hC.matrixNeZero d.valuationIdentity_2 σ hB s, G.depDepIdentity.depInProof_25 d hB hA, G.depDepIdentity.depInProof_24 d hB hA hN hΔ]
  simp only [subInProof_105, subInProof_29, G.UltrafilterTendstoAtTopRepData.isOpenMemTarget, weight, scale]

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
