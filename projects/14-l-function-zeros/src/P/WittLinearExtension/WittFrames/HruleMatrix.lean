module

public import P.WittLinearExtension.WittFrames.ArithmeticAllDegreesFormCondition
public import P.Framework.SubmoduleSystems.L2Filtrations.MemLpGtMeasure
public import P.ResidueGeometry.AdaptedBases.FiniteSingletonMass
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.CAT0Geometry.RadialMetricAction
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace SystemLeadCondition_2

private theorem tendstoGtMax (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    Tendsto (fun k : ℕ => μ.real (Ici (a - 1 / ((k : ℝ) + 1)))) atTop (𝓝 (μ.real (Ici a))) := by
  have anti : Antitone fun k : ℕ => Ici (a - 1 / ((k : ℝ) + 1)) := by
    intro k k' hk
    refine Ici_subset_Ici.2 (sub_le_sub_left ?_ a)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
  have inter : (⋂ k : ℕ, Ici (a - 1 / ((k : ℝ) + 1))) = Ici a := by
    ext t
    simp only [mem_iInter, mem_Ici]
    refine ⟨fun h => le_of_not_gt fun lt => ?_, fun h k => (sub_le_self a (by positivity)).trans h⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 lt)
    linarith [h k]
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Ici.nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim

private theorem gIdentity_14 {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {G : Measure ℝ} [IsFiniteMeasure G]
    (h : ∀ δ > 0, ∃ x : L2Filtration L, x.rankMeasure = G ∧ CondSuccCondition x y δ) : y.rankMeasure = G := by
  have pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  refine L2Filtration.measureExtOfIciEq y fun a => le_antisymm ?_ ?_
  · rw [← L2Filtration.rankMeasure_Ici_eq_val_step]
    refine ge_of_tendsto' (tendstoGtMax y.rankMeasure a) fun k => ?_
    obtain ⟨x, hx, isOpenMemTarget⟩ := h _ (pos k)
    rw [← hx, L2Filtration.rankMeasure_Ici_eq_val_step, L2Filtration.rankMeasure_Ici_eq_val_step]
    exact L2Filtration.strictMonotoneLe (isOpenMemTarget.1 a)
  · refine ge_of_tendsto' (tendstoGtMax G a) fun k => ?_
    obtain ⟨x, hx, isOpenMemTarget⟩ := h _ (pos k)
    rw [← hx, L2Filtration.rankMeasure_Ici_eq_val_step]
    exact L2Filtration.strictMonotoneLe (isOpenMemTarget.2 a)

private theorem sIdentity_43 {L : Type} [CompleteRankLattice L] {y : L2Filtration L} {s : ℝ}
    (h : ∀ δ > 0, ∃ x : L2Filtration L, radius x = s ∧ CondSuccCondition x y δ) : radius y = s := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have root : (0 : ℝ) < √(totalRank L) + 1 := by positivity
  obtain ⟨x, hx, isOpenMemTarget⟩ := h (ε / (√(totalRank L) + 1)) (div_pos hε root)
  have close : dist x y ≤ ε / (√(totalRank L) + 1) * √(totalRank L) :=
    L2Filtration.distLeMul_4 (div_pos hε root).le (fun a => isOpenMemTarget.1 a) fun a => isOpenMemTarget.2 a
  have small : ε / (√(totalRank L) + 1) * √(totalRank L) ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ root]
    nlinarith [Real.sqrt_nonneg (totalRank L)]
  rw [Real.dist_eq, ← hx, RadialMetricAction.radius, RadialMetricAction.radius]
  exact (abs_dist_sub_le y x 0).trans ((dist_comm y x ▸ close).trans small)

private theorem matrixInProof_136 {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    OrthonormalCondition (1 : Matrix σ σ (WittVectorSubfieldCarrier p)) := by
  have mvPolynomialIffEval : (fun α l => ((1 : Matrix σ σ (WittVectorSubfieldCarrier p)) α l).coeff 0) = fun α => Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ α := by
    ext α l
    by_cases e : α = l <;> simp [Matrix.one_apply, e, eq_comm]
  unfold OrthonormalCondition
  rw [mvPolynomialIffEval]
  exact (Pi.basisFun (ResidueGeometry.PrimeFieldClosure p) σ).linearIndependent

end SystemLeadCondition_2

open SystemLeadCondition_2 in
theorem hruleMatrix : SystemLeadCondition_2 := by
  intro _ p _ _ W n ζ ξ κ _ _ hex hrule htrImpl A σ _ _ _ Z w a hZImpl hw
  classical
  obtain ⟨E, hE, valuationAlgebraMap_5⟩ := htrImpl (I := Unit) (τ := fun _ => σ) Z w (fun _ => 1) (fun _ => a) hZImpl hw
    fun _ => matrixInProof_136
  have base := hrule.base E a hE
  have isOpenMemTarget : ∀ δ > 0, ∃ x : W.M.F, (x.rankMeasure = (ζ E a).rankMeasure ∧ radius x = radius (ζ E a)) ∧ CondSuccCondition x (ξ Z w a) δ := by
    intro δ hδ
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, h⟩ := valuationAlgebraMap_5 δ hδ
    refine ⟨isHomogeneousInProof hΦ (ζ E a), ⟨FiniteMassSubmoduleSystem.coneIdentity_3 _ _ _, PrimePowerModules.distEqEq _ _ _⟩, ?_⟩
    simpa only [base, Matrix.one_mul] using h ()
  have hn := hex.normal E a hE
  unfold PrimePowerModules.SubMatrixLowRelEqCases at hn ⊢
  rw [gIdentity_14 fun δ hδ => (isOpenMemTarget δ hδ).imp fun _ h => ⟨h.1.1, h.2⟩,
    sIdentity_43 fun δ hδ => (isOpenMemTarget δ hδ).imp fun _ h => ⟨h.1.2, h.2⟩]
  exact hn
