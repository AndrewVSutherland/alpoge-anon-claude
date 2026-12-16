module

public import P.WittLinearExtension.ModuleRealization.PrimeSubmoduleSubfieldCondition
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
public import P.CellFunctionalCalculus.CellStabilisers.OrderIsoSymmApplyLe

@[expose] public section

open Filter Topology
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules ArtinLSeries.WittLinearExtension

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

private theorem comapBoundCellIff (n : MatrixZModCondition M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.MeasurableSetCellCondition (S i)) :
    n.MeasurableSetCellCondition (⨅ i, S i) := by
  obtain ⟨C, -, -, comapBound⟩ := n.cellIff
  refine (comapBound _).1 (measurableSetStab fun E _ => ?_)
  refine le_iInf fun i => (SubmoduleSystem.Sub.monotoneLLe _ (iInf_le S i)).trans ?_
  exact stabInProof_11 ((comapBound (S i)).2 (h i)) _

private theorem stepIdentity_57 {L : Type} [CompleteRankLattice L] (z : ℕ → L2Filtration L) (w : L2Filtration L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (isOpenMemTarget : ∀ D, CondSuccCondition (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (isOpenMemTarget D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((isOpenMemTarget D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem limEventuallyAtTop {p : ℕ} (hp : 1 < p) (n : MatrixZModCondition M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.DifferentiableOnIccCondition (z D)) (lim : AtTopCondition_2 p z w) : n.DifferentiableOnIccCondition w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hFactorialIdentity⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have isOpenMemTarget : ∀ D, CondSuccCondition (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hFactorialIdentity _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [stepIdentity_57 (fun D => z (D + D₀)) w _ he isOpenMemTarget a]
  exact comapBoundCellIff n _ fun D => hz (D + D₀) _

theorem limOut : PrimeSubfieldCondition_15 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact limEventuallyAtTop (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (isHomogeneousIff h).2 hD⟩

end ArtinLSeries.WittLinearExtension.ModuleRealization.IsAlgClosedCharZeroCondition
