module

public import P.Framework.PointHyperplaneModels.SL2Representations.RangeConditionGt
import P.Framework.PointHyperplaneModels.SL2Representations.ValuedLeMultiplicative

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem OnePointTopPlaceData.existsSub_4 (hM : M.mass = 1) {L : OnePoint K → OneCoordFiltration M} (hL : OnePointTopPlaceData p L)
    {ε : ℝ} (hε : 0 < ε) : ∃ (M' : FiniteMassSubmoduleSystem.{0} K) (φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (L' : OnePoint K → OneCoordFiltration M'),
      OnePointTopPlaceData p L' ∧ OnePointCondition_2 p L' ∧ (∀ s, dist (L' (onePointEmbedding p s)) (FiniteMassSubmoduleSystem.mapFiltration φ hφ (L (onePointEmbedding p s))) ≤ ε) ∧
      ∀ y, OnePointInftyCondition L y → OnePointInftyCondition L' (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) := by
  obtain ⟨i₀, hi⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ ((Nat.one_lt_cast (α := ℝ)).2 (Fact.out : p.Prime).one_lt))
  have w := DiracSFiniteTheory.subalgebraGtPos (p := p) i₀
  have h0 : DiracSFiniteTheory.subalgebraGt p i₀ 0 < ε := by simpa [DiracSFiniteTheory.subalgebraGt, inv_pow] using hi
  obtain ⟨M', φ, hφ, L', h⟩ := DiracSFiniteTheory.valuedLeMultiplicative (𝒰 := hyperfilter ℕ) (ρ := ⟨ε, hε.le⟩)
    (fun n => (DiracSFiniteTheory.subalgebraGt_3 hM hL i₀ n).some) (fun n => show _ ≤ ε by linarith [w n])
    (fun n => ⟨_, mul_pos two_pos (w n), Eventually.filter_mono hyperfilter_le_cofinite <|
      Nat.cofinite_eq_atTop ▸ (eventually_ge_atTop n).mono fun _ =>
        DiracSFiniteTheory.measureInProof_13 (w · |>.le) (DiracSFiniteTheory.subalgebraGtBound i₀)⟩) hM
  exact ⟨M', φ, hφ, L', h.1, h.2.1, fun _ => h.2.2.1 _, h.2.2.2⟩
end ArithmeticProofFramework.ResidueGeometry
