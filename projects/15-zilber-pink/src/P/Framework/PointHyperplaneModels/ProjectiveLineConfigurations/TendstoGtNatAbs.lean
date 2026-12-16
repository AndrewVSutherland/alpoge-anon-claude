module

public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.IsClosed
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration
open RadialMetricAction RealValuedLattice
variable {L : Type*} [CompleteRankLattice L]

theorem stepBoundInProof_52 (x y : L2Filtration L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (relLeDist x y a hr)
  have := strictMonotoneLe (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem distStrictBound_4 {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem stepBoundInProof_40 {L' : Type*} [CompleteRankLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → L2Filtration L}
    {y : α → L2Filtration L'} {x₀ : L2Filtration L} {y₀ : L2Filtration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := stepStrictBound_2 y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((distStrictBound_4 hx r (ε := ε / 3) (by positivity)).and
    (distStrictBound_4 hy r (ε := ε / 3) (by positivity))).exists
  have e1 := stepBoundInProof_52 x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), stepBoundInProof_52 (y n) y₀ (a - r) hr]

private local instance instIsFiniteMeasureMeasure_2 (x : L2Filtration L) : IsFiniteMeasure (jointRankMeasure x x) :=
  (exists_jointRankMeasure x x).choose_spec.1

private local instance instIsFiniteMeasureInProof (x : L2Filtration L) : IsFiniteMeasure x.rankMeasure := by
  unfold rankMeasure
  infer_instance

private theorem realEqStep_6 (x : L2Filtration L) (a : ℝ) : x.rankMeasure.real (Set.Ici a) = val (x.step a) := by
  have h1 : (jointRankMeasure x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (exists_jointRankMeasure x x).choose_spec.2 a a
  rw [rankMeasure, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, measureEqENNReal, rel, add_sub_cancel]

theorem leAntisymmStepBoundEq {L' : Type*} [CompleteRankLattice L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → L2Filtration L}
    {y : α → L2Filtration L'} {x₀ : L2Filtration L} {y₀ : L2Filtration L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.rankMeasure = y₀.rankMeasure := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, realEqStep_6, realEqStep_6,
    le_antisymm (stepBoundInProof_40 hx hy (fun n b => (h n b).le) a)
      (stepBoundInProof_40 hy hx (fun n b => (h n b).ge) a)]

theorem exactsLeRflLe (t : ℝ≥0) {x y : L2Filtration L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [stepBoundInProof ht] using h _

theorem exactsLeRflLe_3 (A : ℝ≥0) {x y : L2Filtration L} (h : x ≤ y) : x.truncate A ≤ y.truncate A := by
  intro a
  rw [stepIdentity, stepIdentity]
  split_ifs <;> simp [h a]

theorem natAbsIdentity_15 {t : ℝ≥0} (ht : t ≠ 0) (x : L2Filtration L) (c : ℝ) :
    t • x.shift c = (t • x).shift (t * c) := by
  refine L2Filtration.ext (funext fun a => ?_)
  simp [stepBoundInProof ht, sub_div, ht]

private theorem distLeMul_98 (x : L2Filtration L) (c d : ℝ) :
    dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) := by
  apply distLeMul_4 (abs_nonneg _) <;> intro a <;> simp only [natAbsEqStep] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem tendstoGtNatAbs {α : Type*} {l : Filter α} {x : α → L2Filtration L} {c : α → ℝ} {x₀ : L2Filtration L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).shift (c n)) l (𝓝 (x₀.shift c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.shift (c n)) _).trans
    (add_le_add (distIdentity_17 (x n) x₀ (c n)).le (distLeMul_98 x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(totalRank L)))

end L2Filtration
end ArithmeticProofFramework
