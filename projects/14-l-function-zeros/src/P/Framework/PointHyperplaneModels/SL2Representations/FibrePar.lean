module
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure OnePointFibreZModFibreData (L : OnePoint K → OneCoordFiltration M) (Y : Set (OneCoordFiltration M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → OneCoordFiltration M), (∀ v ∈ C, y (onePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (onePointEmbedding p v) = ω v) → ∀ s,
      frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s) =
        onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → IdealIndRenameBindData (L (onePointEmbedding p s)) (L (onePointEmbedding p s')) y

structure IsHomogeneousSubalgebraCondition (L : OnePoint K → OneCoordFiltration M) (Y : Set (OneCoordFiltration M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → OneCoordFiltration M), (∀ v ∈ C, y (onePointEmbedding p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (onePointEmbedding p v) = ω v) → ∀ s,
      dist (frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L v ⊞₂ y v) (onePointEmbedding p s))
        (onePointZMod_7 C ω • L (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + onePointZMod_7 C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |conePairing y (L (onePointEmbedding p s)) + conePairing y (L (onePointEmbedding p s'))| ≤ 2 * radius y * ε

variable {p}

private theorem rNonpos_2 {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem OnePointFibreZModFibreData.algebraMapIdentity_20 {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)} (h : ∀ ε > 0, IsHomogeneousSubalgebraCondition p L Y ε) : OnePointFibreZModFibreData p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (rNonpos_2 fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (rNonpos_2 fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem OnePointFibreZModFibreData.approx {L L' : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)} {ε : ℝ} (h : OnePointFibreZModFibreData p L' Y)
    (isOpenMemTarget : ∀ s, dist (L' (onePointEmbedding p s)) (L (onePointEmbedding p s)) ≤ ε) : IsHomogeneousSubalgebraCondition p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (onePointEmbedding p t) ⊞₂ z) (a • L (onePointEmbedding p t) ⊞₂ z) ≤ a * ε := by
    refine (RadialMetricAction.distBound _ z _ z).trans ?_
    rw [dist_self, add_zero, RadialMetricAction.distIdentity]
    gcongr
    exact isOpenMemTarget t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • L' v ⊞₂ y v) (onePointEmbedding p s))).trans
      (add_le_add ((distBound_8 p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v hvImpl
      simpa [hw v hvImpl] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |conePairing y (L' (onePointEmbedding p t)) - conePairing y (L (onePointEmbedding p t))| ≤ radius y * ε :=
      (matrixLeDist_2 _ _ _).trans (mul_le_mul_of_nonneg_left (isOpenMemTarget t) (valueNonneg y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem IsHomogeneousSubalgebraCondition.appOnePoint_2 {M' : FiniteMassSubmoduleSystem.{0} K} {φ : M.toSubmoduleSystem.Hom M'.toSubmoduleSystem}
    {hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M') (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A} {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)}
    {ε : ℝ} (h : IsHomogeneousSubalgebraCondition p (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (L v)) (FiniteMassSubmoduleSystem.mapFiltration φ hφ '' Y) ε) : IsHomogeneousSubalgebraCondition p L Y ε := by
  have iso := FiniteMassSubmoduleSystem.isometryCone φ hφ
  have hn y : radius (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) = radius y := by
    simpa [radius, FiniteMassSubmoduleSystem.coneEqZero] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← FiniteMassSubmoduleSystem.coneIdentity_2, ← FiniteMassSubmoduleSystem.coneIdentity, appRangeCondition, iso.dist_eq] using
      h.fibre C (fun v => FiniteMassSubmoduleSystem.mapFiltration φ hφ (y v)) (fun v hvImpl => ⟨_, hy v hvImpl, rfl⟩) ω w hw s
  · simpa only [FiniteMassSubmoduleSystem.matrixIdentity_43, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem OnePointFibreZModFibreData.mono {L : OnePoint K → OneCoordFiltration M} {Y Y' : Set (OneCoordFiltration M)} (h : OnePointFibreZModFibreData p L Y) (le : Y' ⊆ Y) : OnePointFibreZModFibreData p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hvImpl => le (hy v hvImpl), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem powIdentity_286 (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    onePointZMod_7 C (fun v => p ^ j * ω v) = p ^ j * onePointZMod_7 C ω ∧
      (0 < onePointZMod_7 C ω → onePointZMod_14 C (fun v => p ^ j * ω v) = onePointZMod_14 C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := mulIdentity_116 (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem OnePointFibreZModFibreData.smulSmulMulInv {L : OnePoint K → OneCoordFiltration M} {Y : Set (OneCoordFiltration M)} (h : OnePointFibreZModFibreData p L Y) (j : ℕ) :
    OnePointFibreZModFibreData p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).stepCondition c⟩
  obtain ⟨d, f⟩ := powIdentity_286 (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v hvImpl => by rw [hw v hvImpl, mul_comm]) s]
  rcases eq_zero_or_pos (onePointZMod_7 C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end ArithmeticProofFramework.ResidueGeometry.OnePointFlagTheory
