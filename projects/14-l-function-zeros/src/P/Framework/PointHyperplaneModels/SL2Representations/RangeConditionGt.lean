module

public import P.Framework.PointHyperplaneModels.SL2Representations.UnivIdentity
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
public import P.Framework.PointHyperplaneModels.SL2Representations.AppGtGt
import P.Framework.PointHyperplaneModels.SL2Representations.EvenTwoMulStarGt

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [IsAlgClosed K]

theorem SpecialLinearGroupSubalgebraEndOne.evenTwoMulStarGt (S : SpecialLinearGroupSubalgebraEndOne M) {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
    (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → OneCoordFiltration M) (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((y (onePointEmbedding p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v)
    (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) :=
  MatrixNumberFieldCondition.evenTwoMulStarGt p hS C hy hw s

theorem SpecialLinearGroupSubalgebraEndOne.rangeConditionGt (S : SpecialLinearGroupSubalgebraEndOne M) (C : Finset (OnePoint (ZMod p)))
    (y : OnePoint K → OneCoordFiltration M) (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((y (onePointEmbedding p v)).step a))
    (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0) (hw : ∀ v ∈ C, w (onePointEmbedding p v) = ω v)
    (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) =
      onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) y (onePointEmbedding p s) := by
  set N : Finset (OnePoint K) := C.map (onePointEmbedding p) with hN
  set D := onePointZMod_7 C ω • S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePointZMod_14 C ω s)) with hD
  set X := frobeniusLimit p N (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s)
  set H := frobeniusLimit p N y (onePointEmbedding p s)
  choose O n adjoinLeSubmodule short hgeImpl hlt using fun k : ℕ => S.isFiniteMeasureIdentity (Nat.one_div_pos_of_nat (n := k))
  choose S' bdd bddSt st' using fun k => S.aevalDistinct_4 (adjoinLeSubmodule k) (hgeImpl k) (hlt k)
  have lim : Tendsto (fun k => FiniteMassSubmoduleSystem.rank (O k)) atTop (𝓝 0) :=
    squeeze_zero (fun k => FiniteMassSubmoduleSystem.valueNonneg_5 _) short tendsto_one_div_add_atTop_nhds_zero_nat
  have ev : ∀ {P : OneCoordSub M → Prop}, (∃ δ > 0, ∀ O, FiniteMassSubmoduleSystem.rank O ≤ δ → P O) → ∀ᶠ k in atTop, P (O k) :=
    fun ⟨δ, hδ, h⟩ => (lim.eventually (Iic_mem_nhds hδ)).mono fun k hk => h _ hk
  have key : ∀ η > 0, dist X (D ⊞₂ H) ≤ (N.card + 4) * η := by
    intro η hη
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (ev (subLeDist_21 X (D ⊞₂ H) hη) |>.and <|
      ev (distBound_143 p N (fun v => w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v) (onePointEmbedding p s) hη) |>.and <|
      ev (distBound_143 p N y (onePointEmbedding p s) hη) |>.and <| ev (subLeDist_22 D H hη) |>.and <|
      N.eventually_all.2 fun v _ => ev (subLeDist_22 (w v • S.isWeightedHomogeneousIffFilter v) (y v) hη)).exists
    have exact := (S' k).evenTwoMulStarGt p (bdd k) C (fun v => constantCoeffMemRange ⊤ (O k) le_top (y v))
      (fun v hvImpl a => st' k _ (hy v hvImpl a)) ω w hw s
    simp only [bddSt, ← stepApplyIteEq, ← hN, ← hD] at exact
    have h₆ := (distBound_8 p N (fun v => constantCoeffMemRange ⊤ (O k) le_top (w v • S.isWeightedHomogeneousIffFilter v ⊞₂ y v)) _ (onePointEmbedding p s)).trans
      (Finset.sum_le_card_nsmul N _ _ h₅)
    rw [exact, nsmul_eq_mul] at h₆
    have h₇ := (MatrixNumberFieldCondition.distBound_18 (constantCoeffMemRange ⊤ (O k) le_top D) _ _).trans h₃
    rw [dist_comm] at h₂ h₄
    linarith [(dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add h₂ h₆)
      ((dist_triangle _ _ _).trans (add_le_add h₇ h₄)))]
  have h4 : (0 : ℝ) < N.card + 4 := by positivity
  exact eq_of_forall_dist_le fun ε hε => (key _ (div_pos hε h4)).trans_eq (mul_div_cancel₀ ε h4.ne')

end ArithmeticProofFramework.ResidueGeometry
