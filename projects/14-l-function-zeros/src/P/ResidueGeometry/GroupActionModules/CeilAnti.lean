module

public import P.CellFunctionalCalculus.CellStabilisers.CellStab
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Cone
public import P.Framework.PointHyperplaneModels.SL2Representations.SubBound
import P.CellFunctionalCalculus.FrobeniusLimitApproximation.MvPolynomialIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.BinaryForms
variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {N : MatrixZModCondition M} {y : M.F}

def ceilInProof (N : MatrixZModCondition M) (y : M.F) (s : OnePoint (PrimeFieldClosure p)) : M.F := frobeniusLimit p (onePointZMod_3 p) (onePointZMod_8 N.up y N.totalDegreeIffEval) s

variable (aevalIdentityEqZero_2 : ∀ a, N.up.rankMeasure {a} = 0) (fix : ceilInProof N y (1 : PrimeFieldClosure p) = y)
include aevalIdentityEqZero_2 fix

theorem stepBoundInProof_2 (j i : ℕ) :
    LocSubmoduleCondition_2 (N.instMulIdentityCard fun a => stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i (coeffFinsuppMeasurableId p j a)) y y (i / (p : ℝ) ^ j) := by
  obtain ⟨G, -, hfnImpl, hgeImpl, hlt⟩ := N.existsStepStab (Fact.out : p.Prime).ne_zero j
  let S : SubAddChooseEqTheory.SubringGenEvalCanData M := ⟨N.up, N.totalDegreeIffEval, y, G, 1 / (p : ℝ) ^ j,
    fun a => FiniteMassSubmoduleSystem.isComplStep N.topInProof (aevalIdentityEqZero_2 a), fun i => by rw [hgeImpl i, mul_one_div], fun i => by
      rw [hlt i, mul_one_div]
      have c : IsCompl (N.up.step (i / (p : ℝ) ^ j)) (⨆ b > -(i / (p : ℝ) ^ j), N.totalDegreeIffEval.step b) :=
        N.topInProof.isComplMemIoi _
      refine FiniteMassSubmoduleSystem.aEqB_4 (iSup₂_le fun b hb => N.totalDegreeIffEval.anti hb.le) ?_
      linarith [FiniteMassSubmoduleSystem.addIdentity_64 c,
        FiniteMassSubmoduleSystem.addIdentity_64 (FiniteMassSubmoduleSystem.isComplStep N.topInProof (aevalIdentityEqZero_2 (i / (p : ℝ) ^ j)))]⟩
  rw [ceilInProof] at fix
  intro β
  have h : (y.step β).subInProof_3 (G.instMulIdentityCard (stabInProof_2 (PrimeFieldClosure p) (-1) (-1) i)) ≤
      y.step (β - i * (1 / (p : ℝ) ^ j)) :=
    S.stepBoundInProof_2 p rfl aevalIdentityEqZero_2 (v := (1, 1)) (by simp) (fun e T => by
      have := CeilSubOneCeilIntCastTheory.distBound_141 T.x₀ T.x₁ T.x' ((p : ℝ≥0) ^ e • N.up) ((p : ℝ≥0) ^ e • y)
        ((p : ℝ≥0) ^ e • N.totalDegreeIffEval) (1 : PrimeFieldClosure p)
      rwa [CeilSubOneCeilIntCastTheory.powEqSubfield, one_pow, fix, CeilSubOneCeilIntCastTheory.subfieldOnePointEq T] at this) i β
  rwa [hfnImpl, mul_one_div] at h
private theorem subfieldGe (D : ℕ) {t : (PrimeFieldClosure p)ˣ} (ht : t ≠ 1) :
    CondSuccCondition ((p : ℝ≥0) ^ D • ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p))
      (subgroupSub (N.tor p D t)⁻¹ • (p : ℝ≥0) ^ D • y) 2 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hValueNonneg_39 : (p : ℝ≥0) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have hPowIdentity_105 : (((p : ℝ≥0) ^ D : ℝ≥0) : ℝ) = (p : ℝ) ^ D := by push_cast; rfl
  obtain ⟨G, -, hfnImpl, hgeImpl, hlt⟩ := N.existsStepStab hp D
  obtain ⟨b, hb⟩ : ∃ b : M.F, ∀ a, b.step a = ((p : ℝ≥0) ^ D • y).step ⌈a⌉ :=
    ⟨((p : ℝ≥0) ^ D • y).discretize 1 0 one_pos, fun a => by simp⟩
  have fib := CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_81 G (b := b) (fun a => by rw [hb, hb, Int.ceil_intCast])
    (fun n l => by
      simp only [hfnImpl, hb, Int.ceil_intCast, L2Filtration.stepBoundInProof hValueNonneg_39, hPowIdentity_105]
      exact (stepBoundInProof_2 aevalIdentityEqZero_2 fix D n _).trans_eq (congrArg _ (by push_cast; ring)))
    t.ne_zero (mt Units.val_eq_one.1 ht) (u := (N.tor p D t)⁻¹)
    (by rw [← map_inv, MatrixZModCondition.torEqPow, hfnImpl]; simp)
  rw [ceilInProof, ← CeilSubOneCeilIntCastTheory.powEqSubfield]
  refine ⟨fun r => ?_, fun r => ?_⟩ <;> rw [subgroupSubEqStep]
  · refine (CeilSubOneCeilIntCastTheory.stepBoundInProof_16 (a' := CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G) (b' := b) (c' := CeilSubOneCeilIntCastTheory.natAbsInProof_2 G)
      (α := 1) (β := 1) (γ := 0) (fun r => ?_) (fun r => ?_) (fun r => ?_) _ r).trans ?_
    · rw [L2Filtration.stepBoundInProof hValueNonneg_39, CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53, hgeImpl, hPowIdentity_105]
      exact N.up.anti (by gcongr; linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [hb]
      exact L2Filtration.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)])
    · rw [L2Filtration.stepBoundInProof hValueNonneg_39, CeilSubOneCeilIntCastTheory.natAbsEqSub, hlt, sub_zero, hPowIdentity_105]
      exact le_iSup₂_of_le (r / (p : ℝ) ^ D)
        (by rw [← neg_div]; gcongr; push_cast; linarith [Int.ceil_lt_add_one r]) le_rfl
    · rw [fib, stepIdentity_6, hb]
      exact SubmoduleSystem.Sub.monotoneLLe _ (L2Filtration.anti _ (by linarith [Int.le_ceil (r - (1 + 1 + 0))]))
  · refine le_trans ?_ ((CeilSubOneCeilIntCastTheory.stepBoundInProof_16 (a := CeilSubOneCeilIntCastTheory.mvPolynomialInProof_3 G) (b := b)
      (c := CeilSubOneCeilIntCastTheory.natAbsInProof_2 G) (α := 0) (β := 0) (γ := 1) (fun r => ?_) (fun r => ?_) (fun r => ?_)
      _ (r - 1)).trans (L2Filtration.anti _ (by linarith)))
    · rw [fib, stepIdentity_6, hb]
      exact SubmoduleSystem.Sub.monotoneLLe _ (L2Filtration.anti _ (by linarith [Int.ceil_lt_add_one (r - 1)]))
    · rw [L2Filtration.stepBoundInProof hValueNonneg_39, CeilSubOneCeilIntCastTheory.mvPolynomialIdentity_53, hgeImpl, hPowIdentity_105, sub_zero]
      exact N.up.anti (by gcongr; exact Int.le_ceil r)
    · rw [hb, sub_zero]
      exact L2Filtration.anti _ (Int.le_ceil r)
    · rw [L2Filtration.stepBoundInProof hValueNonneg_39, CeilSubOneCeilIntCastTheory.natAbsEqSub, hlt, hPowIdentity_105]
      exact iSup₂_le fun c hc => N.totalDegreeIffEval.anti
        (le_trans (by rw [← neg_div]; gcongr; push_cast; linarith [Int.le_ceil r]) hc.le)
theorem subfieldTor (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    CondSuccCondition (ceilInProof N y ((t : PrimeFieldClosure p) ^ p ^ D : PrimeFieldClosure p)) (subgroupSub (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : (p : ℝ) ^ D ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rcases eq_or_ne t 1 with rfl | ht
  · simp only [Units.val_one, one_pow, map_one, inv_one, one_smul, fix]
    exact CondSuccCondition.reflImpl y (by positivity)
  have hValueNonneg_39 : (p : ℝ≥0) ^ D ≠ 0 := by exact_mod_cast hp
  have h := subfieldGe aevalIdentityEqZero_2 fix D ht
  refine CondSuccCondition.mono (c := 2 / (p : ℝ) ^ D) ⟨fun a => ?_, fun a => ?_⟩ (by gcongr; norm_num)
  on_goal 1 => have := h.1 (a * p ^ D)
  on_goal 2 => have := h.2 (a * p ^ D)
  all_goals simpa only [subgroupSubEqStep, L2Filtration.stepBoundInProof hValueNonneg_39, NNReal.coe_pow, NNReal.coe_natCast, sub_div,
    mul_div_cancel_right₀ _ hp] using this
end ArithmeticProofFramework.PrimePowerModules
