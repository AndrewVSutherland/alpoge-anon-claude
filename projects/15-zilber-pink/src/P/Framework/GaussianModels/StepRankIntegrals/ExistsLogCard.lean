module
public import P.Framework.GaussianModelRealization.GaussianModels.HSInf
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import P.Framework.GaussianModels.StepRankIntegrals.AtTopGe

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub RadialMetricAction

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι : Type} [Fintype ι]
namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

theorem framePreLow_2 (S : Fin C.n → M.Sub ι) :
    rank (M := C.grImpl) (C.framePre S) = ∑ j, (rank (S j ⊓ C.up ι j) - rank (S j ⊓ C.low ι j)) := by
  simp only [framePreLow, cellEqFIff]

theorem framePreSumSubDistrib {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    rank (M := C.grImpl) (C.framePre S) - rank (M := C.grImpl) (C.framePre S') ≤ ∑ j, (rank (S j) - rank (S' j)) := by
  rw [framePreLow_2, framePreLow_2, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := rank_sup_add_rank_inf (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [strictMono_rank.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    strictMono_rank.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem subFramePre (c : Fin C.n → ℝ) (y : M.F) :
    IsL2Filtration (L := C.grImpl.Sub Unit) fun a => C.framePre fun j => y.step (a + c j) := by
  refine L2Filtration.antitoneAnti_2 (fun j => y.shift (-c j)) (fun a b hab => C.framePreBound fun j =>
    C.cellBound j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [L2Filtration.natAbsEqStep, sub_neg_eq_add, subCardEq]
  · exact C.framePreSumSubDistrib fun j => y.anti (by linarith)
  · simpa [C.framePreEqBot (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, rank_bot] using
      C.framePreSumSubDistrib (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.framePreEqTop (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, ArithmeticProofFramework.totalRank,
      subCardEq] using
      C.framePreSumSubDistrib (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def mvPolynomialPolynomial_2 (c : Fin C.n → ℝ) (y : M.F) : C.grImpl.F := L2Filtration.ofIsL2Filtration _ (C.subFramePre c y)
theorem stepEqFramePre (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.mvPolynomialPolynomial_2 c y).step a = C.framePre fun j => y.step (a + c j) := rfl
theorem stepConditionEqStep (y : M.F) (a : ℝ) : (C.stepCondition_4 y).step a = C.subInProof_32 Unit (y.step a) := rfl
theorem lBound (y : M.F) : C.mvPolynomialPolynomial_2 0 y = C.stepCondition_4 y := L2Filtration.ext (funext fun a => by
  simp only [stepEqFramePre, stepConditionEqStep, framePreIdentity_2, Pi.zero_apply, add_zero])
theorem stepConditionIdentity_3 (t : ℝ≥0) (y : M.F) : C.stepCondition_4 (t • y) = t • C.stepCondition_4 y :=
  L2Filtration.lipschitzWithMkOneEq _ _ _ t y
theorem stepConditionIdentity_5 (y : M.F) : (C.stepCondition_4 y).firstMoment = y.firstMoment := L2Filtration.measurableSndEq _ _ _ y
theorem stepConditionIdentity_2 (y : M.F) : (C.stepCondition_4 y).rankMeasure = y.rankMeasure := L2Filtration.stepIdentityEq _ _ _ y
theorem stepConditionIdentity (y : M.F) : radius (C.stepCondition_4 y) = radius y := (sq_eq_sq₀ (valueNonneg _) (valueNonneg _)).1
  (by rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, stepConditionIdentity_2])
theorem distBound_238 (y y' : M.F) : dist (C.stepCondition_4 y) (C.stepCondition_4 y') ≤ dist y y' :=
  ((L2Filtration.lipschitzWithInProof _ _ _).dist_le_mul y y').trans (by simp)

def existsLogCard (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (rank (C.up Unit j) - rank (C.low Unit j))

private theorem matrixIdentity_555 (c : Fin C.n → ℝ) (y : M.F) : (C.mvPolynomialPolynomial_2 c y).firstMoment = ∑ j,
    (conePairing (L2Filtration.ofLatticeElement (C.c j.castSucc)) (y.shift (-c j)) - conePairing (L2Filtration.ofLatticeElement (C.c j.succ)) (y.shift (-c j))) := by
  have hm : ArithmeticProofFramework.totalRank (C.grImpl.Sub Unit) = ∑ j : Fin C.n, (rank (C.c j.castSucc) - rank (C.c j.succ)) := by
    rw [ArithmeticProofFramework.totalRank, subCardEq, ← C.framePreEqTop (S := fun _ => ⊤) fun _ => le_top, framePreLow_2]
    simp only [top_inf_eq, up, low, nIdentity]
  have i := fun U j => L2Filtration.integrableGtStep (L := M.Sub Unit) U (y.shift (-c j))
  simp only [L2Filtration.stepIdentity_3]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    L2Filtration.stepIdentity_16]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [stepEqFramePre, subCardEq, framePreLow_2, hm, L2Filtration.natAbsEqStep, sub_neg_eq_add, up, low,
      nIdentity, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem subIdentity_54 (c : Fin C.n → ℝ) (y : M.F) : (C.mvPolynomialPolynomial_2 c y).firstMoment = y.firstMoment - C.existsLogCard c := by
  have t₁ := Fin.sum_univ_castSucc fun i => conePairing (L2Filtration.ofLatticeElement (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => conePairing (L2Filtration.ofLatticeElement (C.c i)) y
  simp only [C.last, C.first, L2Filtration.botEqZero, matrixEqZero_2, L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul,
    add_zero] at t₁ t₂
  simp only [matrixIdentity_555, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentityEq, existsLogCard, up, low, nIdentity, subCardEq, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem addIdentity_73 (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.oneLeValuation j (y.step a) ⊓ C.oneLeValuation j (z.step b) ≤ C.oneLeValuation j (y.step a ⊓ z.step b)) :
    C.mvPolynomialPolynomial_2 c y ⊞₂ C.mvPolynomialPolynomial_2 c' z = C.mvPolynomialPolynomial_2 (c + c') (y ⊞₂ z) := by
  refine L2Filtration.zIdentity_6 (fun a b => ?_) (le_of_eq ?_)
  · rw [stepEqFramePre, stepEqFramePre, stepEqFramePre, framePreIdentity]
    refine C.framePreBound fun j =>
      (C.cellBound j ((h j _ _).trans (C.cellBound j (L2Filtration.stepBoundInProof_3 y z _ _)))).trans_eq ?_
    rw [sIdentityLowBoundEq, Pi.add_apply, add_add_add_comm]
  · simp only [subIdentity_54, L2Filtration.addIdentity, existsLogCard, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem addIdentity_248 (c c' : Fin C.n → ℝ) (y : M.F) : C.mvPolynomialPolynomial_2 c 0 ⊞₂ C.mvPolynomialPolynomial_2 c' y = C.mvPolynomialPolynomial_2 (c + c') y := by
  rw [C.addIdentity_73 c c' fun j a b => ?_, boxMidIdentityEq, boxEqTop]
  rw [L2Filtration.stepEqBot]
  split_ifs <;> simp [C.infEqRightSupEqLeftEq, C.lowIdentity_14, C.supLeInfLeRightLe, C.lowBound_4]

private def subSubNonneg (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  rank (C.oneLeValuation j S) - rank (C.oneLeValuation j S ⊓ C.oneLeValuation j S')
private theorem valueNonneg_426 (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.subSubNonneg j S S' :=
  sub_nonneg.2 (strictMono_rank.monotone inf_le_left)
private theorem relEqSum (S S' : Fin C.n → M.Sub Unit) :
    RealValuedLattice.rel (C.framePre S) (C.framePre S') = ∑ j, C.subSubNonneg j (S j) (S' j) := by
  rw [RealValuedLattice.rel, framePreIdentity, subCardEq, subCardEq, framePreLow, framePreLow, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [subSubNonneg, C.sIdentity_28 (le_inf (C.lowBound_4 j _) (C.lowBound_4 j _))
    (inf_le_left.trans (C.supLeInfLeRightLe j _))]
  ring
private theorem sumLeRel_2 (S S' : M.Sub Unit) : ∑ j, C.subSubNonneg j S S' ≤ RealValuedLattice.rel S S' := by
  have e := C.relEqSum (fun _ => S) (fun _ => S')
  rw [← framePreIdentity_2, ← framePreIdentity_2] at e
  rw [← e, RealValuedLattice.rel, RealValuedLattice.rel, subCardEq, subCardEq, subCardEq, subCardEq, botLe,
    ← C.botLe (S ⊓ S')]
  exact sub_le_sub_left (strictMono_rank.monotone (le_inf ((C.subInProof_32 Unit).mono inf_le_left)
    ((C.subInProof_32 Unit).mono inf_le_right))) _

private theorem measurableStepLe (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    L2Filtration.integratedRelativeRank (C.mvPolynomialPolynomial_2 c y) (C.mvPolynomialPolynomial_2 c y') r ≤ L2Filtration.integratedRelativeRank y y' r := by
  have measurableGtENNReal : ∀ j, Measurable fun b => C.subSubNonneg j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => strictMono_rank.monotone (C.cellBound j (y.anti h))).sub
      (Antitone.measurable fun a b h => strictMono_rank.monotone
        (inf_le_inf (C.cellBound j (y.anti h))
          (C.cellBound j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.subSubNonneg j (y.step b) (y'.step (b - r)) := fun j =>
    (L2Filtration.integrableGtRel y y' r hr).mono' (measurableGtENNReal j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.valueNonneg_426 _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.valueNonneg_426 i _ _) (Finset.mem_univ j)).trans (C.sumLeRel_2 _ _)))
  simp only [L2Filtration.integratedRelativeRank, stepEqFramePre, relEqSum, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.subSubNonneg j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (L2Filtration.integrableGtRel y y' r hr)
      fun b => C.sumLeRel_2 _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem distBound_243 (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.mvPolynomialPolynomial_2 c y) (C.mvPolynomialPolynomial_2 c y') ≤ dist y y' := by
  rw [L2Filtration.distEqIoi, L2Filtration.distEqIoi]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((L2Filtration.integrableOnIoi _ _).add (L2Filtration.integrableOnIoi _ _))
    ((L2Filtration.integrableOnIoi y y').add (L2Filtration.integrableOnIoi y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.measurableStepLe c y y' hr.le) (C.measurableStepLe c y' y hr.le)) zero_le_two)

theorem valueEqZero_704 {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.mvPolynomialPolynomial_2 c z = 0 := by
  refine L2Filtration.ext (funext fun a => ?_)
  rw [stepEqFramePre, L2Filtration.stepEqBot]
  split_ifs with ha
  · exact C.framePreEqTop fun j => by rw [up, nIdentity]; exact h j _ (by linarith)
  · exact C.framePreEqBot fun j => by rw [low, nIdentity]; exact h' j _ (by linarith)

end SubAntiAntitoneCastSuccLeSuccData

theorem stepBoundInProof_23 (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ radius (C.mvPolynomialPolynomial_2 c V) ≤ η := by
  obtain ⟨W, fin, steps, isOpenMemTarget⟩ := V.rangeStrictBound_2 hη
  obtain ⟨n, β, mono, top, eq⟩ := L2Filtration.strictMonoEqStep fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.SubAntiAntitoneCastSuccLeSuccData := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.distBound_243 β V W
    rw [C.valueEqZero_704 h₁ h₂] at this
    exact this.trans isOpenMemTarget.le

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
