module
public import P.Framework.GaussianModels.StepRankIntegrals.IntegralCongrAeOfForallEq
import P.Framework.GaussianModels.StepRankIntegrals.CardBound2
import P.Framework.GaussianModels.StepRankIntegrals.OfApply

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem infIdemSumCongrEq (C : M.SubAntiAntitoneCastSuccLeSuccData) (S T : M.Sub Unit) (h : ∀ j, C.c j ≤ T ∨ T ≤ C.c j) :
    FiniteMassSubmoduleSystem.rank (C.subInProof_32 Unit S ⊓ C.subInProof_32 Unit T) = FiniteMassSubmoduleSystem.rank (S ⊓ T) := by
  refine Eq.trans ?_ (C.valueNonnegPolynomialLe.rank_app Unit (S ⊓ T))
  show _ = FiniteMassSubmoduleSystem.rank (C.subInProof_32 Unit (S ⊓ T))
  rw [← inf_idem (C.subInProof_32 Unit (S ⊓ T)), C.mulOneAIdentityEq, C.mulOneAIdentityEq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j.succ with l | l
  · rw [inf_idem, FiniteMassSubmoduleSystem.leInfSubmoduleSystemEq _ (by rwa [SubmoduleSystem.Sub.nIdentity])]
  have z : ∀ U ≤ T, FiniteMassSubmoduleSystem.subInProof_31 (C.coeffLeCard j) Unit U = ⊥ := fun U hU =>
    le_bot_iff.1 (((FiniteMassSubmoduleSystem.iffSupLeIffAndIffLeft _).2 (inf_le_left.trans (le_sup_of_le_right
      (by rw [SubmoduleSystem.Sub.nIdentity]; exact hU.trans l)))).trans (FiniteMassSubmoduleSystem.botIdentity_5 _ Unit).le)
  rw [z T le_rfl, z _ inf_le_right, inf_bot_eq, inf_bot_eq]
private theorem matrixIdentity_1098 (C : M.SubAntiAntitoneCastSuccLeSuccData) (x y : M.F) (h : ∀ j a, C.c j ≤ y.step a ∨ y.step a ≤ C.c j) :
    conePairing (C.stepCondition_4 x) (C.stepCondition_4 y) = conePairing x y := by
  rw [L2Filtration.lowIdentity, L2Filtration.lowIdentity, L2Filtration.measureIdentity (C.stepCondition_4 x) (C.stepCondition_4 y) (μ := x.jointRankMeasure y) fun a b => by
    rw [L2Filtration.jointRankMeasure_Ici_prod_Ici]; exact (infIdemSumCongrEq C _ _ (h · b)).symm]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v)
include hm hvImpl
theorem cardBound_27 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => z ⊞₂ y i) β ≤ jd v y β + Fintype.card ρ * z.firstMoment := by
  rw [stepIdentityEq_2 hm hvImpl, stepIdentityEq_2 hm hvImpl, ← VolumeRealIooOfLeIInfTheory.cardIdentity_29, add_comm, ← L2Filtration.addIdentity]
  exact L2Filtration.cardBound_15 (VolumeRealIooOfLeIInfTheory.stepBoundInProof_21 hvImpl z y β)
theorem integralMonoIntegrableLe {M' : FiniteMassSubmoduleSystem.{u} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => d.mapFiltration (y i)) β ≤ jd v y β := by
  refine integral_mono (integrableInProof_2 (d.eNNRealLeMetric.trans hm) hvImpl _ β) (integrableInProof_2 hm hvImpl y β) fun b => ?_
  simp only [stepCard, FiniteMassSubmoduleSystem.LaxHom.stepEqApp]
  exact sub_le_sub_right (VolumeRealIooOfLeIInfTheory.transEqLe_2 d _) _
private theorem mulIdentityMulZeroLe {z : M.F} (hz : z.firstMoment = 0) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    jd v (fun i => ϱ • z ⊞₂ y i) β ≤ jd v y β := by
  simpa only [L2Filtration.mulIdentity_2, hz, mul_zero, add_zero] using cardBound_27 hm hvImpl (ϱ • z) y β
theorem antitoneGe {z : M.F} (hz : z.firstMoment = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => jd v (fun i => ϱ • z ⊞₂ y i) β := fun ϱ realInProof_38 h => by
  have e : ∀ i, realInProof_38 • z ⊞₂ y i = (realInProof_38 - ϱ) • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [boxMidIdentityEq _ (ϱ • z ⊞₂ y i), boxMidIdentityEq (ϱ • z), L2Filtration.addIdentity_144, add_tsub_cancel_of_le h, boxMidIdentityEq]
  simpa only [← e] using mulIdentityMulZeroLe hm hvImpl hz (fun i => ϱ • z ⊞₂ y i) β (realInProof_38 - ϱ)
theorem atTopGe {z : M.F} (hz : z.firstMoment = 0) (sumLeMul : ∀ a, z.rankMeasure {a} = 0) (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      jd v (fun i => ϱ • z ⊞₂ y i) β ≤ jd v (fun i => C.stepCondition_4 (y i)) β + ε := by
  have hm' : C.grImpl.mass = 1 := C.valueNonnegPolynomialLe.eNNRealLeMetric.trans hm
  suffices h : ∀ (w : κ → M.F), ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      jd v (fun i => ϱ • z ⊞₂ w i) 0 ≤ jd v (fun i => C.stepCondition_4 (w i)) 0 + ε by
    intro ε hε
    filter_upwards [h (fun i => (y i).shift (β i)) ε hε] with ϱ hLamBound_3
    rw [natAbsIdentity_12 hm hvImpl, natAbsIdentity_12 hm' hvImpl]
    simp only [boxMidIdentityEq (ϱ • z), ← L2Filtration.natAbsIdentity_2] at hLamBound_3 ⊢
    exact hLamBound_3
  intro w ε hε
  have : ∀ j, ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a := fun j => by
    simpa only [exists_or, exists_const] using hC j
  choose g hg using this
  have hd : Tendsto (fun A : ℝ≥0 => ∑ i, dist ((w i).truncate A) (w i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (L2Filtration.tendstoGeAtTop (w i)).dist (tendsto_const_nhds (x := w i))
  obtain ⟨A, hA⟩ := ((tendsto_order.1 hd).2 (ε / 3) (by positivity)).exists
  filter_upwards [eventually_ne_atTop 0,
    (tendsto_order.1 (VolumeRealIooOfLeIInfTheory.tendstoGeCard C (g := g) (ξ := A) (κ := κ) sumLeMul)).2 (ε / 3) (by positivity)]
    with ϱ hLamBound_3 hl
  have cmp : ∀ j a, C.c j ≤ (ϱ • z).step a ∨ (ϱ • z).step a ≤ C.c j := fun j a => by
    rw [L2Filtration.stepBoundInProof hLamBound_3]
    rcases hg j with h | h | h <;> rw [h]
    exacts [.inr le_top, .inl bot_le, (le_total (g j) (a / ϱ)).symm.imp (z.anti ·) (z.anti ·)]
  have e : ∀ u, C.stepCondition_4 (ϱ • z ⊞₂ u) = ϱ • C.stepCondition_4 z ⊞₂ C.stepCondition_4 u := fun u => by
    rw [← C.appGt, C.valueNonnegPolynomialLe.continuousContinuousEq (by rw [matrixIdentity, C.appGt, C.appGt, matrixIdentity_1098 C u _ cmp, matrixIdentity]),
      C.valueNonnegPolynomialLe.continuousContinuousEq_2]; rfl
  have e3Impl := mulIdentityMulZeroLe hm' hvImpl (z := C.stepCondition_4 z) ((C.valueNonnegPolynomialLe.matrixEq_3 z).trans hz)
    (fun i => C.stepCondition_4 ((w i).truncate A)) 0 ϱ
  simp only [← e] at e3Impl
  have e1 := (subLeDist_8 hm hvImpl (fun i => ϱ • z ⊞₂ w i) (fun i => ϱ • z ⊞₂ (w i).truncate A) 0).trans
    (Finset.sum_le_sum fun i _ => (distBound _ _ _ _).trans (by rw [dist_self, zero_add, dist_comm]))
  have e2 := (subLeDist_8 hm' hvImpl (fun i => C.stepCondition_4 ((w i).truncate A)) (fun i => C.stepCondition_4 (w i)) 0).trans
    (Finset.sum_le_sum fun i _ => (C.valueNonnegPolynomialLe.lipschitzWithInProof_2.dist_le_mul _ _).trans (by rw [NNReal.coe_one, one_mul]))
  linarith [abs_le.1 e1, abs_le.1 e2, e3Impl,
    VolumeRealIooOfLeIInfTheory.stepConditionLeCard C hg (fun i => L2Filtration.lowIteEqLeft (w i) A) hLamBound_3 hm hvImpl A.coe_nonneg]
end

end ArithmeticProofFramework
