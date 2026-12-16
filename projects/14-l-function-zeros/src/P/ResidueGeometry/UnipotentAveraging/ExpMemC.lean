module

public import P.ResidueGeometry.UnipotentAveraging.InjectiveData
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InlBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem valueNeZero_4 (s : K) : ((s, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)

theorem valueNonneg_262 (𝔟 : BinaryForms.SaturatedFamily M) (h : 𝔟.HasFiniteDegree) : 0 ≤ 𝔟.degree := 𝔟.valueNonneg_33

theorem valueNonneg_59 (c : BinaryForms.SaturatedFiltration M) : 0 ≤ c.ringHomEqSupport := c.valueNonneg_33

theorem ceilNonpos : BinaryForms.IsIntegerStepWithin (0 : M.F) 0 := BinaryForms.IsIntegerStepWithin.aevalIff

variable [Infinite K] (hM : M.mass = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c)
  (U : Fin k → M.Sub Unit)

theorem sumIdentity_319 (D : BinaryForms.Data M k) : D.TotalDegreeTopCondition (D.h hM) = (D.h hM).limUnderCofinite (D.h hM) ∧ ∀ p ≠ 0,
    BinaryForms.IsIntegerStepWithin ((D.h hM).fiber p) D.sumR ∧ ((D.h hM).fiber p).firstMoment = ∑ v, (D.z v).firstMoment ∧
      radius ((D.h hM).fiber p) ^ 2 = (D.h hM).limUnderCofinite (D.h hM) :=
  ⟨D.onePointInftyEq, fun _ hp => ⟨D.onePointInfty hp, D.sumIdentity_3 hp, (D.saturatedFiltration.powIdentity_8 hp).symm⟩⟩

abbrev expMemC : BinaryForms.SaturatedFiltration M := (dataInProof_2 c hc U).h hM

theorem sumIdentity_76 (s : K) : ((expMemC hM hc U).fiber (s, 1)).firstMoment = ∑ v, val (U v) := by
  exact ((sumIdentity_319 hM (dataInProof_2 c hc U)).2 _ (valueNeZero_4 s)).2.1.trans
    (by simp [dataInProof_2, L2Filtration.matrixIdentityEq])

theorem powIdentity_118 (s : K) :
    radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 = (expMemC hM hc U).limUnderCofinite (expMemC hM hc U) :=
  ((sumIdentity_319 hM _).2 _ (valueNeZero_4 s)).2.2

theorem stepEqTop_7 (s : K) : ((expMemC hM hc U).fiber (s, 1)).step 0 = ⊤ := by
  let E := dataInProof_2 c hc fun _ => (⊥ : M.Sub Unit)
  let E₀ := dataInProof_2 (c ∘ Fin.castLE k.zero_le) (hc.comp (Fin.castLE_injective _))
    fun _ => (⊥ : M.Sub Unit)
  have zero : E.saturatedFiltration.fiber (s, 1) = 0 := by
    have := BinaryForms.natAbsIdentity_4 E₀ E (Fin.castLEEmb k.zero_le) 0 (fun v => v.elim0) (fun v => v.elim0)
      (fun _ _ => L2Filtration.botEqZero) (s, 1) 1 one_ne_zero
    simpa [BinaryForms.valueEqZero_127 E₀ _ (valueNeZero_4 s)] using this
  have le : (E.saturatedFiltration.fiber (s, 1)).step 0 ≤ ((expMemC hM hc U).fiber (s, 1)).step 0 :=
    BinaryForms.SaturatedFamily.iSupMonoSubmoduleSystemLe (BinaryForms.stepBoundInProof_12 E (dataInProof_2 c hc U) rfl (fun v a => by
      simp only [E, dataInProof_2, L2Filtration.stepEqBot_2]; split_ifs <;> simp) 0) (s, 1)
  rw [zero, L2Filtration.stepEqBot] at le
  exact top_le_iff.1 (by simpa using le)

theorem stepEqBot_6 (s : K) {a : ℝ} (ha : (k : ℝ) < a) :
    ((expMemC hM hc U).fiber (s, 1)).step a = ⊥ := by
  have hI := (dataInProof_2 c hc U).onePointInfty (valueNeZero_4 s)
  have hR : (dataInProof_2 c hc U).sumR = k := by simp [BinaryForms.Data.sumR, dataInProof_2]
  rw [hR] at hI
  have hk : (k : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hI.1 a]
  exact eq_bot_iff.2 ((L2Filtration.anti _ (by exact_mod_cast hk)).trans hI.2.2.le)

theorem powLeMatrix_14 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 + (expMemC hM hc U).ringHomEqSupport ≤
    ∑ v, conePairing (L2Filtration.ofLatticeElement (U v)) ((expMemC hM hc U).fiber (c v, 1)) := by
  have hdegImpl : (expMemC hM hc U).limUnderCofinite (expMemC hM hc U) = ∑ v, (expMemC hM hc U).matrixLimUnder
      (BinaryForms.toZeroMatrix (c v : OnePoint K)) (L2Filtration.ofLatticeElement (U v)) 1 - (expMemC hM hc U).ringHomEqSupport :=
    (dataInProof_2 c hc U).onePointInftyEq.symm
  have node : ∀ v, (expMemC hM hc U).matrixLimUnder (BinaryForms.toZeroMatrix (c v : OnePoint K)) (L2Filtration.ofLatticeElement (U v)) 1 ≤
      conePairing (L2Filtration.ofLatticeElement (U v)) ((expMemC hM hc U).fiber (c v, 1)) := fun v => by
    simpa [onePointIdentity_5] using
      (BinaryForms.limUnderLeMatrix (onePointNeZero (c v)) (expMemC hM hc U) _ 1 (ceilNonposCastOne (U v))).2
  linarith [powIdentity_118 hM hc U s,
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => node v]

theorem distLeOne_5 (v : Fin k) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc (Function.update U v ⊥)).fiber (s, 1)) ≤ 1 := by
  refine (BinaryForms.distBound_11 (dataInProof_2 c hc U) (dataInProof_2 c hc (Function.update U v ⊥)) rfl _
    (valueNeZero_4 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [dataInProof_2, Function.update_of_ne hw])
    (by simp)]
  simp only [dataInProof_2, Function.update_self]
  have sq : dist (L2Filtration.ofLatticeElement (U v)) (L2Filtration.ofLatticeElement ⊥) ^ 2 ≤ 1 := by
    rw [integrableOnEqIoi, L2Filtration.powIdentity_5, L2Filtration.powIdentity_5, L2Filtration.matrixIdentity_29, inf_bot_eq, CompleteRankLattice.val_bot, ← hM]
    have hvImpl : val (U v) ≤ M.mass := L2Filtration.leTopOrdNonnegLe (U v)
    linarith
  nlinarith [dist_nonneg (x := L2Filtration.ofLatticeElement (U v)) (y := L2Filtration.ofLatticeElement ⊥)]

theorem updateEqSuccAboveRightInjective {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c)
    (U : Fin (k + 1) → M.Sub Unit) (v : Fin (k + 1)) (s : K) :
    (expMemC hM hc (Function.update U v ⊥)).fiber (s, 1) =
      (expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1) := by
  have := BinaryForms.natAbsIdentity_4 (dataInProof_2 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (dataInProof_2 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun _ => ⟨1, by simp [dataInProof_2]⟩)
    (fun w => by simp [dataInProof_2]) (fun w hw => ?_)
    (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by_contra fun h => hw (Fin.exists_succAbove_eq h)
    simp [dataInProof_2, L2Filtration.botEqZero]

theorem distBound_145 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit)
    (v : Fin k) (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1)) ≤ 2 := by
  cases k with
  | zero => exact v.elim0
  | succ n =>
    have statement_eq_proof_type : (expMemC hM hc (Function.update U v ⊥)).fiber (s, 1) =
        (expMemC hM hc' (Function.update U' v ⊥)).fiber (s, 1) := by
      rw [updateEqSuccAboveRightInjective, updateEqSuccAboveRightInjective]
      congr 2 <;> funext w
      exacts [(h _ (v.succAbove_ne w)).1, (h _ (v.succAbove_ne w)).2]
    have signIdentity : dist ((expMemC hM hc (Function.update U v ⊥)).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1))
        ≤ 1 := by
      rw [statement_eq_proof_type, dist_comm]
      exact distLeOne_5 hM hc' U' v s
    exact (dist_triangle _ _ _).trans (by linarith [distLeOne_5 hM hc U v s])

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
