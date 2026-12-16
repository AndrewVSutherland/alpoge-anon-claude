module
public import P.Framework.GaussianModels.StepRankIntegrals.ExistsLogCard

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub RadialMetricAction

namespace FiniteMassSubmoduleSystem
section Classes
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def StepCondition_5 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

private theorem valueEqZero_1102 (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [L2Filtration.arithmeticActionLeftMulMatrix, L2Filtration.evalIffEqConst, L2Filtration.constIdentity_2]

theorem StepCondition_5.aevalIff (c : SubmoduleSystem.ClosedImpl 𝒲) : StepCondition_5 𝒲 0 := fun a => by
  rw [L2Filtration.stepEqBot]
  split_ifs
  exacts [c.coneInProof_10 Unit, c.bot Unit]
theorem StepCondition_5.smul (c : SubmoduleSystem.ClosedImpl 𝒲) {y : M.F} (hy : StepCondition_5 𝒲 y) (t : ℝ≥0) : StepCondition_5 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [valueEqZero_1102]
    exact StepCondition_5.aevalIff c
  · intro a
    rw [L2Filtration.stepBoundInProof ht]
    exact hy _
theorem StepCondition_5.mvPolynomialPolynomial_2 (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ) {y : M.F} (hy : StepCondition_5 𝒲 y) :
    StepCondition_5 (C.subInProof_113 𝒲) (C.mvPolynomialPolynomial_2 c y) :=
  fun a => ⟨_, fun _ => hy _, C.stepEqFramePre c y a⟩
theorem StepCondition_5.stepCondition_4 (C : M.SubAntiAntitoneCastSuccLeSuccData) {y : M.F} (hy : StepCondition_5 𝒲 y) : StepCondition_5 (C.subInProof_118 𝒲) (C.stepCondition_4 y) :=
  fun a => ⟨_, hy a, C.stepConditionEqStep y a⟩

def SubAntiAntitoneCastSuccLeSuccData.StepSubmoduleSystemCondition (C : M.SubAntiAntitoneCastSuccLeSuccData) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem SubAntiAntitoneCastSuccLeSuccData.StepSubmoduleSystemCondition.zModIff {C : M.SubAntiAntitoneCastSuccLeSuccData} {z : M.F} (hC : C.StepSubmoduleSystemCondition z) (c : SubmoduleSystem.ClosedImpl 𝒲) (hz : StepCondition_5 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.coneInProof_10 Unit, c.bot Unit, hz a]
theorem existsExactsInl (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.SubAntiAntitoneCastSuccLeSuccData) (c : Fin C.n → ℝ), C.StepSubmoduleSystemCondition T ∧ radius (C.mvPolynomialPolynomial_2 c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := stepBoundInProof_23 (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | hLamBound_3
  · rw [e, valueEqZero_1102, L2Filtration.stepEqBot]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, L2Filtration.stepBoundInProof hLamBound_3]⟩)

variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16)
include h c c'
theorem Indep.elimShiftEq {x y z : M.F} (hx : StepCondition_5 𝒲 x) (hy : StepCondition_5 𝒲 y) (hz : StepCondition_5 matrixSub_16 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine L2Filtration.zIdentityAddIdentityEq fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.supLeInfLeInfRightEq c c' hb ih.1 (hz t)
    simp only [SubmoduleSystem.Sub.nIdentity] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.SubAntiAntitoneCastSuccLeSuccData} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 (l : Fin C.n → ℝ) {y z : M.F} (hy : StepCondition_5 𝒲 y) (hz : StepCondition_5 matrixSub_16 z) :
    C.mvPolynomialPolynomial_2 l (y ⊞₂ z) = C.mvPolynomialPolynomial_2 l y ⊞₂ C.stepCondition_4 z := by
  have e := C.addIdentity_73 l 0 fun j a b => SubAntiAntitoneCastSuccLeSuccData.lowInfLeInfLeftLe h c c' hC j (hy a) (hz b)
  rw [add_zero, SubAntiAntitoneCastSuccLeSuccData.lBound] at e
  exact e.symm
theorem SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_9 {y z : M.F} (hy : StepCondition_5 matrixSub_16 y) (hz : StepCondition_5 matrixSub_16 z) :
    C.stepCondition_4 (y ⊞₂ z) = C.stepCondition_4 y ⊞₂ C.stepCondition_4 z := by
  refine (L2Filtration.zIdentity_6 (fun a b => ?_) ?_).symm
  · rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionEqStep, SubAntiAntitoneCastSuccLeSuccData.stepConditionEqStep, SubAntiAntitoneCastSuccLeSuccData.stepConditionEqStep,
      ← SubAntiAntitoneCastSuccLeSuccData.monotoneMapInfLeEq_2 h c c' hC (hy a) (hz b)]
    exact (C.subInProof_32 Unit).mono (L2Filtration.stepBoundInProof_3 y z a b)
  · rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_5, SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_5, SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_5, L2Filtration.addIdentity]
end Classes

section Degree
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hvImpl : GaussianRealCondition v) (C : M.SubAntiAntitoneCastSuccLeSuccData) (l : Fin C.n → ℝ)
include hm

theorem SubAntiAntitoneCastSuccLeSuccData.subZeroSubLe {V : M.F} (hV : V.firstMoment = 0) : |C.existsLogCard l| ≤ radius (C.mvPolynomialPolynomial_2 l V) := by
  have e := L2Filtration.sqEqSqValueNonnegLe (L := C.grImpl.Sub Unit) (C.topIdentityBotLeEq.trans hm) (C.mvPolynomialPolynomial_2 l V)
  rwa [C.subIdentity_54, hV, zero_sub, abs_neg] at e

include hvImpl
theorem SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_8 (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.mvPolynomialPolynomial_2 l (y i)) β = jd v (fun i => C.stepCondition_4 (y i)) β - Fintype.card ρ * C.existsLogCard l := by
  have hg : C.grImpl.mass = 1 := C.topIdentityBotLeEq.trans hm
  have e₁ : ∀ i, C.mvPolynomialPolynomial_2 l 0 ⊞₂ C.stepCondition_4 (y i) = C.mvPolynomialPolynomial_2 l (y i) := fun i => by
    rw [← C.lBound, C.addIdentity_248, add_zero]
  have e₂ : ∀ i, C.mvPolynomialPolynomial_2 (-l) 0 ⊞₂ C.mvPolynomialPolynomial_2 l (y i) = C.stepCondition_4 (y i) := fun i => by
    rw [C.addIdentity_248, neg_add_cancel, C.lBound]
  have m₁ : (C.mvPolynomialPolynomial_2 l 0).firstMoment = -C.existsLogCard l := by rw [C.subIdentity_54, L2Filtration.valueEqZero_6, zero_sub]
  have m₂ : (C.mvPolynomialPolynomial_2 (-l) 0).firstMoment = C.existsLogCard l := by
    rw [C.subIdentity_54, L2Filtration.valueEqZero_6, zero_sub, SubAntiAntitoneCastSuccLeSuccData.existsLogCard, SubAntiAntitoneCastSuccLeSuccData.existsLogCard]
    simp [Finset.sum_neg_distrib]
  have u₁ := cardBound_27 hg hvImpl (C.mvPolynomialPolynomial_2 l 0) (fun i => C.stepCondition_4 (y i)) β
  have lamSubmodule := cardBound_27 hg hvImpl (C.mvPolynomialPolynomial_2 (-l) 0) (fun i => C.mvPolynomialPolynomial_2 l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ lamSubmodule
  linarith

variable {η : ℝ} (hη : |C.existsLogCard l| ≤ η)
include hη
theorem SubAntiAntitoneCastSuccLeSuccData.cardBound_206 (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => C.mvPolynomialPolynomial_2 l (y i)) β ≤ jd v y β + Fintype.card ρ * η := by
  rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_8 hm hvImpl C l y β]
  have e₁ : jd v (fun i => C.stepCondition_4 (y i)) β ≤ jd v y β := integralMonoIntegrableLe hm hvImpl C.valueNonnegPolynomialLe y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem SubAntiAntitoneCastSuccLeSuccData.cardBound_218 {T : M.F} (hT : T.firstMoment = 0) (sumLeMul : ∀ a, T.rankMeasure {a} = 0) (hC : C.StepSubmoduleSystemCondition T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ jd v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ jd v (fun i => C.mvPolynomialPolynomial_2 l (y i)) β := by
  have e₁ : L ≤ jd v (fun i => C.stepCondition_4 (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (atTopGe hm hvImpl hT sumLeMul C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_8 hm hvImpl C l y β]
  linarith
end Degree

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure SubMassClosedStepsData (𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : FiniteMassSubmoduleSystem.{u} K
  mass : N.mass = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  subInProof_60 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : SubmoduleSystem.ClosedImpl 𝒱
  closed' : SubmoduleSystem.ClosedImpl subInProof_60
  indep : N.Indep 𝒱 subInProof_60
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, StepCondition_5 𝒲 y → StepCondition_5 𝒱 (G y)
  steps' : ∀ y, StepCondition_5 matrixSub_16 y → StepCondition_5 subInProof_60 (G' y)
  small : radius (G (ϱ • T)) ≤ η
  qNeAeval : radius (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, GaussianRealCondition v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepCondition_5 𝒲 (y i)) → (∀ i, StepCondition_5 matrixSub_16 (y' i)) →
      jd v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ jd v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, GaussianRealCondition v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, StepCondition_5 𝒲 (y i)) → (∀ i, StepCondition_5 matrixSub_16 (y' i)) →
      (∀ (σ : ℝ≥0) i, StepCondition_5 matrixSub_16 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ jd v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ jd v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem hCHl (hm : M.mass = 1) (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16) {T T' : M.F}
    (hT : StepCondition_5 𝒲 T) (hT' : StepCondition_5 matrixSub_16 T') (m₀ : T.firstMoment = 0) (m₀' : T'.firstMoment = 0) (sumLeMul : ∀ a, T.rankMeasure {a} = 0)
    (na' : ∀ a, T'.rankMeasure {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (SubMassClosedStepsData 𝒲 matrixSub_16 T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := existsExactsInl T ϱ hη
  have hCwImpl := hC.zModIff c hT
  have hg : C.grImpl.mass = 1 := C.topIdentityBotLeEq.trans hm
  have cc := SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed_2 c hCwImpl
  have cg := SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed h c c' hCwImpl
  have hi0Impl : C.grImpl.Indep (C.subInProof_113 𝒲) (C.subInProof_118 matrixSub_16) := SubAntiAntitoneCastSuccLeSuccData.indepInProof_18 h c hCwImpl
  have hi : C.grImpl.Indep (C.subInProof_118 matrixSub_16) (C.subInProof_113 𝒲) := hi0Impl.symm
  have hl : |C.existsLogCard l| ≤ η :=
    (SubAntiAntitoneCastSuccLeSuccData.subZeroSubLe hm C l (by rw [L2Filtration.mulIdentity_2, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := existsExactsInl (C.stepCondition_4 T') ϱ hη
  have hDw := hD.zModIff cg (hT'.stepCondition_4 C)
  have hl' : |D.existsLogCard l'| ≤ η :=
    (SubAntiAntitoneCastSuccLeSuccData.subZeroSubLe hg D l' (by rw [L2Filtration.mulIdentity_2, SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_5, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, StepCondition_5 𝒲 y → StepCondition_5 matrixSub_16 y' →
      D.stepCondition_4 (C.mvPolynomialPolynomial_2 l y) ⊞₂ D.mvPolynomialPolynomial_2 l' (C.stepCondition_4 y') = D.mvPolynomialPolynomial_2 l' (C.mvPolynomialPolynomial_2 l (y ⊞₂ y')) := fun hy hy' => by
    rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h c c' hCwImpl l hy hy', boxMidIdentityEq (C.mvPolynomialPolynomial_2 l _),
      SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 hi cg cc hDw l' (hy'.stepCondition_4 C) (hy.mvPolynomialPolynomial_2 C l), boxMidIdentityEq]
  have hj : D.grImpl.Indep (D.subInProof_113 (C.subInProof_118 matrixSub_16)) (D.subInProof_118 (C.subInProof_113 𝒲)) := SubAntiAntitoneCastSuccLeSuccData.indepInProof_18 hi cg hDw
  refine ⟨⟨D.grImpl, (SubAntiAntitoneCastSuccLeSuccData.topIdentityBotLeEq D).trans hg, D.subInProof_118 (C.subInProof_113 𝒲), D.subInProof_113 (C.subInProof_118 matrixSub_16),
    SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed hi cg cc hDw, SubAntiAntitoneCastSuccLeSuccData.submoduleSystemClosed_2 cg hDw, hj.symm,
    fun y => D.stepCondition_4 (C.mvPolynomialPolynomial_2 l y), fun y => D.mvPolynomialPolynomial_2 l' (C.stepCondition_4 y), fun y hy => (hy.mvPolynomialPolynomial_2 C l).stepCondition_4 D,
    fun y hy => (hy.stepCondition_4 C).mvPolynomialPolynomial_2 D l', (SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show radius (D.mvPolynomialPolynomial_2 l' (C.stepCondition_4 (ϱ • T'))) ≤ η
    rwa [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_3]
  · intro ρ κ _ _ _ v hvImpl y y' β hy hy'
    show jd v (fun i => D.stepCondition_4 (C.mvPolynomialPolynomial_2 l (y i)) ⊞₂ D.mvPolynomialPolynomial_2 l' (C.stepCondition_4 (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := SubAntiAntitoneCastSuccLeSuccData.cardBound_206 hg hvImpl D l' hl' (fun i => C.mvPolynomialPolynomial_2 l (y i ⊞₂ y' i)) β
    have e₂ := SubAntiAntitoneCastSuccLeSuccData.cardBound_206 hm hvImpl C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v hvImpl y y' β hy hy' hσ L hL
    show L - _ ≤ jd v (fun i => D.stepCondition_4 (C.mvPolynomialPolynomial_2 l (y i)) ⊞₂ D.mvPolynomialPolynomial_2 l' (C.stepCondition_4 (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        jd v (fun i => σ • C.stepCondition_4 T' ⊞₂ C.mvPolynomialPolynomial_2 l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.stepCondition_4 T' ⊞₂ C.mvPolynomialPolynomial_2 l (y i ⊞₂ y' i) = C.mvPolynomialPolynomial_2 l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h c c' hCwImpl l (hy i) (hy' i),
          SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_6 h c c' hCwImpl l (hy i) (hσ σ i),
          SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_9 h c c' hCwImpl (hT'.smul c' σ) (hy' i), SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_3,
          boxMidIdentityEq (C.mvPolynomialPolynomial_2 l (y i)),
          ← hi.elimShiftEq cg cc ((hT'.stepCondition_4 C).smul cg σ) ((hy' i).stepCondition_4 C) ((hy i).mvPolynomialPolynomial_2 C l),
          boxMidIdentityEq (C.mvPolynomialPolynomial_2 l (y i))]
      simp only [hw]
      refine SubAntiAntitoneCastSuccLeSuccData.cardBound_218 hm hvImpl C l hl m₀ sumLeMul hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.elimShiftEq c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := SubAntiAntitoneCastSuccLeSuccData.cardBound_218 hg hvImpl D l' hl' (by rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_5, m₀'])
      (fun a => by rw [SubAntiAntitoneCastSuccLeSuccData.stepConditionIdentity_2, na']) hD (fun i => C.mvPolynomialPolynomial_2 l (y i ⊞₂ y' i)) β s₁
    linarith

end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
