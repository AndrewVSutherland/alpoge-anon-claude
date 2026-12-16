module
public import P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.GeneralPosition
import P.Framework.GaussianModelRealization.GaussianModels.SublatticeBotTopIciData
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.RelInfComm
import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {R : Type} [CommRing R]

structure SubmoduleSystem.ClosedImpl {M : SubmoduleSystem.{u} R} (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ 𝒲 ι
  inf : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊓ B ∈ 𝒲 ι
  sup : ∀ {ι} [Fintype ι], ∀ A ∈ 𝒲 ι, ∀ B ∈ 𝒲 ι, A ⊔ B ∈ 𝒲 ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ A ∈ 𝒲 ι, A.map t ∈ 𝒲 κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R), ∀ B ∈ 𝒲 κ, B.comap t ∈ 𝒲 ι
theorem SubmoduleSystem.submoduleSystemGt {M : SubmoduleSystem.{u} R} (𝒰 : Set (M.Sub Unit)) :
    SubmoduleSystem.ClosedImpl fun ι _ => {S | SubmoduleSystem.GeneratedBy 𝒰 ι S} :=
  ⟨fun ι _ => SubmoduleSystem.GeneratedBy.bot ι, fun _ a _ b => SubmoduleSystem.GeneratedBy.inf a b, fun _ a _ b => SubmoduleSystem.GeneratedBy.sup a b,
    fun t _ a => SubmoduleSystem.GeneratedBy.map t a, fun t _ b => SubmoduleSystem.GeneratedBy.comap t b⟩
theorem FiniteMassSubmoduleSystem.submoduleSystemGt_4 {M : FiniteMassSubmoduleSystem.{u} R} (𝒰 : Set (M.Sub Unit)) : SubmoduleSystem.ClosedImpl fun ι _ => M.genClosure 𝒰 ι := by
  have r : ∀ {ι : Type} [Fintype ι] {A : M.Sub ι}, A ∈ M.genClosure 𝒰 ι ↔ ∃ B, (M.genInProof_3 𝒰).app ι B = A :=
    (M.rangeIff_4 𝒰).symm
  refine ⟨fun ι _ => r.2 ⟨⊥, (M.genInProof_3 𝒰).appEqBot⟩, fun _ a _ b => ?_, fun _ a _ b => ?_,
    fun t _ a => ?_, fun t _ b => ?_⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.genInProof_3 𝒰).appIdentity A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.genInProof_3 𝒰).appIdentity_3 A B⟩
  · obtain ⟨A, rfl⟩ := r.1 a
    exact r.2 ⟨_, (M.genInProof_3 𝒰).app_map t A⟩
  · obtain ⟨B, rfl⟩ := r.1 b
    exact r.2 ⟨_, (M.genInProof_3 𝒰).app_comap t B⟩

namespace SubmoduleSystem.ClosedImpl
variable {M : SubmoduleSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleSystem.ClosedImpl 𝒲)
include c
private theorem topMembership_8 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
private theorem submoduleSystemMembership_9 {ι J : Type} [Fintype ι] [Fintype J] {A : J → M.Sub ι}
    (h : ∀ j, A j ∈ 𝒲 ι) :
    SubmoduleSystem.Sub.pi A ∈ 𝒲 (ι × J) := by
  rw [SubmoduleSystem.Sub.subEqUniv]
  exact Finset.inf_induction (p := (· ∈ 𝒲 (ι × J))) (topMembership_8 c _) (fun _ a _ b => c.inf _ a _ b)
    fun j _ => c.comap _ _ (h j)
private def iffLinearIndependentSubmodule : Sublattice (M.Sub Unit) :=
  ⟨𝒲 Unit, fun _ a _ b => c.sup _ a _ b, fun _ a _ b => c.inf _ a _ b⟩
end SubmoduleSystem.ClosedImpl

namespace SubmoduleSystem.Sub
variable {M : SubmoduleSystem.{u} R} {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
open Classical in
private theorem swapEqSel {α β : Type} :
    (fun (p : β × α) (q : α × β) => if p = q.swap then (1 : R) else 0) = selImpl R Prod.swap :=
  funext fun p => funext fun q => by
    by_cases e : q = p.swap
    · subst e
      simp [selImpl]
    · simp [selImpl, e, show ¬p = q.swap from fun h => e (by rw [h, Prod.swap_swap])]
open Classical in
private theorem selIdentity_8 :
    (fun (i : ι) (p : ι × Unit) => if i = p.1 then (1 : R) else 0) = selImpl R fun i => (i, ()) :=
  funext fun i => funext fun p => by
    by_cases e : p = (i, ())
    · subst e
      simp [selImpl]
    · simp [selImpl, e, show ¬i = p.1 from fun h => e (Prod.ext h.symm rfl)]
private theorem iffAndCongrSwap {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  have e : S.rectProd T = pi (fun _ : κ => S) ⊓ (pi fun _ : ι => T).comap (selImpl R Prod.swap) := by
    rw [rectProd, swapEqSel]
  exact (Iff.of_eq (congrArg (fun A : M.Sub (ι × κ) => x ∈ A.1) e)).trans
    (Submodule.mem_inf.trans (and_congr submoduleSystemIff (comapSubmoduleIff_2.trans submoduleSystemIff)))
private theorem productSubmodulesIdentity_5 (V : κ → M.Sub Unit) (U : M.Sub Unit) :
    (pi fun i => V i ⊓ U) = pi V ⊓ U.pow (Unit × κ) := by
  rw [subIdentity_8 V fun _ => U]
  congr 1
  refine Sub.ext fun x => (submoduleSystemIff.trans ?_).trans aevalMemSubmodule_3.symm
  exact ⟨fun h p => h p.2, fun h j => h ((), j)⟩
open Classical in
theorem comapSubmoduleIdentity_47 (S : M.Sub ι) (T : M.Sub κ) :
    T.rectProd S = (S.rectProd T).comap fun (p : ι × κ) (q : κ × ι) => if p = q.swap then 1 else 0 := by
  rw [swapEqSel]
  exact Sub.ext fun x =>
    iffAndCongrSwap.trans (and_comm.trans ((comapSubmoduleIff_2 (f := Prod.swap)).trans iffAndCongrSwap).symm)
open Classical in
theorem singleIdentityEqComapSubmodule (S : M.Sub ι) (U : M.Sub Unit) :
    S.rectProd U = (S ⊓ U.pow ι).comap fun (i : ι) (p : ι × Unit) => if i = p.1 then 1 else 0 := by
  rw [selIdentity_8]
  refine Sub.ext fun x => iffAndCongrSwap.trans (Iff.trans ?_
    (comapSubmoduleIff_2.trans (Submodule.mem_inf.trans (and_congr Iff.rfl aevalMemSubmodule_3))).symm)
  exact ⟨fun h => ⟨h.1 (), fun i => h.2 i⟩, fun h => ⟨fun _ => h.1, fun i => h.2 i⟩⟩

end SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem comapSubmoduleSel_3 (e : κ ≃ ι) (X : M.Sub κ) :
    rank (M := M) (X.comap (selImpl R e)) = rank X := by
  classical
  have a : selImpl R e.symm * selImpl R e = 1 := by rw [selIdentity, e.self_comp_symm, oneIdentity_6]
  have b : selImpl R e * selImpl R e.symm = 1 := by rw [selIdentity, e.symm_comp_self, oneIdentity_6]
  rw [← SubmoduleSystem.Sub.comapSubmoduleIdentity a b]
  refine le_antisymm (subBound_3 _ X) ?_
  calc rank X = rank ((X.map (selImpl R e.symm)).map (selImpl R e)) := by rw [SubmoduleSystem.Sub.hIdentity, b, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ _ := subBound_3 _ _
private theorem singleIdentity_32 (S : M.Sub ι) (T : M.Sub κ) :
    rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [SubmoduleSystem.Sub.comapSubmoduleIdentity_47, SubmoduleSystem.Sub.swapEqSel]
  exact comapSubmoduleSel_3 (Equiv.prodComm ι κ) _
private theorem singleIdentitySubmoduleSystem (S : M.Sub ι) (U : M.Sub Unit) :
    rank (M := M) (S.rectProd U) = rank (M := M) (S ⊓ U.pow ι) := by
  rw [SubmoduleSystem.Sub.singleIdentityEqComapSubmodule, SubmoduleSystem.Sub.selIdentity_8]
  exact comapSubmoduleSel_3 (Equiv.prodPUnit ι).symm _
end FiniteMassSubmoduleSystem

def FiniteMassSubmoduleSystem.Indep (M : FiniteMassSubmoduleSystem.{u} R) (𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ], ∀ S ∈ 𝒲 ι, ∀ T ∈ matrixSub_16 κ,
    FiniteMassSubmoduleSystem.rank (M := M) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T

namespace FiniteMassSubmoduleSystem.Indep
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} {ι ι' κ : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ]
theorem symm (h : M.Indep 𝒲 matrixSub_16) : M.Indep matrixSub_16 𝒲 := by
  intro ι κ _ _ S hS T hT
  rw [← singleIdentity_32, h T hT S hS, mul_comm]
variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16)
include h c c'
theorem matrixSub_11 {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSub_16 Unit) :
    FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ U.pow ι) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank U := by
  rw [← singleIdentitySubmoduleSystem]
  exact h S hS U hU
private theorem leInfMonoIdentityEq {μ : Type} [Fintype μ] {A : M.Sub μ} (hA : A ∈ 𝒲 μ) {U : M.Sub Unit}
    (hU : U ∈ matrixSub_16 Unit) (t : Matrix ι μ R) : (A ⊓ U.pow μ).map t = A.map t ⊓ U.pow ι := by
  have le : (A ⊓ U.pow μ).map t ≤ A.map t ⊓ U.pow ι := by
    refine le_inf (SubmoduleSystem.Sub.monoIdentity t inf_le_left) fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
    have hx' := SubmoduleSystem.Sub.aevalMemSubmodule_3.1 (Submodule.mem_inf.1 hx).2
    refine SubmoduleSystem.Sub.aevalMemSubmodule_3.2 fun j => ?_
    have := U.1.sum_mem (t := Finset.univ) (f := fun m => t j m • fun _ : Unit => x m)
      fun m _ => U.1.smul_mem _ (hx' m)
    convert this using 1
    funext
    simp [arithmeticActionEqSum, Finset.sum_apply]
  refine aEqB_4 le (le_of_eq ?_)
  have e1 := rank_eq_rank_map_add_rank_inf_ker t (A ⊓ U.pow μ)
  have e2 := rank_eq_rank_map_add_rank_inf_ker t A
  rw [inf_right_comm, matrixSub_11 h c c' (c.inf A hA _ (c.comap t ⊥ (c.bot ι))) hU,
    matrixSub_11 h c c' hA hU] at e1
  rw [matrixSub_11 h c c' (c.map t A hA) hU]
  linear_combination e1 - FiniteMassSubmoduleSystem.rank U * e2
private theorem subBot : SublatticeBotTopIciData (SubmoduleSystem.ClosedImpl.iffLinearIndependentSubmodule c) (SubmoduleSystem.ClosedImpl.iffLinearIndependentSubmodule c') := by
  refine ⟨c.bot Unit, SubmoduleSystem.ClosedImpl.topMembership_8 c Unit, c'.bot Unit, SubmoduleSystem.ClosedImpl.topMembership_8 c' Unit,
    fun U hU V hV => ?_⟩
  have e : V.pow Unit = V :=
    SubmoduleSystem.Sub.ext fun x => SubmoduleSystem.Sub.aevalMemSubmodule_3.trans ⟨fun hx => hx (), fun hx _ => hx⟩
  simpa only [e, FiniteMassSubmoduleSystem.subCardEq] using matrixSub_11 h c c' hU hV
theorem submoduleSystemIdentity_22 (v : Matrix ι κ R) {V : κ → M.Sub Unit} (hV : ∀ i, V i ∈ 𝒲 Unit) {U : M.Sub Unit}
    (hU : U ∈ matrixSub_16 Unit) : SubmoduleSystem.Sub.isUnitGtElim v (fun i => V i ⊓ U) = SubmoduleSystem.Sub.isUnitGtElim v V ⊓ U.pow ι := by
  rw [SubmoduleSystem.Sub.subIdentity_17, SubmoduleSystem.Sub.subIdentity_17, SubmoduleSystem.Sub.productSubmodulesIdentity_5]
  exact leInfMonoIdentityEq h c c' (SubmoduleSystem.ClosedImpl.submoduleSystemMembership_9 c hV) hU _
variable {y y' z z' : M.F} (hm : M.mass = 1) (hy : ∀ a, y.step a ∈ 𝒲 Unit)
  (hz : ∀ a, z.step a ∈ matrixSub_16 Unit)
include hm hy hz
theorem prodIdentity_7 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ matrixSub_16 Unit) :
    L2Filtration.jointRankMeasure (y ⊞₂ z) (y' ⊞₂ z') = ((L2Filtration.jointRankMeasure y y').prod (L2Filtration.jointRankMeasure z z')).map fun p => p.1 + p.2 :=
  (subBot h c c').prodIdentity_7 hy hz hy' hz'
theorem distIdentity_29 (hy' : ∀ a, y'.step a ∈ 𝒲 Unit) (hz' : ∀ a, z'.step a ∈ matrixSub_16 Unit)
    (h0 : y.firstMoment = y'.firstMoment) : dist (y ⊞₂ z) (y' ⊞₂ z') ^ 2 = dist y y' ^ 2 + dist z z' ^ 2 :=
  (subBot h c c').distIdentity_29 hy hz hy' hz' hm h0
end FiniteMassSubmoduleSystem.Indep

theorem IndependentRanksMultiply.pEqZero {N : Type} [CoordinateAlphabet N] [DecidableEq N] {K : Type} [Field K]
    {M : FiniteMassSubmoduleSystem.{u} K} {Q : PartitionPath N → Prop} {F : PartitionPath N → M.F} (h : IndependentRanksMultiply Q F)
    {I I' : Finset N} (hd : Disjoint I I') :
    M.Indep (fun ι _ => {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I) ι S})
      fun ι _ => {S | SubmoduleSystem.GeneratedBy (stepSubspacesOn Q F I') ι S} := by
  intro ι κ _ _ S hS T hT
  exact h I I' hd S T hS hT

end ArithmeticProofFramework
