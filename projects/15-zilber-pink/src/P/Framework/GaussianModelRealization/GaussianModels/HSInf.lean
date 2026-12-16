module
public import P.Framework.GaussianModelRealization.GaussianModels.LowSub
public import P.Framework.GaussianModelRealization.GaussianModels.Closed

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem SubmoduleSystem.Sub.singleIdentityIff {M : SubmoduleSystem.{u} R} {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine Submodule.mem_inf.trans (and_congr submoduleSystemIff ?_)
  refine submoduleSystemIffArithmeticAction.trans (submoduleSystemIff.trans ?_)
  refine forall_congr' fun i => iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_))
  refine (arithmeticActionEqSum _ x (k, i)).trans ((Fintype.sum_eq_single (i, k) fun q hq => ?_).trans ?_)
  · have hNeInProof : (k, i) ≠ q.swap := fun e => hq (by rw [← Prod.swap_swap q, ← e]; rfl)
    simp [hNeInProof]
  · simp
private theorem singleIdentityBound_5 {M : SubmoduleSystem.{u} R} {S : M.Sub ι} {T : M.Sub κ} {U : M.Sub Unit}
    (h : S ≤ U.pow ι) : S.rectProd T ≤ U.pow (ι × κ) := fun _ hx =>
  aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (h ((singleIdentityIff.1 hx).1 p.2)) p.1

namespace SubmoduleSystem.ClosedImpl
variable {M : SubmoduleSystem.{u} R} {𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)} (c : SubmoduleSystem.ClosedImpl 𝒲)
include c
theorem coneInProof_10 (ι : Type) [Fintype ι] : ⊤ ∈ 𝒲 ι := by
  simpa using c.comap (0 : Matrix Unit ι R) ⊥ (c.bot Unit)
theorem comapLinearMap {U : M.Sub Unit} (h : U ∈ 𝒲 Unit) : U.pow ι ∈ 𝒲 ι := by
  rw [SubmoduleSystem.Sub.powEqENNReal]
  exact Finset.inf_induction (c.coneInProof_10 ι) (fun A hA B hB => c.inf A hA B hB) fun i _ => c.comap _ U
      h
end SubmoduleSystem.ClosedImpl

namespace FiniteMassSubmoduleSystem
variable {M : FiniteMassSubmoduleSystem.{u} R} {𝒲 matrixSub_16 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

namespace Indep
variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16)
include h c c'
theorem supLeInfLeInfRightEq {S S' : M.Sub ι} (hS : S ∈ 𝒲 ι) (hS' : S' ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSub_16 Unit) :
    (S ⊔ S') ⊓ U.pow ι = S ⊓ U.pow ι ⊔ S' ⊓ U.pow ι := by
  refine (aEqB_4 (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _
      le_sup_right)) ?_).symm
  have m := rank_sup_add_rank_inf (S ⊓ U.pow ι) (S' ⊓ U.pow ι)
  rw [inf_inf_inf_comm, inf_idem] at m
  linear_combination h.matrixSub_11 c c' (c.sup S hS S' hS') hU - m - h.matrixSub_11 c c' hS hU -
    h.matrixSub_11 c c' hS' hU + h.matrixSub_11 c c' (c.inf S hS S' hS') hU + rank U * rank_sup_add_rank_inf S S'
theorem leInfMonoIdentityEq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) {U : M.Sub Unit} (hU : U ∈ matrixSub_16 Unit) :
    S.map t ⊓ U.pow κ = (S ⊓ U.pow ι).map t := by
  refine (aEqB_4 (le_inf (monoIdentity t inf_le_left)
    ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t U))) ?_).symm
  have hK : S ⊓ SubmoduleSystem.Sub.comap t ⊥ ∈ 𝒲 ι := c.inf _ hS _ (c.comap t ⊥ (c.bot κ))
  have e := rank_eq_rank_map_add_rank_inf_ker t (S ⊓ U.pow ι)
  rw [inf_right_comm] at e
  linear_combination h.matrixSub_11 c c' (c.map t S hS) hU + e - h.matrixSub_11 c c' hS hU +
    h.matrixSub_11 c c' hK hU - rank U * rank_eq_rank_map_add_rank_inf_ker t S
end Indep
theorem comapSubmoduleEqSub_5 (t : Matrix κ ι R) (B : M.Sub κ) : rank (M := M) (B.comap t) =
    rank (M := M) ((⊤ : M.Sub ι).map t ⊓ B) + (rank (⊤ : M.Sub ι) - rank (M := M) ((⊤ : M.Sub ι).map t))
             := by
  have e1 := rank_eq_rank_map_add_rank_inf_ker t (B.comap t)
  have e2 := rank_eq_rank_map_add_rank_inf_ker t (⊤ : M.Sub ι)
  rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_eq_right.2 (monotoneSetoid t bot_le)] at e1
  rw [top_inf_eq] at e2
  linarith

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

def subInProof_113 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.grImpl.Sub ι) :=
  {X | ∃ S : Fin C.n → M.Sub ι, (∀ j, S j ∈ 𝒲 ι) ∧ X = C.framePre S}
def subInProof_118 (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (ι : Type) [Fintype ι] : Set (C.grImpl.Sub ι) :=
  {X | ∃ S ∈ 𝒲 ι, X = C.subInProof_32 ι S}

variable {C}
theorem stepMembership_3 (c : SubmoduleSystem.ClosedImpl 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) (j : Fin C.n) {S : M.Sub ι} (hS : S ∈ 𝒲 ι) :
    C.oneLeValuation j S ∈ 𝒲 ι :=
  c.sup _ (c.inf _ hS _ (c.comapLinearMap (hC _))) _ (c.comapLinearMap (hC _))

theorem submoduleSystemClosed_2 (c : SubmoduleSystem.ClosedImpl 𝒲) (hC : ∀ j, C.c j ∈ 𝒲 Unit) : SubmoduleSystem.ClosedImpl (C.subInProof_113 𝒲) where
  bot ι _ := ⟨fun _ => ⊥, fun _ => c.bot ι, (C.framePreEqBot fun _ => bot_le).symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.inf _ (stepMembership_3 c hC j (hS j)) _ (stepMembership_3 c hC j (hS' j)), C.framePreIdentity S
        S'⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, fun j => c.sup _ (stepMembership_3 c hC j (hS j)) _ (stepMembership_3 c hC j (hS' j)), C.framePreIdentity_5 S
        S'⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.map t _ (c.inf _ (hS j) _ (c.comapLinearMap (hC _))), C.framePreIdentity_6 t S⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, fun j => c.comap t _ (stepMembership_3 c hC j (hS j)), C.framePreIdentity_8 t S⟩
private theorem lowIdentity_27 {j : Fin C.n} {Z : M.Sub ι} (h : Z ≤ C.up ι j) : C.oneLeValuation j Z = Z ⊔ C.low ι j := by
  rw [oneLeValuation, inf_eq_left.2 h]
theorem singleIdentityIdentity_8 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.oneLeValuation j S).rectProd (C.oneLeValuation j T) = (C.oneLeValuation j S).rectProd T ⊔ C.low (ι × κ) j := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) fun x hx => ?_)
  · obtain ⟨hcol, mulLeAdd⟩ := singleIdentityIff.1 hx
    choose a ha b hb e using fun i => Submodule.mem_sup.1 (mulLeAdd i)
    refine Submodule.mem_sup.2 ⟨fun p => a p.1 p.2,
      singleIdentityIff.2 ⟨fun k => ?_, fun i => (Submodule.mem_inf.1 (ha i)).1⟩, fun p => b p.1 p.2,
      aevalMemSubmodule_3.2 fun p => aevalMemSubmodule_3.1 (hb p.1) p.2, funext fun p => congrFun (e p.1) p.2⟩
    have hk : (fun i => a i k) = (fun i => x (i, k)) - fun i => b i k :=
      funext fun i => eq_sub_of_add_eq (congrFun (e i) k)
    exact hk ▸ sub_mem (hcol k) (C.lowBound_4 j S (aevalMemSubmodule_3.2 fun i => aevalMemSubmodule_3.1 (hb i) k))
  · obtain ⟨hcol, mulLeAdd⟩ := singleIdentityIff.1 hx
    have hupImpl : x ∈ (C.up (ι × κ) j).1 := singleIdentityBound_5 (C.supLeInfLeRightLe j S) hx
    exact singleIdentityIff.2 ⟨hcol, fun i => (le_sup_left : T ⊓ C.up κ j ≤ C.oneLeValuation j T)
      (Submodule.mem_inf.2 ⟨mulLeAdd i, aevalMemSubmodule_3.2 fun k => aevalMemSubmodule_3.1 hupImpl (i, k)⟩)⟩
  · exact singleIdentityIff.2 ⟨fun k => C.lowBound_4 j S (aevalMemSubmodule_3.2 fun i => aevalMemSubmodule_3.1 hx (i, k)),
      fun i => C.lowBound_4 j T (aevalMemSubmodule_3.2 fun k => aevalMemSubmodule_3.1 hx (i, k))⟩
theorem singleIdentityEqLow (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    (C.oneLeValuation j S).rectProd T ⊓ C.low (ι × κ) j = (C.low ι j).rectProd T := by
  refine le_antisymm (fun x hx => ?_) (le_inf (fun x hx => ?_) (singleIdentityBound_5 le_rfl))
  · obtain ⟨hx, hl⟩ := Submodule.mem_inf.1 hx
    exact singleIdentityIff.2 ⟨fun k => aevalMemSubmodule_3.2 fun i => aevalMemSubmodule_3.1 hl (i, k), (singleIdentityIff.1 hx).2⟩
  · obtain ⟨hcol, mulLeAdd⟩ := singleIdentityIff.1 hx
    exact singleIdentityIff.2 ⟨fun k => C.lowBound_4 j S (hcol k), mulLeAdd⟩
theorem framePreIdentity_12 (S : Fin C.n → M.Sub ι) (T : M.Sub κ) :
    (C.framePre S).rectProd (C.subInProof_32 κ T) = C.framePre fun j => (C.oneLeValuation j (S j)).rectProd T := by
  have key : ∀ j, C.oneLeValuation j ((C.oneLeValuation j (S j)).rectProd T) = (C.oneLeValuation j (S j)).rectProd (C.oneLeValuation j T) := fun j
      => by
    rw [lowIdentity_27 (singleIdentityBound_5 (C.supLeInfLeRightLe j _)), singleIdentityIdentity_8]
  refine C.gIdentity_6 fun x => ?_
  rw [framePreIffMul, singleIdentityIff, framePreIdentity_2]
  simp only [key, singleIdentityIff]
  refine ⟨fun ⟨hc, hr⟩ j => ⟨fun k => (C.framePreIffMul (x := fun i => x (i, k))).1 (hc k) j,
      fun i => (C.framePreIffMul (S := fun _ => T) (x := fun k => x (i, k))).1 (hr i) j⟩, fun hx => ?_⟩
  exact ⟨fun k => (C.framePreIffMul (x := fun i => x (i, k))).2 fun j => (hx j).1 k,
    fun i => (C.framePreIffMul (S := fun _ => T) (x := fun k => x (i, k))).2 fun j => (hx j).2 i⟩
variable (h : M.Indep 𝒲 matrixSub_16) (c : SubmoduleSystem.ClosedImpl 𝒲) (c' : SubmoduleSystem.ClosedImpl matrixSub_16) (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include h c hC
theorem indepInProof_18 : C.grImpl.Indep (C.subInProof_113 𝒲) (C.subInProof_118 matrixSub_16) := by
  rintro ι κ _ _ _ ⟨S, hS, rfl⟩ _ ⟨T, hT, rfl⟩
  rw [framePreIdentity_12, framePreLow, framePreLow, C.botLe, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m := rank_sup_add_rank_inf ((C.oneLeValuation j (S j)).rectProd T) (C.low (ι × κ) j)
  rw [singleIdentityEqLow, h _ (stepMembership_3 c hC j (hS j)) _ hT, h _ (c.comapLinearMap (hC _)) _ hT] at m
  rw [lowIdentity_27 (singleIdentityBound_5 (C.supLeInfLeRightLe j _)), sub_mul]
  linarith
include c'
theorem indepHSEq {S S' : M.Sub ι} (hS : S ∈ matrixSub_16 ι) (hS' : S' ∈ matrixSub_16 ι) :
    C.subInProof_32 ι (S ⊔ S') = C.subInProof_32 ι S ⊔ C.subInProof_32 ι S' := by
  rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_2, framePreIdentity_5]
  refine C.framePreIdentity_9 fun j => ?_
  rw [C.sIdentity_28 (le_sup_of_le_left (C.lowBound_4 j S)) (sup_le (C.supLeInfLeRightLe j S)
      (C.supLeInfLeRightLe j S')),
    oneLeValuation, oneLeValuation, oneLeValuation, Indep.supLeInfLeInfRightEq h.symm c' c hS hS' (hC _), sup_sup_sup_comm, sup_idem]
theorem monotoneMapInfLeEq_2 {S S' : M.Sub ι} (hS : S ∈ matrixSub_16 ι) (hS' : S' ∈ matrixSub_16 ι) :
    C.subInProof_32 ι (S ⊓ S') = C.subInProof_32 ι S ⊓ C.subInProof_32 ι S' := by
  refine aEqB_4 ((C.subInProof_32 ι).monotone.map_inf_le S S') ?_
  have m1 := rank_sup_add_rank_inf (C.subInProof_32 ι S) (C.subInProof_32 ι S')
  rw [← indepHSEq h c c' hC hS hS', C.botLe, C.botLe, C.botLe] at m1
  rw [C.botLe]
  linarith [rank_sup_add_rank_inf S S']
theorem indepInfAssocEq (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ∈ matrixSub_16 ι) :
    C.subInProof_32 κ (S.map t) = (C.subInProof_32 ι S).map t := by
  rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_6]
  refine C.framePreIdentity_9 fun j => ?_
  rw [oneLeValuation, oneLeValuation, ← Indep.leInfMonoIdentityEq h.symm c' c t hS (hC _), inf_assoc, inf_idem]
theorem comapSubmoduleIdentity_84 (t : Matrix κ ι R) {S : M.Sub κ} (hS : S ∈ matrixSub_16 κ) :
    C.subInProof_32 ι (S.comap t) = (C.subInProof_32 κ S).comap t := by
  refine aEqB_4 (C.comapSubmoduleBound_4 t S) ?_
  have e2 : (⊤ : C.grImpl.Sub ι).map t = C.subInProof_32 κ ((⊤ : M.Sub ι).map t) := by
    rw [indepInfAssocEq h c c' hC t (c'.coneInProof_10 ι), C.topIdentity_26]
  have e1 : (⊤ : C.grImpl.Sub ι).map t ⊓ C.subInProof_32 κ S = C.subInProof_32 κ ((⊤ : M.Sub ι).map t ⊓ S) := by
    rw [e2, monotoneMapInfLeEq_2 h c c' hC (c'.map t ⊤ (c'.coneInProof_10 ι)) hS]
  have a1 := comapSubmoduleEqSub_5 (M := C.grImpl) t (C.subInProof_32 κ S)
  rw [e1, C.botLe, e2, C.botLe, ← C.topIdentity_26, C.botLe] at a1
  rw [C.botLe]
  linarith [comapSubmoduleEqSub_5 t S]
theorem submoduleSystemClosed : SubmoduleSystem.ClosedImpl (C.subInProof_118 matrixSub_16) where
  bot ι _ := ⟨⊥, c'.bot ι, C.botIdentity_25.symm⟩
  inf := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.inf _ hS _ hS', (monotoneMapInfLeEq_2 h c c' hC hS hS').symm⟩
  sup := by
    rintro ι _ _ ⟨S, hS, rfl⟩ _ ⟨S', hS', rfl⟩
    exact ⟨_, c'.sup _ hS _ hS', (indepHSEq h c c' hC hS hS').symm⟩
  map := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.map t _ hS, (indepInfAssocEq h c c' hC t hS).symm⟩
  comap := by
    rintro ι κ _ _ t _ ⟨S, hS, rfl⟩
    exact ⟨_, c'.comap t _ hS, (comapSubmoduleIdentity_84 h c c' hC t hS).symm⟩
theorem lowInfLeInfLeftLe (j : Fin C.n) {U V : M.Sub Unit} (hU : U ∈ 𝒲 Unit) (hV : V ∈ matrixSub_16 Unit) :
    C.oneLeValuation j U ⊓ C.oneLeValuation j V ≤ C.oneLeValuation j (U ⊓ V) := by
  have e := Indep.supLeInfLeInfRightEq h c c' (c.inf _ hU _ (c.comapLinearMap (hC j.castSucc))) (c.comapLinearMap (hC
      j.succ)) hV
  rw [SubmoduleSystem.Sub.nIdentity V] at e
  calc C.oneLeValuation j U ⊓ C.oneLeValuation j V ≤ C.oneLeValuation j U ⊓ (V ⊔ C.low Unit j) :=
        inf_le_inf_left _ (sup_le_sup_right inf_le_left _)
    _ = C.oneLeValuation j U ⊓ V ⊔ C.low Unit j := (inf_sup_assoc_of_le V (C.lowBound_4 j U)).symm
    _ = U ⊓ C.up Unit j ⊓ V ⊔ C.low Unit j ⊓ V ⊔ C.low Unit j := congrArg (· ⊔ C.low Unit j) e
    _ ≤ C.oneLeValuation j (U ⊓ V) := sup_le (sup_le (le_sup_of_le_left (le_of_eq (inf_right_comm _ _ _)))
        (inf_le_left.trans (C.lowBound_4 j _))) (C.lowBound_4 j _)
end SubAntiAntitoneCastSuccLeSuccData
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
