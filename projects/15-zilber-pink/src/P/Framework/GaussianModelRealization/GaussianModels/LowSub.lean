module
public import P.Framework.SubmoduleSystems.FiniteMassSystems.FiniteMassSubmoduleSystemLaxHom
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub

namespace FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem submoduleSystemSub_26 {J : Type} [Fintype J] (X : J → M.Sub ι) :
    rank (M := M) (SubmoduleSystem.Sub.pi X) = ∑ j, rank (X j) := submoduleSystemEqSum X

theorem comapSubmoduleSel_2 (e : κ ≃ ι) (X : M.Sub κ) : rank (M := M) (X.comap (selImpl R e)) = rank X := by
  have hm : (X.comap (selImpl R e)).map (selImpl R e) = X := SubmoduleSystem.Sub.ext fun y => by
    rw [selIff]
    have he : (y ∘ e.symm) ∘ e = y := funext fun k => congrArg y (e.symm_apply_apply k)
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ comapSubmoduleIff_2.1 hx, fun hy => ⟨_, comapSubmoduleIff_2.2
        (by rw [he]; exact hy), he⟩⟩
  have hk : (⊥ : M.Sub κ).comap (selImpl R e) = ⊥ := SubmoduleSystem.Sub.ext fun x => by
    rw [comapSubmoduleIff_2, subEqBot_3, subEqBot_3, Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i), fun h => by subst h; rfl⟩
  rw [rank_eq_rank_map_add_rank_inf_ker (selImpl R e) (X.comap (selImpl R e)), hm, hk, inf_bot_eq, rank_bot, add_zero]

namespace SubAntiAntitoneCastSuccLeSuccData
variable (C : M.SubAntiAntitoneCastSuccLeSuccData)

abbrev up (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleSystem.Sub.pow ι (C.c j.castSucc)
abbrev low (ι : Type) [Fintype ι] (j : Fin C.n) : M.Sub ι := SubmoduleSystem.Sub.pow ι (C.c j.succ)
theorem lowBound_8 (j : Fin C.n) : C.low ι j ≤ C.up ι j := spanBound_2 (C.anti j.castSucc_le_succ)

def oneLeValuation (j : Fin C.n) (S : M.Sub ι) : M.Sub ι := S ⊓ C.up ι j ⊔ C.low ι j
theorem lowBound_4 (j : Fin C.n) (S : M.Sub ι) : C.low ι j ≤ C.oneLeValuation j S := le_sup_right
theorem supLeInfLeRightLe (j : Fin C.n) (S : M.Sub ι) : C.oneLeValuation j S ≤ C.up ι j := sup_le inf_le_right (C.lowBound_8 j)
theorem cellBound (j : Fin C.n) {S S' : M.Sub ι} (h : S ≤ S') : C.oneLeValuation j S ≤ C.oneLeValuation j S' := sup_le_sup_right (inf_le_inf_right _ h) _
theorem sIdentity_28 {j : Fin C.n} {S : M.Sub ι} (h : C.low ι j ≤ S) (h' : S ≤ C.up ι j) : C.oneLeValuation j S = S := by rw [oneLeValuation, inf_eq_left.2 h', sup_eq_left.2 h]
theorem sIdentityLowBoundEq (j : Fin C.n) (S : M.Sub ι) : C.oneLeValuation j (C.oneLeValuation j S) = C.oneLeValuation j S := C.sIdentity_28 (C.lowBound_4 j S) (C.supLeInfLeRightLe j S)
theorem infEqRightSupEqLeftEq {j : Fin C.n} {S : M.Sub ι} (h : C.up ι j ≤ S) : C.oneLeValuation j S = C.up ι j := by rw [oneLeValuation, inf_eq_right.2 h, sup_eq_left.2 (C.lowBound_8 j)]
theorem lowIdentity_14 {j : Fin C.n} {S : M.Sub ι} (h : S ≤ C.low ι j) : C.oneLeValuation j S = C.low ι j := by rw [oneLeValuation, sup_eq_right.2 (inf_le_left.trans h)]
theorem cellEqFIff (j : Fin C.n) (S : M.Sub ι) :
    rank (C.oneLeValuation j S) - rank (C.low ι j) = rank (S ⊓ C.up ι j) - rank (S ⊓ C.low ι j) := by
  have := rank_sup_add_rank_inf (S ⊓ C.up ι j) (C.low ι j)
  rw [inf_assoc, inf_eq_right.2 (C.lowBound_8 j)] at this
  rw [oneLeValuation]; linarith

abbrev supportLeUniv : Type u := (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc).1
def idealInclusion (ι : Type) : (ι → C.supportLeUniv) →ₗ[R] (ι → C.grImpl.W) :=
  LinearMap.compLeft ((SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ).1.comap (Submodule.subtype _)).mkQ ι
def detEqFromCols (ι : Type) (j : Fin C.n) : (ι → C.supportLeUniv) →ₗ[R] (ι → M.W) where
  toFun x i := (x i).1 ((), j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem surjectiveComap : Function.Surjective (C.idealInclusion ι) := fun y => by
  choose x hx using fun i => Submodule.mkQ_surjective _ (y i)
  exact ⟨x, funext hx⟩
theorem rangeIdentityIdealInclusionMem (x : ι → C.supportLeUniv) (j : Fin C.n) : C.detEqFromCols ι j x ∈ (C.up ι j).1 := aevalMemSubmodule_3.2 fun i => submoduleSystemIff.1 (x i).2 j
theorem rangeIdentity (y : Fin C.n → ι → M.W) (hy : ∀ j, y j ∈ (C.up ι j).1) : ∃ x, ∀ j, C.detEqFromCols ι j x = y j := ⟨fun i => ⟨fun p => y p.2 i, submoduleSystemIff.2 fun j => aevalMemSubmodule_3.1 (hy j) i⟩, fun _ => rfl⟩
theorem idealInclusionIffLow (x x' : ι → C.supportLeUniv) :
    C.idealInclusion ι x = C.idealInclusion ι x' ↔ ∀ j, C.detEqFromCols ι j x - C.detEqFromCols ι j x' ∈ (C.low ι j).1 := by
  constructor
  · intro h j
    refine aevalMemSubmodule_3.2 fun i => ?_
    have e : Submodule.Quotient.mk (p := (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.succ).1.comap
        (Submodule.subtype _))
      (x i) = Submodule.Quotient.mk (x' i) := congrFun h i
    have e' := (Submodule.Quotient.eq _).1 e
    exact submoduleSystemIff.1 e' j
  · intro h
    funext i
    exact (Submodule.Quotient.eq _).2 (submoduleSystemIff.2 fun j => aevalMemSubmodule_3.1 (h j) i)
omit [Fintype κ] in
theorem idealInclusionEqArithmeticAction (t : Matrix κ ι R) (x : ι → C.supportLeUniv) : C.idealInclusion κ (arithmeticAction C.supportLeUniv t x) = arithmeticAction C.grImpl.W t (C.idealInclusion ι x) := by
  funext k
  change Submodule.Quotient.mk (arithmeticAction C.supportLeUniv t x k) = ∑ i, t k i • Submodule.Quotient.mk (x i)
  rw [arithmeticActionEqSum, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]
omit [Fintype κ] in
theorem arithmeticActionIdentity_90 (t : Matrix κ ι R) (j : Fin C.n) (x : ι → C.supportLeUniv) :
    C.detEqFromCols κ j (arithmeticAction C.supportLeUniv t x) = arithmeticAction M.W t (C.detEqFromCols ι j x) := by
  funext k; simp [detEqFromCols, arithmeticActionEqSum, Finset.sum_apply]

def submoduleInProof_402 (S : Fin C.n → M.Sub ι) : Submodule R (ι → C.grImpl.W) :=
  (⨅ j, (C.oneLeValuation j (S j)).1.comap (C.detEqFromCols ι j)).map (C.idealInclusion ι)
theorem idealInclusionIff_2 (S : Fin C.n → M.Sub ι) (x : ι → C.supportLeUniv) :
    C.idealInclusion ι x ∈ C.submoduleInProof_402 S ↔ ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 := by
  refine ⟨fun ⟨y, hy, e⟩ j => ?_, fun h => ⟨x, (Submodule.mem_iInf _).2 fun j =>
      Submodule.mem_comap.2 (h j), rfl⟩⟩
  have hy := Submodule.mem_comap.1 ((Submodule.mem_iInf _).1 hy j)
  have := (C.oneLeValuation j (S j)).1.sub_mem hy (C.lowBound_4 j (S j) ((C.idealInclusionIffLow y x).1 e j))
  simpa only [sub_sub_cancel] using this
def comapDistinct (ι : Type) : ι × Fin C.n ≃ ι × Unit × Fin C.n where
  toFun p := (p.1, (), p.2)
  invFun p := (p.1, p.2.2)
theorem submoduleSystemIdentity_45 (S : Fin C.n → M.Sub ι) : SubmoduleSystem.submoduleInProof_129 _ _ (C.submoduleInProof_402 S) =
    ((SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (S j)).comap (selImpl R (C.comapDistinct ι))).1 := by
  ext x
  rw [comapSubmoduleIff_2, submoduleSystemIff]
  constructor
  · rintro ⟨h, hx⟩ j
    exact (C.idealInclusionIff_2 S fun i => ⟨_, h i⟩).1 hx j
  · intro h
    have hu : ∀ i, (fun k => x (i, k)) ∈ (SubmoduleSystem.Sub.pi fun j : Fin C.n => C.c j.castSucc).1 := fun i =>
      submoduleSystemIff.2 fun j => aevalMemSubmodule_3.1 (C.supLeInfLeRightLe j (S j) (h j)) i
    exact ⟨hu, (C.idealInclusionIff_2 S fun i => ⟨_, hu i⟩).2 h⟩
theorem submoduleMembership_80 (S : Fin C.n → M.Sub ι) : C.submoduleInProof_402 S ∈ C.grImpl.D ι := by
  have := ((SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (S j)).comap (selImpl R (C.comapDistinct ι))).2
  rw [← C.submoduleSystemIdentity_45] at this
  exact this
def framePre (S : Fin C.n → M.Sub ι) : C.grImpl.Sub ι := ⟨C.submoduleInProof_402 S, C.submoduleMembership_80 S⟩
theorem framePreIffMul {S : Fin C.n → M.Sub ι} {x : ι → C.supportLeUniv} :
    C.idealInclusion ι x ∈ (C.framePre S).1 ↔ ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 := C.idealInclusionIff_2 S x
theorem aLeB_21 {A B : C.grImpl.Sub ι} (h : ∀ x, C.idealInclusion ι x ∈ A.1 → C.idealInclusion ι x ∈ B.1) : A ≤ B := fun y hy => by
  obtain ⟨x, rfl⟩ := C.surjectiveComap y
  exact h x hy
theorem gIdentity_6 {A B : C.grImpl.Sub ι} (h : ∀ x, C.idealInclusion ι x ∈ A.1 ↔ C.idealInclusion ι x ∈ B.1) : A = B := le_antisymm (C.aLeB_21 fun x => (h x).1) (C.aLeB_21 fun x => (h x).2)

theorem framePreBound {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.oneLeValuation j (S j) ≤ C.oneLeValuation j (S' j)) :
    C.framePre S ≤ C.framePre S' := C.aLeB_21 fun _ hx => C.framePreIffMul.2 fun j => h j (C.framePreIffMul.1 hx j)
theorem framePreIdentity_9 {S S' : Fin C.n → M.Sub ι} (h : ∀ j, C.oneLeValuation j (S j) = C.oneLeValuation j (S' j)) :
    C.framePre S = C.framePre S' := le_antisymm (C.framePreBound fun j => (h j).le) (C.framePreBound fun j => (h j).ge)
theorem framePreIdentity_7 (S : Fin C.n → M.Sub ι) : C.framePre (fun j => C.oneLeValuation j (S j)) = C.framePre S := C.framePreIdentity_9 fun j => C.sIdentityLowBoundEq j (S j)
theorem framePreEqTop {S : Fin C.n → M.Sub ι} (h : ∀ j, C.up ι j ≤ S j) : C.framePre S = ⊤ := top_le_iff.1 <| C.aLeB_21 fun x _ => C.framePreIffMul.2 fun j => by
  rw [C.infEqRightSupEqLeftEq (h j)]; exact C.rangeIdentityIdealInclusionMem x j
theorem framePreEqBot {S : Fin C.n → M.Sub ι} (h : ∀ j, S j ≤ C.low ι j) : C.framePre S = ⊥ := le_bot_iff.1 <| C.aLeB_21 fun x hx => by
  have e := (C.idealInclusionIffLow x 0).2 fun j => by
    rw [map_zero, sub_zero, ← C.lowIdentity_14 (h j)]; exact C.framePreIffMul.1 hx j
  show C.idealInclusion ι x ∈ (⊥ : Submodule R _)
  rw [e, map_zero]; exact zero_mem _

private theorem liftEqSubmoduleSystem (S : Fin C.n → M.Sub ι) :
    CompleteMeasuredSubmoduleSystem.lift (C.framePre S) = (SubmoduleSystem.Sub.pi fun j => C.oneLeValuation j (S j)).comap (selImpl R (C.comapDistinct ι)) :=
  Subtype.ext (C.submoduleSystemIdentity_45 S)
private theorem liftFramePre (S : Fin C.n → M.Sub ι) :
    rank (M := M) (CompleteMeasuredSubmoduleSystem.lift (C.framePre S)) = ∑ j, rank (C.oneLeValuation j (S j)) := by
  rw [C.liftEqSubmoduleSystem, comapSubmoduleSel_2, submoduleSystemSub_26]

theorem framePreIdentity_2 (S : M.Sub ι) : C.subInProof_32 ι S = C.framePre fun _ => S := by
  refine CompleteMeasuredSubmoduleSystem.injectiveGtCommute ((SubmoduleSystem.Sub.ext fun x => ?_).trans (C.liftEqSubmoduleSystem _).symm)
  rw [C.liftIffSubmoduleSystem, comapSubmoduleIff_2, submoduleSystemIff]
  exact Iff.rfl

theorem framePreLow (S : Fin C.n → M.Sub ι) :
    rank (M := C.grImpl) (C.framePre S) = ∑ j, (rank (C.oneLeValuation j (S j)) - rank (C.low ι j)) := by
  have hl : ∀ j, C.oneLeValuation j ⊥ = C.low ι j := fun j => C.lowIdentity_14 bot_le
  have h0 : rank (M := M) (CompleteMeasuredSubmoduleSystem.lift (⊥ : C.grImpl.Sub ι)) = ∑ j, rank (C.low ι j) := by
    rw [← C.framePreEqBot (S := fun _ => ⊥) fun _ => bot_le, C.liftFramePre]; simp only [hl]
  have h1 : rank (M := C.grImpl) (C.framePre S) = (M.rel (CompleteMeasuredSubmoduleSystem.lift (C.framePre S)) (CompleteMeasuredSubmoduleSystem.lift (⊥ : C.grImpl.Sub
      ι))).toReal := by
    exact (CompleteMeasuredSubmoduleSystem.relIdentity_19 (C.framePre S)).trans
      (congrArg (fun X => (M.rel (CompleteMeasuredSubmoduleSystem.lift (C.framePre S)) X).toReal) CompleteMeasuredSubmoduleSystem.liftEqSucc.symm)
  have e : rank (M := M) (CompleteMeasuredSubmoduleSystem.lift (C.framePre S)) =
      (M.rel (CompleteMeasuredSubmoduleSystem.lift (C.framePre S)) (CompleteMeasuredSubmoduleSystem.lift (⊥ : C.grImpl.Sub ι))).toReal + rank (M := M) (CompleteMeasuredSubmoduleSystem.lift (⊥
          : C.grImpl.Sub ι)) := by
    rw [rank, rank, M.rel_add bot_le (CompleteMeasuredSubmoduleSystem.liftIff.2 (bot_le : ⊥ ≤ C.framePre S)),
      ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _)]
  rw [Finset.sum_sub_distrib, ← C.liftFramePre]; linarith

theorem framePreIdentity (S S' : Fin C.n → M.Sub ι) :
    C.framePre S ⊓ C.framePre S' = C.framePre fun j => C.oneLeValuation j (S j) ⊓ C.oneLeValuation j (S' j) := C.gIdentity_6 fun x => by
  rw [subMatrixEq, Submodule.mem_inf, C.framePreIffMul, C.framePreIffMul, C.framePreIffMul, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [C.sIdentity_28 (le_inf (C.lowBound_4 j _) (C.lowBound_4 j _)) (inf_le_left.trans
      (C.supLeInfLeRightLe j _)),
    subMatrixEq, Submodule.mem_inf]

theorem framePreIdentity_5 (S S' : Fin C.n → M.Sub ι) :
    C.framePre S ⊔ C.framePre S' = C.framePre fun j => C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j) := by
  have hc : ∀ j, C.oneLeValuation j (C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S' j)) = C.oneLeValuation j (S j) ⊔ C.oneLeValuation j (S'
      j) := fun j =>
    C.sIdentity_28 (le_sup_of_le_left (C.lowBound_4 j _)) (sup_le (C.supLeInfLeRightLe j _)
        (C.supLeInfLeRightLe j _))
  refine le_antisymm (sup_le (C.framePreBound fun j => ?_) (C.framePreBound fun j => ?_)) (C.aLeB_21
      fun x hx => ?_)
  · rw [hc]; exact le_sup_left
  · rw [hc]; exact le_sup_right
  have hx' : ∀ j, C.detEqFromCols ι j x ∈ (C.oneLeValuation j (S j)).1 ⊔ (C.oneLeValuation j (S' j)).1 := fun j => by
    rw [← subMatrixEq_2, ← hc]; exact C.framePreIffMul.1 hx j
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (hx' j)
  obtain ⟨y, hy⟩ := C.rangeIdentity a fun j => C.supLeInfLeRightLe j _ (ha j)
  obtain ⟨z, hz⟩ := C.rangeIdentity b fun j => C.supLeInfLeRightLe j _ (hb j)
  have : C.idealInclusion ι x = C.idealInclusion ι (y + z) := (C.idealInclusionIffLow _ _).2 fun j => by
    rw [map_add, hy, hz, e, sub_self]; exact zero_mem _
  rw [this, map_add, subMatrixEq_2]
  exact Submodule.add_mem_sup (C.framePreIffMul.2 fun j => by rw [hy]; exact ha j)
    (C.framePreIffMul.2 fun j => by rw [hz]; exact hb j)

theorem framePreIdentity_6 (t : Matrix κ ι R) (S : Fin C.n → M.Sub ι) :
    (C.framePre S).map t = C.framePre fun j => (S j ⊓ C.up ι j).map t := by
  have hc : ∀ j, C.oneLeValuation j ((S j ⊓ C.up ι j).map t) = (S j ⊓ C.up ι
      j).map t ⊔ C.low κ j := fun j => by
    rw [oneLeValuation, inf_eq_left.2 ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t _))]
  refine C.gIdentity_6 fun y => ⟨fun ⟨z, hz, e⟩ => ?_, fun hy => ?_⟩
  · obtain ⟨x, rfl⟩ := C.surjectiveComap z
    rw [← C.idealInclusionEqArithmeticAction, C.idealInclusionIffLow] at e
    refine C.framePreIffMul.2 fun j => ?_
    rw [hc]
    have le : (C.oneLeValuation j (S j)).map t ≤ (S j ⊓ C.up ι j).map t ⊔ C.low κ j := by
      rw [oneLeValuation, SubmoduleSystem.Sub.subDirectSumSubmodules]; exact sup_le_sup_left (arithmeticActionSumMemLe t _) _
    have h1 : C.detEqFromCols κ j (arithmeticAction C.supportLeUniv t x) ∈ ((S j ⊓ C.up ι j).map t ⊔ C.low κ j).1 := by
      rw [C.arithmeticActionIdentity_90]; exact le ⟨_, C.framePreIffMul.1 hz j, rfl⟩
    have := Submodule.sub_mem _ h1 ((le_sup_right : C.low κ j ≤ _) (e j))
    simpa only [sub_sub_cancel] using this
  · have hy' : ∀ j, C.detEqFromCols κ j y ∈ ((S j ⊓ C.up ι j).map t).1 ⊔ (C.low κ j).1 := fun j => by
      rw [← subMatrixEq_2, ← hc]; exact C.framePreIffMul.1 hy j
    choose a ha b hb e using fun j => Submodule.mem_sup.1 (hy' j)
    choose w hw vAddRingChar using fun j => Submodule.mem_map.1 (ha j)
    obtain ⟨x, hx⟩ := C.rangeIdentity w fun j => (inf_le_right : S j ⊓ C.up ι j ≤ _) (hw j)
    refine ⟨C.idealInclusion ι x, C.framePreIffMul.2 fun j => ?_, ?_⟩
    · rw [hx]; exact (le_sup_left : S j ⊓ C.up ι j ≤ C.oneLeValuation j (S j)) (hw j)
    · rw [← C.idealInclusionEqArithmeticAction, C.idealInclusionIffLow]; intro j
      rw [C.arithmeticActionIdentity_90, hx, vAddRingChar, ← e, sub_add_cancel_left]; exact neg_mem (hb j)

theorem framePreIdentity_8 (t : Matrix κ ι R) (S : Fin C.n → M.Sub κ) :
    (C.framePre S).comap t = C.framePre fun j => (C.oneLeValuation j (S j)).comap t := by
  have hc : ∀ j, C.oneLeValuation j ((C.oneLeValuation j (S j)).comap t) = (C.oneLeValuation j (S
      j)).comap t ⊓ C.up ι j := fun j =>
    sup_eq_left.2 (le_inf (comapSubmoduleIff.1 ((arithmeticActionSumMemLe t _).trans (C.lowBound_4 j _))) (C.lowBound_8
        j))
  refine C.gIdentity_6 fun x => ?_
  rw [submoduleSystemIffArithmeticAction, ← C.idealInclusionEqArithmeticAction, C.framePreIffMul, C.framePreIffMul]
  refine forall_congr' fun j => ?_
  rw [hc, subMatrixEq, Submodule.mem_inf, C.arithmeticActionIdentity_90]
  exact ⟨fun h => ⟨h, C.rangeIdentityIdealInclusionMem x j⟩, fun h => h.1⟩

theorem directSumSubmodulesIdentity_24 (j : Fin C.n) (S : M.Sub ι) (T : M.Sub κ) :
    C.oneLeValuation j (S.directSum T) = (C.oneLeValuation j S).directSum (C.oneLeValuation j T) := by
  simp only [oneLeValuation, up, low, SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, SubmoduleSystem.Sub.directSumSubmodulesIdentity_3, SubmoduleSystem.Sub.directSumSubmodulesIdentity_5]

def mapLeCellBound : LaxHom M C.grImpl where
  app ι _ := C.subInProof_32 ι
  rank_app ι _ := (C.submoduleSystemIff_2 ι).choose_spec.1
  app_top ι _ := (C.submoduleSystemIff_2 ι).choose_spec.2.1
  map_le t A := by
    rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_6]
    exact C.framePreBound fun j => C.cellBound j (monoIdentity t inf_le_left)
  le_comap t B := by
    rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_8]
    refine C.framePreBound fun j => ?_
    refine sup_le (le_sup_of_le_left (le_inf (comapSubmoduleIff.1 ?_) inf_le_right)) le_sup_right
    exact le_sup_of_le_left (le_inf ((monoIdentity t inf_le_left).trans (comapSubmoduleLeB t B))
      ((monoIdentity t inf_le_right).trans (arithmeticActionSumMemLe t _)))
  app_directSum A B := C.gIdentity_6 fun x => by
    rw [framePreIdentity_2, framePreIdentity_2, framePreIdentity_2, directSumSubmodulesIffInl, framePreIffMul]
    simp only [directSumSubmodulesIdentity_24, directSumSubmodulesIffInl, forall_and]
    exact and_congr (C.framePreIffMul (x := fun i => x (.inl i))).symm (C.framePreIffMul (x := fun i => x
        (.inr i))).symm

theorem botLe (S : M.Sub ι) : rank (M := C.grImpl) (C.subInProof_32 ι S) = rank S := (C.submoduleSystemIff_2 ι).choose_spec.1 S
theorem topIdentity_26 : C.subInProof_32 ι ⊤ = ⊤ := (C.submoduleSystemIff_2 ι).choose_spec.2.1
theorem botIdentity_25 : C.subInProof_32 ι ⊥ = ⊥ := by rw [framePreIdentity_2]; exact C.framePreEqBot fun _ => bot_le
theorem topIdentityBotLeEq : C.grImpl.mass = M.mass := by
  show rank (⊤ : C.grImpl.Sub Unit) = rank (⊤ : M.Sub Unit)
  rw [← C.topIdentity_26, C.botLe]

end SubAntiAntitoneCastSuccLeSuccData
end FiniteMassSubmoduleSystem
end ArithmeticProofFramework
