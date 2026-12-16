module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.TransitionMap

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace AppSubTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {R : Type} [CommRing R] {M N : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem submoduleSystemSub_31 {P : FiniteMassSubmoduleSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R}
    {s : Matrix ι κ R} (h : s * t = 1) : SubmoduleSystem.Sub.comap (M := P.toSubmoduleSystem) t ⊥ = ⊥ := by
  ext x
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, subEqBot_3, subEqBot_3, Submodule.mem_bot, Submodule.mem_bot]
  exact ⟨fun hx => by rw [← arithmeticActionEqEval (R := R) x, ← h, arithmeticActionIdentity, hx, map_zero], (· ▸ map_zero _)⟩

section LaxHom
variable (d : LaxHom M N)

theorem subSubmoduleSystemEq [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) :
    d.app κ (A.map t) = (d.app ι A).map t := by
  refine (aEqB_4 (d.map_le t A) ?_).symm
  rw [d.rank_app, subInfBotEq (submoduleSystemSub_31 (P := M) h),
    subInfBotEq (submoduleSystemSub_31 (P := N) h), d.rank_app]

theorem submoduleSystemIdentity_15 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.app (ι × J) (Sub.pi A) = Sub.pi fun j => d.app ι (A j) := by
  refine aEqB_4 ?_ (by simp only [submoduleSystemEqSum, d.rank_app, le_refl])
  rw [subEqUniv, subEqUniv]
  exact Finset.le_inf fun j _ =>
    ((d.app _).monotone (Finset.inf_le (Finset.mem_univ j))).trans (d.le_comap _ _)

end LaxHom

section leIffLe_2
variable {b a : M.Sub Unit} {h : b ≤ a}
def aevalEqZero_3 (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : M.Sub ι := transitionMapImpl (CompleteMeasuredSubmoduleSystem.lift X)

theorem aboveIdentity_2 (X Y : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 (X ⊓ Y) = aevalEqZero_3 X ⊓ aevalEqZero_3 Y :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank X Y)).trans (transitionMapIdentity_2 _ _)

theorem aboveIdentity (X Y : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 (X ⊔ Y) = aevalEqZero_3 X ⊔ aevalEqZero_3 Y :=
  (congrArg transitionMapImpl (CompleteMeasuredSubmoduleSystem.liftIdentity_3 X Y)).trans (transitionMapIdentity_3 _ _)

theorem subEqCastSucc : aevalEqZero_3 (⊤ : (M.relDistinctSubmoduleSystem b a h).Sub ι) = a.pow ι :=
  (congrArg transitionMapImpl CompleteMeasuredSubmoduleSystem.liftEqCastSucc).trans (transitionMapIdentity_5 a)

theorem aboveEqLow : aevalEqZero_3 (⊥ : (M.relDistinctSubmoduleSystem b a h).Sub ι) = b.pow ι :=
  (congrArg transitionMapImpl CompleteMeasuredSubmoduleSystem.liftEqSucc).trans (transitionMapIdentity_5 b)

theorem subIdentity_7 (t : Matrix κ ι R) (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) :
    aevalEqZero_3 (X.map t : (M.relDistinctSubmoduleSystem b a h).Sub κ) = (aevalEqZero_3 X).map t ⊔ b.pow κ :=
  (congrArg transitionMapImpl (AppSubTheory.liftIdentity t X)).trans (by rw [transitionMapIdentity_3, transitionMapIdentity, transitionMapIdentity_5]; rfl)

theorem comapIdentity_8 (t : Matrix κ ι R) (X : (M.relDistinctSubmoduleSystem b a h).Sub κ) :
    aevalEqZero_3 (X.comap t : (M.relDistinctSubmoduleSystem b a h).Sub ι) = (aevalEqZero_3 X).comap t ⊓ a.pow ι :=
  (congrArg transitionMapImpl (AppSubTheory.liftIdentity_6 t X)).trans (by rw [transitionMapIdentity_2, transitionMapIdentity_4, transitionMapIdentity_5]; rfl)

theorem leIffLeLiftIdentityLe_2 (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : b.pow ι ≤ aevalEqZero_3 X :=
  (transitionMapIdentity_5 b).ge.trans (transitionMapBound (liftBound_5 X))

theorem leIffLeLiftIdentityLe (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : aevalEqZero_3 X ≤ a.pow ι :=
  (transitionMapBound (liftBound_4 X)).trans (transitionMapIdentity_5 a).le

theorem subIdentity_47 (X : (M.relDistinctSubmoduleSystem b a h).Sub ι) : rank X = rank (aevalEqZero_3 X) - rank (M := M) (b.pow ι) :=
  (liftRelIdentityEq X).trans (by rw [aevalEqZero_3, ← transitionMapIdentity_5 b, AppSubTheory.tendstoBound_4, AppSubTheory.tendstoBound_4])

theorem symmApplyEqSubEq (S : M.Sub ι) : aevalEqZero_3 (subInProof_31 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι := by
  show transitionMapImpl (CompleteMeasuredSubmoduleSystem.lift (CompleteMeasuredSubmoduleSystem.finrankBound h (relDistinct _ _) (S.comap (selImpl R fun i => (i, ()))))) = _
  rw [CompleteMeasuredSubmoduleSystem.liftIdentity_4, transitionMapIdentity_3, transitionMapIdentity_2, transitionMapEqS, transitionMapIdentity_5, transitionMapIdentity_5]
end leIffLe_2

variable (C : M.SubAntiAntitoneCastSuccLeSuccData)
theorem coeffLeCard (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  C.anti (Fin.le_iff_val_le_val.2 (by simp))

def iteratedPreimage (S : M.Sub ι) (j : Fin C.n) : M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι

def lift (X : C.grImpl.Sub ι) : M.Sub (ι × Unit × Fin C.n) := CompleteMeasuredSubmoduleSystem.lift X

variable {C} in
theorem liftIff {X Y : C.grImpl.Sub ι} : lift C X ≤ lift C Y ↔ X ≤ Y := CompleteMeasuredSubmoduleSystem.liftIff

variable {C} in
theorem hom_extImpl {X Y : C.grImpl.Sub ι} (h : lift C X = lift C Y) : X = Y := CompleteMeasuredSubmoduleSystem.injectiveGtCommute h

theorem infinitePlaceEqFinrank (X Y : C.grImpl.Sub ι) : lift C (X ⊓ Y) = lift C X ⊓ lift C Y := CompleteMeasuredSubmoduleSystem.infinitePlaceEqFinrank X Y

theorem liftIdentity_3 (X Y : C.grImpl.Sub ι) : lift C (X ⊔ Y) = lift C X ⊔ lift C Y := CompleteMeasuredSubmoduleSystem.liftIdentity_3 X Y

theorem liftEqCastSucc : lift C (⊤ : C.grImpl.Sub ι) = detEqFromCols fun j : Fin C.n => (C.c j.castSucc).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqCastSucc.trans (subIdentity_29 _)

theorem liftEqSucc : lift C (⊥ : C.grImpl.Sub ι) = detEqFromCols fun j : Fin C.n => (C.c j.succ).pow ι :=
  CompleteMeasuredSubmoduleSystem.liftEqSucc.trans (subIdentity_29 _)

theorem liftIdentity_12 (S : M.Sub ι) : lift C (C.subInProof_32 ι S) = detEqFromCols (iteratedPreimage C S) := by
  ext x
  simp only [lift, SubAntiAntitoneCastSuccLeSuccData.liftIffSubmoduleSystem, iffIffSubSub, iteratedPreimage]

theorem sumIdentity_169 {X : C.grImpl.Sub ι} {Y : Fin C.n → M.Sub ι} (h : lift C X = detEqFromCols Y) :
    rank X = ∑ j, (rank (Y j) - rank (M := M) ((C.c j.succ).pow ι)) :=
  (liftRelIdentityEq X).trans (by
    rw [show CompleteMeasuredSubmoduleSystem.lift X = detEqFromCols Y from h, subIdentity_29, equivRefl_6, equivRefl_6, Finset.sum_sub_distrib])

theorem iteratedPreimageIdentity_4 (S T : M.Sub ι) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) =
    ∑ j, (rank (iteratedPreimage C S j ⊓ iteratedPreimage C T j) - rank (M := M) ((C.c j.succ).pow ι)) :=
  sumIdentity_169 C (by rw [infinitePlaceEqFinrank, liftIdentity_12, liftIdentity_12, ← subGt_2])

theorem mulOneAIdentityEq (S T : M.Sub ι) : rank (C.subInProof_32 ι S ⊓ C.subInProof_32 ι T) =
    ∑ j, rank (subInProof_31 (coeffLeCard C j) ι S ⊓ subInProof_31 (coeffLeCard C j) ι T) := by
  rw [iteratedPreimageIdentity_4]
  exact Finset.sum_congr rfl fun j _ => by
    rw [subIdentity_47, aboveIdentity_2, symmApplyEqSubEq, symmApplyEqSubEq]; rfl

theorem subEqApp {G : Type} [Group G] (a : FiniteMassSubmoduleSystem.ClosedAppSubAppData G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : FiniteMassSubmoduleSystem.ClosedAppSubAppData G C.grImpl, C.valueNonnegPolynomialLe.SubAppCondition_2 a b ∧
      ∀ g ι [Fintype ι] S, CompleteMeasuredSubmoduleSystem.lift ((b.hom g).app ι S) = (a.hom g).app _ (CompleteMeasuredSubmoduleSystem.lift S) := by
  have hP : ∀ g (f : Fin C.n → Fin (C.n + 1)), (a.hom g).app _ (Sub.pi fun j => C.c (f j)) =
      Sub.pi fun j => C.c (f j) := fun g f => by rw [Hom.appEqSub]; simp only [h]
  obtain ⟨b, hb⟩ := SubmoduleSystem.Action.tagEqMul a.toAction C.submoduleSystemBound (hP · _) (hP · _)
  refine ⟨⟨b, fun g ι _ S => (liftRelIdentityEq _).trans ((congrArg (· - _) ((congrArg rank (hb g ι S)).trans
    (a.logLeNatAbs g _ _))).trans (liftRelIdentityEq S).symm)⟩, fun g ι _ A => ?_, fun g ι _ S => hb g ι S⟩
  refine hom_extImpl ((liftIdentity_12 C _).trans (Eq.trans ?_
    ((congrArg ((a.hom g).app _) (liftIdentity_12 C A).symm).trans (hb g ι _).symm)))
  simp only [appIdentity_21, iteratedPreimage, Hom.appIdentity_3, Hom.appIdentity, Hom.appIdentity_11, h]
  rfl

theorem botLe (S : M.Sub ι) : rank (C.subInProof_32 ι S) = rank S := C.valueNonnegPolynomialLe.rank_app ι S

theorem isComplInProof_3 {X Y : M.Sub Unit} (h : IsCompl X Y)
    (hc : ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.subInProof_32 Unit X) (C.subInProof_32 Unit Y) := by
  have hcod : C.subInProof_32 Unit X ⊔ C.subInProof_32 Unit Y = ⊤ := by
    refine hom_extImpl ?_
    rw [liftIdentity_3, liftIdentity_12, liftIdentity_12, ← leAntisymmSupLeGt, liftEqCastSucc]
    refine congrArg detEqFromCols (funext fun j => ?_)
    simp only [iteratedPreimage, nIdentity]
    refine le_antisymm (by simp [coeffLeCard C j]) ((hc _).le.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_comm (C.c _) _ ▸ le_sup_left
  have e1 := rank_sup_add_rank_inf (M := C.grImpl) (C.subInProof_32 Unit X) (C.subInProof_32 Unit Y)
  have e2 := rank_sup_add_rank_inf (M := M) X Y
  rw [hcod, botLe, botLe, ← C.valueNonnegPolynomialLe.app_top Unit, C.valueNonnegPolynomialLe.rank_app] at e1
  rw [h.sup_eq_top, h.inf_eq_bot, FiniteMassSubmoduleSystem.rank_bot] at e2
  exact ⟨disjoint_iff.2 (aEqB_4 bot_le (by rw [FiniteMassSubmoduleSystem.rank_bot]; linarith)).symm,
    codisjoint_iff.2 hcod⟩

private theorem denseIdentity {L : Type*} [CompleteRankLattice L] (x : L2Filtration L) : Dense {a | x.rankMeasure {a} = 0} := by
  have : IsFiniteMeasure (L2Filtration.jointRankMeasure x x) := (L2Filtration.exists_jointRankMeasure x x).choose_spec.1
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := x.rankMeasure)
    (measurableSet_singleton (α := ℝ)) fun _ _ => Set.disjoint_singleton.2
  simpa [pos_iff_ne_zero, Set.compl_ofPred] using hc.dense_compl ℝ

theorem stepCondition_8 {n n' : M.F} (h : L2Filtration.IsOpposite n n') (hc : ∀ j, L2Filtration.PairingsCancelAt n n' (C.c j)) :
    L2Filtration.IsOpposite (C.stepCondition_4 n) (C.stepCondition_4 n') := by
  refine L2Filtration.matrixInProof_166 (denseIdentity n) fun a ha => ?_
  simp only [SubAntiAntitoneCastSuccLeSuccData.stepCondition_4]
  exact isComplInProof_3 C (h.isComplLinearMap ha) fun j => (h.sEqStep_2 _).1 (hc j) a ha
end AppSubTheory

end ArithmeticProofFramework
