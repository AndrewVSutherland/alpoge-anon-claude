module

public import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
import P.Framework.SubmoduleSystems.FiniteMassSystems.Lift

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 ToOrderEmbeddingOfMapLEIffTheory
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem

structure DepSubalgebraEndDegreeDepData (T : ClosedSubmoduleSystem) (K : Type) [Field K] where
  M : FiniteMassSubmoduleSystem.{0} K
  mass : M.mass = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  hMem_5 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → FiniteMassSubmoduleSystem.rank (M := M) (ρ S) = T.localRank S
  hMem_16 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.subInProof 1 S) = ρ S
  hMem_7 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  matrixInProof_369 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (intMatrixCast K t)
  matrixInProof_553 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.subInProof 1 S ⊓ (T.subInProof 1 B).comap t) = ρ S ⊓ (ρ B).comap (intMatrixCast K t)
  hBBound_3 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.directSum B) = ((ρ S).directSum (ρ B) : M.Sub (ι ⊕ κ))

section hoInProof_2
variable {T : ClosedSubmoduleSystem} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def idealInclusion (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.subInProof 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem aboveIdentity_4 (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (idealInclusion l S) = T.subInProof 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.subInProof 1 S)).2 ⟨hSMem hS, le_sup_right, matrixGt_10 ho⟩
  have e : sSup {Y | l.above Y ≤ T.subInProof 1 S} = X :=
    le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 ((show l.above Y ≤ _ from hY).trans hX.ge))
      (le_sSup hX.le)
  exact (congrArg l.above e).trans hX
private def massIdealInclusion (l : Lift T K) : T.DepSubalgebraEndDegreeDepData K where
  M := l.M
  mass := l.eNNRealLeMetric
  ρ := idealInclusion l
  surj B := ⟨l.above B, l.zModIff B, l.aboveBound B,
    l.above.injective ((aboveIdentity_4 l (l.zModIff B) (l.aboveBound B)).trans (sIdentity_30 (l.lowBound B)))⟩
  hMem_5 S hS ho := by rw [l.logLeNatAbs, aboveIdentity_4 l hS ho, localRank, subInProof, T.relIdentity, localRank]
  hMem_16 S hS ho := l.above.injective <| by
    rw [aboveIdentity_4 l (hSMem hS) (matrixGt_10 ho), aboveIdentity_4 l hS ho]
    exact sIdentity_30 le_sup_right
  hMem_7 {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [aboveIdentity_4 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.aboveIdentity, aboveIdentity_4 l hS ho,
      aboveIdentity_4 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  matrixInProof_369 t S hS ho := l.above.injective <| by
    rw [aboveIdentity_4 l (T.map_mem_C t S hS) (monoIdentityLe t ho), l.map, aboveIdentity_4 l hS ho, subInProof, subInProof,
      SubmoduleSystem.Sub.subDirectSumSubmodules,
      sup_assoc, sup_eq_right.2 (lowBound_5 t)]
  matrixInProof_553 t S hS ho B hB ho' := l.above.injective <| by
    rw [aboveIdentity_4 l (T.inf_comap_mem_C t _ (hSMem hS) _ (hSMem hB)) (inf_le_of_left_le (matrixGt_10 ho)),
      l.aboveIdentity_2, l.comap, aboveIdentity_4 l hS ho, aboveIdentity_4 l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (matrixGt_10 ho))]
    exact sIdentity_30 (le_inf le_sup_right (SubmoduleSystem.Sub.comapSubmoduleIff.1 ((lowBound_5 t).trans le_sup_right)))
  hBBound_3 S hS ho B hB ho' := l.above.injective <| by
    rw [aboveIdentity_4 l (T.directSum_mem_C S hS B hB) (directSumSubmodulesBound_2 ho ho'), l.aboveIdentity_3, aboveIdentity_4 l hS ho,
      aboveIdentity_4 l hB ho', subInProof, subInProof, subInProof, SubmoduleSystem.Sub.directSumSubmodulesIdentity_5, ← lowIdentity_3]
end hoInProof_2

theorem closedPrime (T : ClosedSubmoduleSystem) (h : T.SubmoduleSystemSubCondition_2) : Nonempty (T.DepSubalgebraEndDegreeDepData ℚ) :=
  (liftInProof_11 h).map massIdealInclusion
theorem zMod_102 (T : ClosedSubmoduleSystem) (P : ℕ) [Fact P.Prime] (h : T.SubmoduleSystemSubCondition P) :
    Nonempty (T.DepSubalgebraEndDegreeDepData (ZMod P)) :=
  (liftZMod P h).map massIdealInclusion
namespace DepSubalgebraEndDegreeDepData
variable {T : ClosedSubmoduleSystem} {K : Type} [Field K] (r : T.DepSubalgebraEndDegreeDepData K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem topIdentity_14 : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
theorem relIdentity_46 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.subInProof 1 S') := by
  have e : T.rel (S ⊔ T.subInProof 1 S') (low T ι) =
      T.rel S (T.subInProof 1 S') + T.rel (T.subInProof 1 S') (low T ι) := by
    rw [T.rel_add (B := T.subInProof 1 S') le_sup_right le_sup_right, T.relIdentity]
  have fin := relDistinct_7 (sup_le ho (matrixGt_10 ho'))
  rw [e, ENNReal.add_ne_top] at fin
  have l1 := r.hMem_5 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho')
  rw [r.hMem_7 S hS ho S' hS' ho'] at l1
  rw [subInProof] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.relDistinct _ _) fin.1, FiniteMassSubmoduleSystem.relIdentity_4,
    RealValuedLattice.relEqSub_2,
    FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, l1, r.hMem_5 S' hS' ho', localRank, localRank, ← T.relIdentity S',
    ← T.relIdentity (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem subEqBot_19 : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  have h := r.hMem_5 _ (T.bot_mem' ι) bot_le
  rw [subEqZero_3.2, FiniteMassSubmoduleSystem.rank, ENNReal.toReal_eq_zero_iff] at h
  exact le_bot_iff.1 (r.M.strict (h.resolve_right (FiniteMassSubmoduleSystem.relDistinct _ _)))
private theorem supIdentity_24 (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · rw [Finset.sup_empty, Finset.sup_empty]
    exact ⟨r.subEqBot_19, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.hMem_7 _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
theorem submoduleSystemIdentity_13 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (SubmoduleSystem.Sub.isUnitGtElim v V) = SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast K v) fun i => r.ρ (V i) := by
  exact (r.supIdentity_24 _ _ fun i => ⟨T.map_mem_C _ _ (h i).1, monoIdentityLe _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.matrixInProof_369 _ _ (h i).1 (h i).2)
section Action
variable {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) {S S' : T.Sub ι}

private theorem appBound_5 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.valuationIffComap g hS hSSIdentityMem).2 ho
private theorem appIdentity_45 (hS : S ∈ T.C ι) : a.app g (T.subInProof 1 S) = T.subInProof 1 (a.app g S) := by
  rw [subInProof, subInProof, a.sup g S hS _ (T.scale_mem_C 1 _ hSSIdentityMem), a.appIdentity_8]
private theorem appBound_3 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.relIdentity_46 (a.mem g S hS) (appBound_5 a g hS ho) (a.mem g S' hS')
    (appBound_5 a g hS' ho')).trans
      (T.rel_eq_zero_of_le (((a.valuationIffComap g hS (hSMem hS')).2 ?_).trans_eq (appIdentity_45 a g hS'))))
  exact T.strict ((r.relIdentity_46 hS ho hS' ho').symm.trans (r.M.rel_eq_zero_of_le h))
private def transitionMapImpl (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem transitionMapEqApp (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.transitionMapImpl a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, hONonneg_2, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.appBound_3 a g h0 hONonneg_2 hS ho e.le) (r.appBound_3 a g hS ho h0 hONonneg_2 e.ge)
private theorem adjoinEqTop_7 : r.transitionMapImpl a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.topIdentity_14, r.transitionMapEqApp a g hSSIdentityMem le_rfl, a.o]
private theorem transitionMapEqBot : r.transitionMapImpl a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.subEqBot_19, r.transitionMapEqApp a g (T.bot_mem' ι) bot_le, a.numberFieldEqOne]
private theorem transitionMapIdentity_3 (X Y : r.M.Sub ι) : r.transitionMapImpl a g (X ⊔ Y) = r.transitionMapImpl a g X ⊔ r.transitionMapImpl a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.hMem_7 S hS ho S' hS' ho', r.transitionMapEqApp a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.transitionMapEqApp a g hS ho, r.transitionMapEqApp a g hS' ho', a.sup g S hS S' hS',
    r.hMem_7 _ (a.mem g S hS) (appBound_5 a g hS ho) _ (a.mem g S' hS') (appBound_5 a g hS' ho')]
private theorem transitionMapIdentity (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.transitionMapImpl a g (X.map (intMatrixCast K t)) = (r.transitionMapImpl a g X).map (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.matrixInProof_369 t S hS ho, r.transitionMapEqApp a g (T.map_mem_C t S hS) (monoIdentityLe t ho), r.transitionMapEqApp a g hS ho,
    a.map g t S hS, r.matrixInProof_369 t _ (a.mem g S hS) (appBound_5 a g hS ho)]
private theorem transitionMapIdentity_6 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.transitionMapImpl a g (X ⊓ Y.comap (intMatrixCast K t)) = r.transitionMapImpl a g X ⊓ (r.transitionMapImpl a g Y).comap (intMatrixCast K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.matrixInProof_553 t S hS ho B hB ho',
    r.transitionMapEqApp a g (T.inf_comap_mem_C t _ (hSMem hS) _ (hSMem hB)) (inf_le_of_left_le (matrixGt_10 ho)),
    r.transitionMapEqApp a g hS ho, r.transitionMapEqApp a g hB ho', a.inf_comap g t _ (hSMem hS) _ (hSMem hB),
    appIdentity_45 a g hS, appIdentity_45 a g hB,
    r.matrixInProof_553 t _ (a.mem g S hS) (appBound_5 a g hS ho) _ (a.mem g B hB) (appBound_5 a g hB ho')]
private theorem transitionMapIdentity_2 (X Y : r.M.Sub ι) : r.transitionMapImpl a g (X ⊓ Y) = r.transitionMapImpl a g X ⊓ r.transitionMapImpl a g Y := by
  classical
  have e : intMatrixCast K (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have h := r.transitionMapIdentity_6 a g 1 X Y
  rwa [e, SubmoduleSystem.Sub.comapIffValuation_4, SubmoduleSystem.Sub.comapIffValuation_4] at h
private theorem transitionMapIdentity_4 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.transitionMapImpl a g (Y.comap (intMatrixCast K t)) = (r.transitionMapImpl a g Y).comap (intMatrixCast K t) := by
  simpa only [top_inf_eq, r.adjoinEqTop_7] using r.transitionMapIdentity_6 a g t ⊤ Y
end Action

theorem subEqApp (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.Action Γ) :
    ∃ b : SubmoduleSystem.Action Γ r.M.toSubmoduleSystem,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), FiniteMassSubmoduleSystem.rank (M := r.M) ((b.hom g).app ι B) = FiniteMassSubmoduleSystem.rank B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, intMatrixCast K t' = t := fun t =>
    ⟨fun i j => (hK (t i j)).choose, Matrix.ext fun i j => (hK (t i j)).choose_spec⟩
  let hom : Γ → r.M.toSubmoduleSystem.Hom r.M.toSubmoduleSystem := fun g =>
    { app := fun ι _ =>
        { toFun := r.transitionMapImpl a g
          map_sup' := r.transitionMapIdentity_3 a g
          map_inf' := r.transitionMapIdentity_2 a g
          map_top' := r.adjoinEqTop_7 a g
          map_bot' := r.transitionMapEqBot a g }
      app_map := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.transitionMapIdentity a g t' X
      app_comap := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.transitionMapIdentity_4 a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.transitionMapEqApp a g hS ho⟩
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    exact (r.transitionMapEqApp a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show r.transitionMapImpl a (g * h) (r.ρ S) = r.transitionMapImpl a g (r.transitionMapImpl a h (r.ρ S))
    rw [r.transitionMapEqApp a _ hS ho, r.transitionMapEqApp a h hS ho, r.transitionMapEqApp a g (a.mem h S hS) (appBound_5 a h hS ho),
      a.mul g h S hS]
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show FiniteMassSubmoduleSystem.rank (r.transitionMapImpl a g (r.ρ S)) = _
    rw [r.transitionMapEqApp a g hS ho, r.hMem_5 _ (a.mem g S hS) (appBound_5 a g hS ho), r.hMem_5 S hS ho, localRank, localRank,
      ← a.rel g S hS _ (T.scale_mem_C 1 _ hSSIdentityMem), a.appIdentity_8]
end DepSubalgebraEndDegreeDepData
end ClosedSubmoduleSystem

end ArithmeticProofFramework
