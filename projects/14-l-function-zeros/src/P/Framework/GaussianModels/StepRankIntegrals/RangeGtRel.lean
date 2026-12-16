module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ClosedSubmoduleSystem
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SMembership

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

namespace ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' U : T.Sub ι}
theorem hSSIdentityMem : T.o.pow ι ∈ T.C ι := T.L_le_C ι (T.pow_mem ι)
theorem sBound (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : ∀ φ : ℕ, S ≤ T.subInProof φ S') : S ≤ S' :=
  StrictSupLeSupRightTheory.sBound hS hS' h
theorem sIdentity (hS : S ∈ T.C ι) : T.scale 0 S = S :=
  StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C 0 S hS) hS fun φ => by
    rw [StrictSupLeSupRightTheory.subIdentity_22 0 φ hS, StrictSupLeSupRightTheory.sIdentity_23 (StrictSupLeSupRightTheory.hSMem _ hS), sub_zero]
theorem singleEqMul (s t : ℝ) (hS : S ∈ T.C ι) : T.scale (s + t) S = T.scale s (T.scale t S) :=
  StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C _ S hS) (T.scale_mem_C s _ (T.scale_mem_C t S hS)) fun φ => by
    rw [StrictSupLeSupRightTheory.subIdentity_22 (s + t) φ hS, StrictSupLeSupRightTheory.subIdentity_22 s φ (T.scale_mem_C t S hS), StrictSupLeSupRightTheory.subIdentity_22 t _ hS,
      StrictSupLeSupRightTheory.addIdentity_191 s t (StrictSupLeSupRightTheory.hSMem _ hS), sub_sub]
private theorem aIdentity_33 (t : ℝ) (hS : S ∈ T.C ι) : T.scale (-t) (T.scale t S) = S := by
  rw [← singleEqMul _ _ hS, neg_add_cancel, sIdentity hS]
private theorem sBoundHSLe (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.scale t S ≤ T.scale t S' :=
  sBound (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS') fun n => by
    rw [StrictSupLeSupRightTheory.subIdentity_22 t _ hS']
    exact ((StrictSupLeSupRightTheory.isAdmissibleReflLe (n : ℝ) _).trans (StrictSupLeSupRightTheory.subIdentity_22 t _ hS).le).trans <|
      StrictSupLeSupRightTheory.shiftIdentityHSLe t (StrictSupLeSupRightTheory.hSMem _ hS) (StrictSupLeSupRightTheory.hSMem _ hS') (StrictSupLeSupRightTheory.supLeSupRightLe _ h)
theorem monotoneInProof (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t S ≤ T.scale t S' ↔ S ≤ S' := by
  refine ⟨fun h => ?_, sBoundHSLe t hS hS'⟩
  have := sBoundHSLe (-t) (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS') h
  rwa [aIdentity_33 t hS, aIdentity_33 t hS'] at this
theorem subAddCancelSubNonnegLe {s t : ℝ} (h : s ≤ t) (hS : S ∈ T.C ι) : T.scale t S ≤ T.scale s S := by
  rw [show t = s + (t - s) by ring, singleEqMul s _ hS]
  exact sBoundHSLe s (T.scale_mem_C _ S hS) hS (T.scale_le _ (sub_nonneg.2 h) S hS)
private theorem iffMonotoneHS (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t S ≤ S' ↔ S ≤ T.scale (-t) S' := by
  rw [← monotoneInProof (-t) (T.scale_mem_C t S hS) hS', aIdentity_33 t hS]
private theorem iffMonotoneHS_2 (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : S ≤ T.scale t S' ↔ T.scale (-t) S ≤ S' := by
  rw [← monotoneInProof (-t) hS (T.scale_mem_C t S' hS'), aIdentity_33 t hS']
theorem subEqBot_4 (t : ℝ) : T.scale t (⊥ : T.Sub ι) = ⊥ :=
  le_bot_iff.1 ((iffMonotoneHS t (T.bot_mem' ι) (T.bot_mem' ι)).2 bot_le)
theorem supMemHSEq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t (S ⊔ S') = T.scale t S ⊔ T.scale t S' := by
  have h := (T.C ι).sup_mem hS hS'
  have h' := (T.C ι).sup_mem (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS')
  exact le_antisymm
    ((iffMonotoneHS t h h').2 (sup_le ((iffMonotoneHS t hS h').1 le_sup_left) ((iffMonotoneHS t hS' h').1 le_sup_right)))
    (sup_le (sBoundHSLe t hS h le_sup_left) (sBoundHSLe t hS' h le_sup_right))
theorem infMemHSEq (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.scale t (S ⊓ S') = T.scale t S ⊓ T.scale t S' := by
  have h := (T.C ι).inf_mem hS hS'
  have h' := (T.C ι).inf_mem (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS')
  exact le_antisymm (le_inf (sBoundHSLe t h hS inf_le_left) (sBoundHSLe t h hS' inf_le_right))
    ((iffMonotoneHS_2 t h' h).2 (le_inf ((iffMonotoneHS_2 t h' hS).1 inf_le_left) ((iffMonotoneHS_2 t h' hS').1 inf_le_right)))
theorem mapMatrixEqUnits (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) : T.scale t (S.map g) = (T.scale t S).map g := by
  have hg := T.map_mem_C g S hS
  refine StrictSupLeSupRightTheory.sIdentity_16 (T.scale_mem_C t _ hg) (T.map_mem_C g _ (T.scale_mem_C t S hS)) fun φ => ?_
  rw [StrictSupLeSupRightTheory.subIdentity_22 t φ hg, StrictSupLeSupRightTheory.monotoneSubmoduleSystemEq (φ - t) g S,
    StrictSupLeSupRightTheory.shiftIdentityMatrixEq t g (StrictSupLeSupRightTheory.hSMem _ hS) (StrictSupLeSupRightTheory.hSMem_2 _), StrictSupLeSupRightTheory.addIdentity_61,
    ← StrictSupLeSupRightTheory.subIdentity_22 t φ hS, StrictSupLeSupRightTheory.monotoneSubmoduleSystemEq φ g (T.scale t S)]
private theorem comapSubmoduleIff_7 (t : ℝ) (g : Matrix κ ι ℤ) {X : T.Sub ι} (hX : X ∈ T.C ι) {A : T.Sub κ}
    (hA : A ∈ T.C κ) : X ≤ (T.scale t A).comap g ↔ T.scale (-t) X ≤ A.comap g := by
  rw [← SubmoduleSystem.Sub.comapSubmoduleIff, ← SubmoduleSystem.Sub.comapSubmoduleIff, ← mapMatrixEqUnits _ g hX, iffMonotoneHS_2 t (T.map_mem_C g X hX) hA]
theorem comapSubmoduleIdentity_8 (t : ℝ) (g : Matrix κ ι ℤ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale t (S ⊓ B.comap g) = T.scale t S ⊓ (T.scale t B).comap g := by
  have hL := T.inf_comap_mem_C g S hS B hB
  have hR := T.inf_comap_mem_C g _ (T.scale_mem_C t S hS) _ (T.scale_mem_C t B hB)
  refine le_antisymm ?_ ?_
  · rw [le_inf_iff, comapSubmoduleIff_7 t g (T.scale_mem_C t _ hL) hB, aIdentity_33 t hL]
    exact ⟨sBoundHSLe t hL hS inf_le_left, inf_le_right⟩
  · rw [iffMonotoneHS_2 t hR hL, le_inf_iff, ← comapSubmoduleIff_7 t g hR hB]
    exact ⟨(iffMonotoneHS_2 t hR hS).1 inf_le_left, inf_le_right⟩
theorem directSumSubmodulesIdentity_7 (t : ℝ) (hS : S ∈ T.C ι) {B : T.Sub κ} (hB : B ∈ T.C κ) :
    T.scale t (S.directSum B) = (T.scale t S).directSum (T.scale t B) := by
  have hL := T.directSum_mem_C S hS B hB
  have hR := T.directSum_mem_C _ (T.scale_mem_C t S hS) _ (T.scale_mem_C t B hB)
  have key : ∀ {X}, X ∈ T.C (ι ⊕ κ) → ∀ {A : T.Sub ι} {B' : T.Sub κ}, A ∈ T.C ι → B' ∈ T.C κ →
      (X ≤ (T.scale t A).directSum (T.scale t B') ↔ T.scale (-t) X ≤ A.directSum B') := by
    intro X hX A B' hA hB'
    rw [SubmoduleSystem.Sub.directSumSubmodulesEqComap, SubmoduleSystem.Sub.directSumSubmodulesEqComap, le_inf_iff, le_inf_iff, comapSubmoduleIff_7 t _ hX hA, comapSubmoduleIff_7 t _ hX hB']
  refine le_antisymm ((key (T.scale_mem_C t _ hL) hS hB).2 (aIdentity_33 t hL).le) ?_
  exact (iffMonotoneHS_2 t hR hL).2 ((key hR hS hB).1 le_rfl)
theorem nIdentity (n : T.Sub Unit) : n.pow Unit = n := SubmoduleSystem.Sub.nIdentity n
private theorem supMembership {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    s.sup A ∈ T.C ι :=
  Finset.sup_induction (T.bot_mem' ι) (fun _ ha _ hb => (T.C ι).sup_mem ha hb) fun j _ => h j
private theorem supIdentity_19 (t : ℝ) {J : Type} (s : Finset J) {A : J → T.Sub ι} (h : ∀ j, A j ∈ T.C ι) :
    T.scale t (s.sup A) = s.sup fun j => T.scale t (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact subEqBot_4 t
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert, supMemHSEq t (h j) (supMembership s h), ih]
theorem submoduleSystemMembership_2 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    SubmoduleSystem.Sub.isUnitGtElim v V ∈ T.C ι :=
  supMembership _ fun i => T.map_mem_C _ _ (h i)
theorem submoduleSystemIdentity_24 (t : ℝ) (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit} (h : ∀ i, V i ∈ T.C Unit) :
    T.scale t (SubmoduleSystem.Sub.isUnitGtElim v V) = SubmoduleSystem.Sub.isUnitGtElim v fun i => T.scale t (V i) := by
  unfold SubmoduleSystem.Sub.isUnitGtElim
  rw [supIdentity_19 t Finset.univ (A := fun i => SubmoduleSystem.Sub.columnImage (fun j => v j i) (V i)) fun i =>
    T.map_mem_C _ _ (h i)]
  exact Finset.sup_congr rfl fun i _ => mapMatrixEqUnits t _ (h i)
private theorem repEqIdeal [DecidableEq ι] (n : T.Sub Unit) :
    n.pow ι = SubmoduleSystem.Sub.isUnitGtElim (1 : Matrix ι ι ℤ) fun _ => n := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · rw [SubmoduleSystem.Sub.powEqENNReal]
    refine SubmoduleSystem.Sub.univLeB (fun j => selImpl ℤ fun _ : Unit => j)
      (fun j => Matrix.of fun i _ => (1 : Matrix ι ι ℤ) i j) ?_ fun j =>
        Finset.le_sup (f := fun j => SubmoduleSystem.Sub.columnImage (fun i => (1 : Matrix ι ι ℤ) i j) n) (Finset.mem_univ j)
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, selImpl, Matrix.one_apply]
  · have := SubmoduleSystem.Sub.arithmeticActionSumMemLe (Matrix.of fun i (_ : Unit) => (1 : Matrix ι ι ℤ) i j) n
    rwa [SubmoduleSystem.Sub.nIdentity] at this
theorem comapLinearMap {n : T.Sub Unit} (h : n ∈ T.C Unit) : n.pow ι ∈ T.C ι := by
  classical exact repEqIdeal (ι := ι) n ▸ submoduleSystemMembership_2 1 fun _ => h
theorem subUnivIdentityMem {n : T.Sub Unit} (h : n ∈ T.L Unit) : n.pow ι ∈ T.L ι := T.toLatticeSystem.comapLinearMap h
theorem univIdentitySupIdentityEq (t : ℝ) {n : T.Sub Unit} (h : n ∈ T.C Unit) : T.scale t (n.pow ι) = (T.scale t n).pow ι := by
  classical
  rw [repEqIdeal, submoduleSystemIdentity_24 t 1 fun _ => h, repEqIdeal]
theorem hSTendstoMem (t : ℝ) (hS : S ∈ T.L ι) : T.scale t S ∈ T.L ι := StrictSupLeSupRightTheory.hSTendstoMem t hS
private theorem relIdentity_93 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℝ, T.rel (T.subInProof φ S) (T.subInProof φ S') := by
  rw [StrictSupLeSupRightTheory.relIdentity_25 hS hS']
  exact (StrictSupLeSupRightTheory.monotoneGtRel S S').iSup_comp_tendsto_atTop tendsto_natCast_atTop_atTop
theorem relEqENNReal (t : ℝ) (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) : T.rel (T.scale t S) (T.scale t S') = T.rel S S' := by
  rw [relIdentity_93 (T.scale_mem_C t S hS) (T.scale_mem_C t S' hS'), relIdentity_93 hS hS']
  simp_rw [StrictSupLeSupRightTheory.subIdentity_22 t _ hS, StrictSupLeSupRightTheory.subIdentity_22 t _ hS',
    StrictSupLeSupRightTheory.relIdentity_47 t (StrictSupLeSupRightTheory.hSMem _ hS) (StrictSupLeSupRightTheory.hSMem _ hS')]
  exact (Equiv.subRight t).iSup_comp (g := fun φ => T.rel (T.subInProof φ S) (T.subInProof φ S'))
theorem integralIdentityIdentity_6 (t : ℝ) (hS : S ∈ T.L ι) :
    T.toLatticeSystem.logIndex (T.scale t S) = T.toLatticeSystem.logIndex S - t * Fintype.card ι := by
  rw [StrictSupLeSupRightTheory.shiftIdentity_9 t hS, LatticeSystem.integralIdentityIdentity_9]
  ring
theorem relIff (hS : S ∈ T.C ι) : S ∈ T.L ι ↔ T.rel (T.o.pow ι) S ≠ ∞ :=
  ⟨fun h => (T.fin S h).2, StrictSupLeSupRightTheory.sMembership_11 hS⟩
theorem relDistinct_3 (hS : S ∈ T.C ι) : T.rel S (T.o.pow ι) ≠ ∞ := StrictSupLeSupRightTheory.relDistinct_3 hS
theorem comapDistinctEqIntegralIdentity (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) :
    T.comapDistinct S S' = T.toLatticeSystem.logIndex S - T.toLatticeSystem.logIndex S' :=
  (LatticeSystem.integralIdentityEqRel ⟨S, hS⟩ ⟨S', hS'⟩).symm
theorem tendstoGtIntegralIdentity (hS : S ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.toLatticeSystem.logIndex (T.subInProof φ S)) atTop (𝓝 (T.toLatticeSystem.logIndex S)) := by
  have e : ∀ φ : ℝ, T.toLatticeSystem.logIndex (T.subInProof φ S) = T.toLatticeSystem.logIndex S + (T.rel (T.subInProof φ S) S).toReal := fun φ => by
    have := comapDistinctEqIntegralIdentity (StrictSupLeSupRightTheory.hSMem φ (T.L_le_C ι hS)) hS
    rw [comapDistinct, T.rel_eq_zero_of_le (StrictSupLeSupRightTheory.isAdmissibleReflLe φ S), ENNReal.toReal_zero, sub_zero] at this
    linarith
  have lim : Tendsto (fun φ : ℝ => T.rel (T.subInProof φ S) S) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails S hS) (fun _ => zero_le)
      fun φ => ?_
    have := T.relLeENNReal (T.scale φ (T.o.pow ι)) S S
    rw [sup_idem, sup_comm] at this
    exact this.trans le_add_self
  simpa [e] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_add (T.toLatticeSystem.logIndex S)
theorem tendstoGtRel_2 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) :
    Tendsto (fun φ : ℝ => T.rel (T.subInProof φ S) (T.subInProof φ S')) atTop (𝓝 (T.rel S S')) := by
  rw [relIdentity_93 hS hS']
  exact tendsto_atTop_iSup (StrictSupLeSupRightTheory.monotoneGtRel S S')
private theorem comapDistinctEqRel_4 {D : T.Sub ι} (h : D ≤ S) (h' : D ≤ S') (fin : T.rel S D ≠ ∞)
    (powLeAck : T.rel S' D ≠ ∞) : T.comapDistinct S S' = (T.rel S D).toReal - (T.rel S' D).toReal := by
  have e := T.rel_add (le_inf h h') (inf_le_left : S ⊓ S' ≤ S)
  have e' := T.rel_add (le_inf h' h) (inf_le_left : S' ⊓ S ≤ S')
  rw [T.rel_inf] at e
  rw [T.rel_inf, inf_comm S' S] at e'
  rw [e, ENNReal.add_ne_top] at fin
  rw [e', ENNReal.add_ne_top] at powLeAck
  rw [comapDistinct, e, e', ENNReal.toReal_add fin.1 fin.2, ENNReal.toReal_add powLeAck.1 powLeAck.2]
  ring
theorem comapDistinctIdentity_2 (h₁ : T.rel S S' ≠ ∞) (h₂ : T.rel S' S ≠ ∞) (h₃ : T.rel S' U ≠ ∞) (h₄ : T.rel U S' ≠ ∞) :
    T.comapDistinct S U = T.comapDistinct S S' + T.comapDistinct S' U := by
  have triImpl : ∀ {X Y Z : T.Sub ι}, T.rel X Y ≠ ∞ → T.rel Y Z ≠ ∞ → T.rel X Z ≠ ∞ := fun h h' =>
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.relBound_2 _ _ _)
  have f' : T.rel S' (S' ⊓ (S ⊓ U)) ≠ ∞ := by
    rw [T.rel_inf]
    exact triImpl h₂ (by rw [T.rel_inf]; exact triImpl h₁ h₃)
  have zMod_16 : S' ⊓ (S ⊓ U) ≤ S := inf_le_right.trans inf_le_left
  have logDetGt : S' ⊓ (S ⊓ U) ≤ U := inf_le_right.trans inf_le_right
  rw [comapDistinctEqRel_4 zMod_16 logDetGt (triImpl h₁ f') (triImpl h₄ f'), comapDistinctEqRel_4 zMod_16 inf_le_left (triImpl h₁ f') f',
    comapDistinctEqRel_4 inf_le_left logDetGt f' (triImpl h₄ f')]
  ring
theorem rangeGtRel {A : ℝ → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (anti : Antitone A) :
    T.SubCondition_4 (Set.range A) (T.subInProof_56 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (A t) (T.subInProof φ (T.subInProof_56 (Set.range A)))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := StrictSupLeSupRightTheory.subConditionGtRel hA anti
  exact StrictSupLeSupRightTheory.sIdentity_39 h ▸ ⟨h, lim⟩
theorem rangeGtRel_2 {A : ℝ≥0 → T.Sub ι} (hA : ∀ t, A t ∈ T.C ι) (mono : Monotone A) (hU : U ∈ T.C ι)
    (le : ∀ t, A t ≤ U) : T.SubSubConditionCondition (Set.range A) (T.subInProof_81 (Set.range A)) ∧
      ∀ φ, Tendsto (fun t => T.rel (T.subInProof_81 (Set.range A)) (T.subInProof φ (A t))) atTop (𝓝 0) := by
  obtain ⟨X, h, lim⟩ := StrictSupLeSupRightTheory.rangeGtRel_3 hA mono hU le
  exact StrictSupLeSupRightTheory.sIdentity_25 h ▸ ⟨h, lim⟩
end ClosedSubmoduleSystem

end ArithmeticProofFramework
