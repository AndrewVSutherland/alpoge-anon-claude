module

public import P.AbcPolynomialMethod.WittCellGeometry.ExistsOutPrime
public import P.AbcPolynomialMethod.WittCellGeometry.VolumeIdentity
import P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticAction
import P.Framework.SubmoduleSystems.FiniteMassSystems.ExistsLimSig
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}

namespace MatrixMvPolynomialMatrixZeroLocus
omit [DecidableEq B] in
private theorem measurableSetSubring_8 (P : IdealIndRenameBindData) : MeasurableSet (P.subringInProof_28 : Set (subringInProof B)) := by
  unfold IdealIndRenameBindData.subringInProof_28 morGt; measurability

omit [DecidableEq B] in
private theorem measurableSetSubring_9 (P : IdealIndRenameBindData) : MeasurableSet (P.subringPadicAlgCl : Set (subringInProof B)) := by
  unfold IdealIndRenameBindData.subringPadicAlgCl IdealIndRenameBindData.subringInProof_49 morGt; measurability

variable (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ)
theorem subLeS : X.e Set.univ = 1 ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → X.e (E ∩ F) = X.e E * X.e F) ∧
    (∀ E F, MeasurableSet E → MeasurableSet F → Disjoint E F → X.e (E ∪ F) = X.e E + X.e F) ∧
    (∀ E, MeasurableSet E → Sub.subInProof_3 (X.e E) ⊤ = X.C.cell E) ∧
    ∀ S, X.C.MeasurableSetCellCondition S ↔ ∀ E, MeasurableSet E → Sub.subInProof_3 (X.e E) S ≤ S :=
  (submoduleSystemLeS X.C).choose_spec
theorem diffSdiffSubsetLe (P : IdealIndRenameBindData) : X.submoduleMatrix_5 P ≤ X.M P :=
  X.C.cellBound ((measurableSetSubring_8 P).diff (measurableSetSubring_9 P)) (measurableSetSubring_8 P) Set.diff_subset.eventuallyLE
abbrev FlipCondition (P : IdealIndRenameBindData) : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p) := Ω.relDistinctSubmoduleSystem (X.submoduleMatrix_5 P) (X.M P) (X.diffSdiffSubsetLe P)
abbrev algebraicIndependentEqZero (P : IdealIndRenameBindData) (S : Ω.Sub Unit) : (X.FlipCondition P).Sub Unit := subInProof_31 (X.diffSdiffSubsetLe P) Unit S
def mvPolynomialEqZero (P : IdealIndRenameBindData) (D : ℕ) (ω : subringInProof B) (β : B) : ℤ :=
  ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(ω β).1 * (p : ℝ) ^ D⌋

private theorem expLeRange {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : E ⊆ F) : X.C.cell E ≤ X.C.cell F :=
  X.C.cellBound hE hF h.eventuallyLE

private theorem cellIdentity_13 {E F : Set (subringInProof B)} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (X.C.cell F).subInProof_3 (X.e E) = X.C.cell (E ∩ F) := by
  rw [← X.subLeS.2.2.2.1 F hF, ← Sub.mulIdentity_15, ← X.subLeS.2.1 E F hE hF,
    X.subLeS.2.2.2.1 _ (hE.inter hF)]

private def Stab (f : Ω.toSubmoduleSystem.subalgebraEnd) (E : Set (subringInProof B)) : Prop :=
  MeasurableSet E ∧ (X.C.cell E).subInProof_3 f ≤ X.C.cell E

variable {X} in
private theorem Stab.aevalIdentity_24 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E F : Set (subringInProof B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∩ F) :=
  ⟨hE.1.inter hF.1, by
    rw [X.C.hCellIdentity _ _ hE.1 hF.1]
    exact le_inf (((Sub.galoisConnectionSub f).monotone_l inf_le_left).trans hE.2)
      (((Sub.galoisConnectionSub f).monotone_l inf_le_right).trans hF.2)⟩

variable {X} in
private theorem Stab.mvPolynomialNeAeval_2 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E F : Set (subringInProof B)} (hE : X.Stab f E)
    (hF : X.Stab f F) : X.Stab f (E ∪ F) :=
  ⟨hE.1.union hF.1, by
    rw [X.C.hCellIdentity_2 _ _ hE.1 hF.1, (Sub.galoisConnectionSub f).l_sup]; exact sup_le_sup hE.2 hF.2⟩

private theorem stabMembership {f : Ω.toSubmoduleSystem.subalgebraEnd} {E : B → Set (subringInProof B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋂ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.hCellEqTop]⟩
  | insert b s _ ih => rw [Finset.set_biInter_insert]; exact (hE b).aevalIdentity_24 ih

private theorem stabMembership_2 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E : B → Set (subringInProof B)} (hE : ∀ β, X.Stab f (E β))
    (s : Finset B) : X.Stab f (⋃ β ∈ s, E β) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp [X.C.cellEqBot, (Sub.galoisConnectionSub f).l_bot]⟩
  | insert b s _ ih => rw [Finset.set_biUnion_insert]; exact (hE b).mvPolynomialNeAeval_2 ih

private theorem stabInProof_22 {f : Ω.toSubmoduleSystem.subalgebraEnd} {E : Set (subringInProof B)} (hE : MeasurableSet E)
    (h : Commute f (X.e E)) : X.Stab f E :=
  ⟨hE, by
    rw [← X.subLeS.2.2.2.1 E hE, ← Sub.mulIdentity_15, h.eq]; exact ComplSubsetComplComplUnionTheory.subBound_9 _ _⟩

private theorem fMembership_20 (P : IdealIndRenameBindData) {f : Ω.toSubmoduleSystem.subalgebraEnd}
    (hvImpl : ∀ F : Set (B → ℝ), MeasurableSet F → Commute f (X.e (morGt ⁻¹' F)))
    (hx : ∀ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).subInProof_3 f ≤ X.C.cell {ω | a ≤ (ω β).2}) :
    f ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) := by
  have v : ∀ β (a : ℝ), X.Stab f {ω | a ≤ morGt ω β} := fun β a =>
    X.stabInProof_22 (by unfold morGt; measurability)
      (hvImpl {x | a ≤ x β} (measurableSet_le measurable_const (measurable_pi_apply β)))
  have x : ∀ β (a : ℝ), X.Stab f {ω | a ≤ (ω β).2} := fun β a =>
    ⟨measurableSet_le measurable_const (by fun_prop), hx β a⟩
  have hM : X.Stab f P.subringInProof_28 := by
    convert X.stabMembership (fun β => (v β P.A).aevalIdentity_24 (x β 0)) Finset.univ using 1
    ext; simp [IdealIndRenameBindData.subringInProof_28]
  have hK : X.Stab f (P.subringInProof_28 \ P.subringPadicAlgCl) := by
    convert hM.aevalIdentity_24 (X.stabMembership_2 (fun β => (v β (P.A + P.Δ)).mvPolynomialNeAeval_2 (x β P.R)) Finset.univ)
      using 1
    ext ω; simp only [IdealIndRenameBindData.subringInProof_28, IdealIndRenameBindData.subringPadicAlgCl, IdealIndRenameBindData.subringInProof_49, Set.mem_diff, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_setOf_eq, Set.mem_union, Finset.mem_univ, exists_const]; grind
  exact show _ ∧ _ from ⟨hM.2, hK.2⟩

private theorem univMembership_2 (P : IdealIndRenameBindData) {E : Set (subringInProof B)} (hE : MeasurableSet E) :
    X.e E ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  show _ ∧ _ from ⟨(X.subLeS.2.2.2.2 _).1 (X.C.cellInProof_2 (measurableSetSubring_8 P)) E hE,
    (X.subLeS.2.2.2.2 _).1 (X.C.cellInProof_2 ((measurableSetSubring_8 P).diff (measurableSetSubring_9 P))) E hE⟩

private theorem cellBound_2 (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.subringPadicAlgCl ⊆ F) : X.algebraicIndependentEqZero P (X.C.cell E) ≤ X.algebraicIndependentEqZero P (X.C.cell F) := by
  refine (SumMapRangeIndexPolyTheory.finrankBoundIff _).2 ?_
  rw [MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.submoduleMatrix_5, ← X.C.hCellIdentity _ _ hE (measurableSetSubring_8 P), ← X.C.hCellIdentity _ _ hF (measurableSetSubring_8 P),
    ← X.C.hCellIdentity_2 _ _ (hF.inter (measurableSetSubring_8 P)) ((measurableSetSubring_8 P).diff (measurableSetSubring_9 P))]
  refine X.expLeRange (hE.inter (measurableSetSubring_8 P)) ((hF.inter (measurableSetSubring_8 P)).union ((measurableSetSubring_8 P).diff (measurableSetSubring_9 P)))
    fun ω ⟨e, m⟩ => ?_
  by_cases g : ω ∈ P.subringPadicAlgCl
  exacts [.inl ⟨h ⟨e, g⟩, m⟩, .inr ⟨m, g⟩]

private def etaleLam (P : IdealIndRenameBindData) (E : Set (subringInProof B)) : (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd :=
  SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (X.e E)

private theorem subEqCell_2 (P : IdealIndRenameBindData) {E : Set (subringInProof B)} (hE : MeasurableSet E) :
    Sub.subInProof_3 (X.etaleLam P E) ⊤ = X.algebraicIndependentEqZero P (X.C.cell E) := by
  rw [etaleLam, ← SumMapRangeIndexPolyTheory.finrankBoundEqTop (X.diffSdiffSubsetLe P), SumMapRangeIndexPolyTheory.arithmeticActionIdentity_49 (X.univMembership_2 P hE) le_rfl,
    show (X.M P).subInProof_3 (X.e E) = _ from X.cellIdentity_13 hE (measurableSetSubring_8 P)]
  exact le_antisymm (X.cellBound_2 P (hE.inter (measurableSetSubring_8 P)) hE fun _ h => h.1.1)
    (X.cellBound_2 P hE (hE.inter (measurableSetSubring_8 P)) fun _ h => ⟨h.1, fun β => ⟨(h.2.1 β).1, (h.2.2 β).1⟩⟩)

private theorem etaleLamEqZero (P : IdealIndRenameBindData) {E : Set (subringInProof B)} (hE : MeasurableSet E)
    (h : E ∩ P.subringPadicAlgCl ⊆ ∅) : X.etaleLam P E = 0 :=
  ComplSubsetComplComplUnionTheory.subIff_8.1 <| by
    rw [X.subEqCell_2 P hE]
    exact le_bot_iff.1 ((X.cellBound_2 P hE .empty h).trans_eq
      (by rw [X.C.cellEqBot]; exact botIdentity_5 _ _))

private theorem etaleLamIdentity_3 (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) : X.etaleLam P (E ∩ F) = X.etaleLam P E * X.etaleLam P F := by
  rw [etaleLam, etaleLam, etaleLam, X.subLeS.2.1 E F hE hF, SumMapRangeIndexPolyTheory.arithmeticActionIdentity (X.univMembership_2 P hE) (X.univMembership_2 P hF)]

private theorem etaleLamIdentity (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : Disjoint E F) : X.etaleLam P (E ∪ F) = X.etaleLam P E + X.etaleLam P F := by
  rw [etaleLam, etaleLam, etaleLam, X.subLeS.2.2.1 E F hE hF h, SumMapRangeIndexPolyTheory.arithmeticActionIdentity_5 (X.univMembership_2 P hE) (X.univMembership_2 P hF)]

private theorem etaleLamIdentity_2 (P : IdealIndRenameBindData) {E F : Set (subringInProof B)} (hE : MeasurableSet E)
    (hF : MeasurableSet F) (h : E ∩ P.subringPadicAlgCl = F ∩ P.subringPadicAlgCl) : X.etaleLam P E = X.etaleLam P F := by
  have k : ∀ G, MeasurableSet G → X.etaleLam P G = X.etaleLam P (G ∩ P.subringPadicAlgCl) := fun G hG => by
    rw [← add_zero (X.etaleLam P (G ∩ P.subringPadicAlgCl)), ← X.etaleLamEqZero P (hG.diff (measurableSetSubring_9 P)) fun _ h => h.1.2 h.2,
      ← X.etaleLamIdentity P (hG.inter (measurableSetSubring_9 P)) (hG.diff (measurableSetSubring_9 P))
        (Set.disjoint_left.2 fun _ a b => b.2 a.2), Set.inter_union_diff]
  rw [k E hE, k F hF, h]

variable (p) in
private def ringHomBound (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) : Set (subringInProof B) :=
  {ω | ∃ h ∈ H, ∀ β, mvPolynomialEqZero (p := p) P D ω β = h β}

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableGtPow_2 (D : ℕ) : Measurable fun (ω : subringInProof B) (β : B) => ⌊(ω β).1 * (p : ℝ) ^ D⌋ :=
  measurable_pi_iff.2 fun _ => Measurable.floor (by fun_prop)

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetInProof_21 (D : ℕ) (k : B → ℤ) : MeasurableSet (maxIdentity (p := p) D k) :=
  measurableGtPow_2 (p := p) D (MeasurableSet.of_discrete (s := {k' : B → ℤ | ∀ β, k' β = k β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetInProof_20 (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) :
    MeasurableSet (ringHomBound p P D H) :=
  measurableGtPow_2 (p := p) D (MeasurableSet.of_discrete
    (s := {k : B → ℤ | ∃ h ∈ H, ∀ β, ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - k β = h β}))

variable (p) in
private def subMembership (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) : B → ℤ :=
  fun β => ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - h β

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem subMembershipMemSingletonIffEq (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) :
    ringHomBound p P D {h} = maxIdentity (p := p) D (subMembership p P D h) := by
  ext; simp only [ringHomBound, maxIdentity, subMembership, mvPolynomialEqZero, Set.mem_singleton_iff, exists_eq_left, Set.mem_setOf_eq]
  exact forall_congr' fun _ => by omega

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem disjointInProof_14 (P : IdealIndRenameBindData) (D : ℕ) {H H' : Set (B → ℕ)} (h : Disjoint H H') :
    Disjoint (ringHomBound p P D H) (ringHomBound p P D H') :=
  Set.disjoint_left.2 fun _ ⟨a, ha, singleIdentity⟩ ⟨b, hb, evalIdentity⟩ => Set.disjoint_left.1 h ha
    ((funext fun β => Nat.cast_injective ((singleIdentity β).symm.trans (evalIdentity β)) : a = b) ▸ hb)

variable (p B) in
private def box (P : IdealIndRenameBindData) (D : ℕ) : Finset (B → ℕ) := Fintype.piFinset fun _ =>
  Finset.range ((⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ - ⌊(P.A - P.R) * (p : ℝ) ^ D⌋).toNat + 1)

omit [Fact p.Prime] in
private theorem boxMembership_4 (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} (hω : ω ∈ P.subringPadicAlgCl) :
    ω ∈ ringHomBound p P D (box B p P D) := by
  have b : ∀ β, ⌊(P.A - P.R) * (p : ℝ) ^ D⌋ ≤ ⌊(ω β).1 * (p : ℝ) ^ D⌋ ∧
      ⌊(ω β).1 * (p : ℝ) ^ D⌋ ≤ ⌊(P.A + P.Δ) * (p : ℝ) ^ D⌋ := fun β => by
    have := hω.1 β; have := hω.2 β; unfold morGt at *
    exact ⟨Int.floor_mono (by gcongr; linarith), Int.floor_mono (by gcongr; linarith)⟩
  refine ⟨fun β => (mvPolynomialEqZero (p := p) P D ω β).toNat,
    Fintype.mem_piFinset.2 fun β => Finset.mem_range.2 ?_, fun β => ?_⟩ <;>
    have := b β <;> (try dsimp only) <;> unfold mvPolynomialEqZero <;> omega

omit [Fact p.Prime] in
private theorem boxEqInter (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) :
    ringHomBound p P D (H ∩ box B p P D) ∩ P.subringPadicAlgCl = ringHomBound p P D H ∩ P.subringPadicAlgCl := by
  ext ω
  refine ⟨fun ⟨⟨h, hh, e⟩, r⟩ => ⟨⟨h, hh.1, e⟩, r⟩, fun ⟨⟨h, hh, e⟩, r⟩ => ⟨?_, r⟩⟩
  obtain ⟨h', hb, e'⟩ := boxMembership_4 P D r
  exact ⟨h, ⟨hh, (funext fun β => Nat.cast_injective ((e β).symm.trans (e' β)) : h = h') ▸ hb⟩, e⟩

private theorem etaleLamIdentity_4 (P : IdealIndRenameBindData) (D : ℕ) (s : Finset (B → ℕ)) :
    ∑ h ∈ s, X.etaleLam P (ringHomBound p P D {h}) = X.etaleLam P (ringHomBound p P D s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (X.etaleLamEqZero P (measurableSetInProof_20 P D _) fun _ ⟨⟨_, h, _⟩, _⟩ => by simp at h).symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← X.etaleLamIdentity P (measurableSetInProof_20 P D _)
      (measurableSetInProof_20 P D _) (disjointInProof_14 P D (Set.disjoint_singleton_left.2 ha))]
    congr 1; ext; simp [ringHomBound, or_and_right, exists_or]

private theorem hMemBox (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) (ne : X.etaleLam P (ringHomBound p P D {h}) ≠ 0) :
    h ∈ box B p P D := by
  by_contra hb
  refine ne (X.etaleLamEqZero P (measurableSetInProof_20 P D _) ?_)
  rw [← boxEqInter, Set.singleton_inter_eq_empty.2 hb]
  exact fun _ ⟨⟨_, h, _⟩, _⟩ => h

private def measurableSetLeVolume (P : IdealIndRenameBindData) (D : ℕ) : (B → ℕ) →₀ (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd :=
  Finsupp.onFinset (box B p P D) (fun h => X.etaleLam P (ringHomBound p P D {h})) (X.hMemBox P D)

private theorem sumEqOne_7 (P : IdealIndRenameBindData) (D : ℕ) : (X.measurableSetLeVolume P D).sum (fun _ f => f) = 1 := by
  rw [measurableSetLeVolume, Finsupp.onFinset_sum _ fun _ => rfl, X.etaleLamIdentity_4,
    X.etaleLamIdentity_2 P (measurableSetInProof_20 P D _) .univ (by
      ext ω; exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨boxMembership_4 P D h.2, h.2⟩⟩),
    etaleLam, X.subLeS.1, SumMapRangeIndexPolyTheory.arithmeticActionEqEval]

private def matrixMembership (P : IdealIndRenameBindData) (D : ℕ) : SubalgebraEndIdemSupportIdentityData (X.FlipCondition P) (B → ℕ) where
  π := X.measurableSetLeVolume P D
  idem h := (X.etaleLamIdentity_3 P (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D _)).symm.trans
    (by rw [Set.inter_self]; rfl)
  supportIdentity h h' ne := (X.etaleLamIdentity_3 P (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D _)).symm.trans (by
    rw [(disjointInProof_14 P D (Set.disjoint_singleton.2 ne)).inter_eq]
    exact X.etaleLamEqZero P .empty Set.inter_subset_left)
  total := X.sumEqOne_7 P D

private theorem matrixMembershipEqArithmeticAction (P : IdealIndRenameBindData) (D : ℕ) (h : B → ℕ) :
    (X.matrixMembership P D).π h = SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (X.e (maxIdentity (p := p) D (subMembership p P D h))) :=
  congrArg (SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) ∘ X.e) (subMembershipMemSingletonIffEq P D h)

private theorem matrixMembershipEqCell (P : IdealIndRenameBindData) (D : ℕ) (H : Set (B → ℕ)) :
    (X.matrixMembership P D).intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell (ringHomBound p P D H)) := by
  classical
  have e : (X.matrixMembership P D).degreeOfEqMinpoly H = ∑ h ∈ box B p P D, if h ∈ H then X.etaleLam P (ringHomBound p P D {h}) else 0 :=
    Finsupp.onFinset_sum (X.hMemBox P D) fun _ => ite_self _
  rw [SubalgebraEndIdemSupportIdentityData.intermediateFieldGt, e, ← Finset.sum_filter, X.etaleLamIdentity_4,
    X.etaleLamIdentity_2 P (measurableSetInProof_20 P D _) (measurableSetInProof_20 P D H) (by
      rw [← boxEqInter P D H]; congr 2; ext; simp [and_comm]),
    X.subEqCell_2 P (measurableSetInProof_20 P D H)]

private theorem existsCommuteStab (P : IdealIndRenameBindData) {D : ℕ} {F : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → Ω.toSubmoduleSystem.subalgebraEnd}
    (hF : X.SubalgebraEndSupportCondition D F) (keep : ∀ ξ, F ξ ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P)) :
    ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ (X.FlipCondition P).toSubmoduleSystem.subalgebraEnd,
      (∀ ξ, SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) (F ξ) = idealSpan co ξ) ∧
      ∀ I h h', (X.matrixMembership P D).π h' * co I * (X.matrixMembership P D).π h ≠ 0 →
        ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I β := by
  refine SumMapRangeIndexPolyTheory.toRingHomIdentity (X.matrixMembership P D) _ _ fun h h' => ?_
  obtain ⟨co, hw, hvImpl⟩ := hF (subMembership p P D h) (subMembership p P D h')
  have matrixIdentity_5 := fun k => X.univMembership_2 P (measurableSetInProof_21 (p := p) D k)
  have m : ∀ I, co I ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) := SumMapRangeIndexPolyTheory.rangeNonneg co
    (subalgebraSubalgebraEnd _ _).toSubmodule fun ξ => by
      rw [← hvImpl, Subalgebra.mem_toSubmodule]; exact mul_mem (mul_mem (matrixIdentity_5 _) (keep ξ)) (matrixIdentity_5 _)
  refine ⟨co.mapRange (SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P)) SumMapRangeIndexPolyTheory.arithmeticActionEqZero,
    fun I hI β => ?_, fun ξ => ?_⟩
  · have := hw I (Finsupp.support_mapRange hI) β; simp only [subMembership] at this
    zify; linear_combination (-1 : ℤ) * this
  · rw [X.matrixMembershipEqArithmeticAction, X.matrixMembershipEqArithmeticAction, ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity (matrixIdentity_5 _) (keep ξ),
      ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity (mul_mem (matrixIdentity_5 _) (keep ξ)) (matrixIdentity_5 _), hvImpl, SumMapRangeIndexPolyTheory.idealSpanEqArithmeticAction _ _ m]

private theorem powPosCastPos_2 {D c : ℕ} {f : Ω.toSubmoduleSystem.subalgebraEnd} {β : B} (hf : ∀ a : ℝ,
      (X.C.cell {ω | a ≤ (ω β).1}).subInProof_3 f ≤ X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1})
    {k k' : B → ℤ} (h : k' β + c < k β) :
    X.e (maxIdentity (p := p) D k') * f * X.e (maxIdentity (p := p) D k) = 0 := by
  have idealMvPolynomial : ∀ a : ℝ, MeasurableSet {ω : subringInProof B | a ≤ (ω β).1} := fun a =>
    measurableSet_le measurable_const (by fun_prop)
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  refine ComplSubsetComplComplUnionTheory.subIff_8.1 (le_bot_iff.1 ?_)
  rw [Sub.mulIdentity_15, Sub.mulIdentity_15, X.subLeS.2.2.2.1 _ (measurableSetInProof_21 D k)]
  refine ((Sub.galoisConnectionSub _).monotone_l (((Sub.galoisConnectionSub f).monotone_l
    (X.expLeRange (measurableSetInProof_21 D k) (idealMvPolynomial (k β / (p : ℝ) ^ D)) fun ω hω => ?_)).trans
      (hf _))).trans ?_
  · rw [Set.mem_setOf_eq, div_le_iff₀ q, ← hω β]; exact Int.floor_le _
  rw [X.cellIdentity_13 (measurableSetInProof_21 D k') (idealMvPolynomial _), ← X.C.cellEqBot]
  refine X.expLeRange ((measurableSetInProof_21 D k').inter (idealMvPolynomial _)) .empty fun ω ⟨e, l⟩ => ?_
  rw [Set.mem_setOf_eq, ← sub_div, div_le_iff₀ q] at l
  have := Int.le_floor.2 (show ((k β - c : ℤ) : ℝ) ≤ (ω β).1 * (p : ℝ) ^ D by push_cast; exact l)
  rw [e β] at this; omega
end MatrixMvPolynomialMatrixZeroLocus

namespace SubalgebraEndPolyMeasurableSetCell
variable {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {D c : ℕ} (u : SubalgebraEndPolyMeasurableSetCell X D c) (P : IdealIndRenameBindData)
private theorem fMembershipMem (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    (u.U ξ).1 ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  X.fMembership_20 P (u.measurableSetCommute ξ) fun β a => (u.hCellIdentity_3 ξ β a).le

private theorem detDistinct (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    (u.U ξ)⁻¹.1 ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) :=
  X.fMembership_20 P (fun F hF => (u.measurableSetCommute ξ F hF).units_inv_left) fun β a => by
    conv_lhs => rw [← u.hCellIdentity_3 ξ β a]
    rw [← Sub.mulIdentity_15, Units.inv_mul, Sub.aIdentity_4]

private def detDistinct_7 (ξ : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : (X.FlipCondition P).toSubmoduleSystem.subalgebraEndˣ :=
  SumMapRangeIndexPolyTheory.subalgebraEnd_6 (u.U ξ) (u.fMembershipMem P ξ) (u.detDistinct P ξ)

private theorem matrixMembershipEqZero (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) (h h' : B → ℕ) (β : B)
    (hh : h β + (c + 1) < h' β) :
    (X.matrixMembership P D).π h' * ((u.detDistinct_7 P ε)⁻¹ * (u.detDistinct_7 P ξ)⁻¹ * u.detDistinct_7 P (ξ + ε)).1 * (X.matrixMembership P D).π h = 0 := by
  have w : ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 ∈ subalgebraSubalgebraEnd (X.submoduleMatrix_5 P) (X.M P) := by
    simpa only [Units.val_mul] using mul_mem (mul_mem (u.detDistinct P ε) (u.detDistinct P ξ)) (u.fMembershipMem P _)
  have : ((u.detDistinct_7 P ε)⁻¹ * (u.detDistinct_7 P ξ)⁻¹ * u.detDistinct_7 P (ξ + ε)).1 =
      SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) ((u.U ε)⁻¹ * (u.U ξ)⁻¹ * u.U (ξ + ε)).1 := by
    simp only [Units.val_mul]
    rw [SumMapRangeIndexPolyTheory.arithmeticActionIdentity (mul_mem (u.detDistinct P ε) (u.detDistinct P ξ)) (u.fMembershipMem P _),
      SumMapRangeIndexPolyTheory.arithmeticActionIdentity (u.detDistinct P ε) (u.detDistinct P ξ)]; rfl
  rw [X.matrixMembershipEqArithmeticAction, X.matrixMembershipEqArithmeticAction, this, ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity (X.univMembership_2 P (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_21 D _)) w,
    ← SumMapRangeIndexPolyTheory.arithmeticActionIdentity (mul_mem (X.univMembership_2 P (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_21 D _)) w)
      (X.univMembership_2 P (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_21 D _)),
    X.powPosCastPos_2 (u.castGtDistinct ξ ε β) (by simp only [MatrixMvPolynomialMatrixZeroLocus.subMembership]; omega), SumMapRangeIndexPolyTheory.arithmeticActionEqZero]
end SubalgebraEndPolyMeasurableSetCell

theorem primeLeIcc {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {D c : ℕ} (u : SubalgebraEndPolyMeasurableSetCell X D c) (P : IdealIndRenameBindData) :
    ∃ w : SubReadSurjReadData (X.FlipCondition P) j (c + 1),
      (∀ H : Set (B → ℕ),
        w.G.intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β})) ∧
      ∀ ξ S, S ≤ X.M P → (X.algebraicIndependentEqZero P S).subInProof_3 (w.U ξ).1 = X.algebraicIndependentEqZero P (S.subInProof_3 (u.U ξ).1) := by
  obtain ⟨co, hcoImpl, hh⟩ := X.existsCommuteStab P u.poly (u.fMembershipMem P)
  obtain ⟨optionEquivLeftCoeff, hIdealEqTop_4, hh'⟩ := X.existsCommuteStab P u.hGt_5 (u.detDistinct P)
  exact ⟨⟨X.matrixMembership P D, u.detDistinct_7 P, Units.ext ((congrArg (fun v : Ω.toSubmoduleSystem.subalgebraEndˣ =>
      SumMapRangeIndexPolyTheory.arithmeticActionImpl (X.diffSdiffSubsetLe P) v.1) u.zero).trans SumMapRangeIndexPolyTheory.arithmeticActionEqEval), co, optionEquivLeftCoeff, hcoImpl, hIdealEqTop_4,
    fun I h h' ne => ne.elim (hh I h h') (hh' I h h'), u.matrixMembershipEqZero P⟩,
    X.matrixMembershipEqCell P D, fun ξ S hS => SumMapRangeIndexPolyTheory.arithmeticActionIdentity_49 (u.fMembershipMem P ξ) hS⟩

omit [Fintype B] [DecidableEq B] [Fact p.Prime] in
private theorem castSubCastNatCast (P : IdealIndRenameBindData) (D : ℕ) {ω : subringInProof B} {β : B} {h : ℕ}
    (e : MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h) : |P.y ω β * (p : ℝ) ^ D - h| < 1 := by
  have := congrArg (Int.cast : ℤ → ℝ) e; push_cast [MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero] at this
  have := Int.floor_le ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((P.A + P.Δ) * (p : ℝ) ^ D)
  have := Int.floor_le ((ω β).1 * (p : ℝ) ^ D)
  have := Int.lt_floor_add_one ((ω β).1 * (p : ℝ) ^ D)
  rw [abs_lt, IdealIndRenameBindData.y, sub_mul]; constructor <;> linarith

omit [Fintype B] [DecidableEq B] in
private theorem comapIdentity_11 (D : ℕ) (d : B → ℕ) (β : B) :
    comapInProof p j D d β * (p : ℝ) ^ D * (p : ℝ) ^ j β = d β := by
  have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold comapInProof; rw [pow_add]; field_simp

omit [Fintype B] [DecidableEq B] in
private theorem powBoundInProof_448 (D : ℕ) {d : B → ℕ} {β : B} {h c : ℕ}
    (l : h * p ^ j β ≤ d β + c * p ^ j β) : (h : ℝ) ≤ comapInProof p j D d β * (p : ℝ) ^ D + c :=
  le_of_mul_le_mul_right (by rw [add_mul, comapIdentity_11]; exact_mod_cast l)
    (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)

omit [Fintype B] [DecidableEq B] in
private theorem oneLeCastOut (P : IdealIndRenameBindData) {D s : ℕ} (hs : s ≤ p ^ D) {ω : subringInProof B} {β : B} {h : ℕ}
    {d : B → ℕ} (e : MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h) (l : h * p ^ j β ≤ d β ∧ d β ≤ h * p ^ j β + s) :
    |P.y ω β - comapInProof p j D d β| ≤ 2 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le
  have q1Impl : (1 : ℝ) ≤ (p : ℝ) ^ D := one_le_pow₀ p1
  have j1Impl : (1 : ℝ) ≤ (p : ℝ) ^ j β := one_le_pow₀ p1
  have hs' : (s : ℝ) ≤ (p : ℝ) ^ D := by exact_mod_cast hs
  have l2Impl : (d β : ℝ) ≤ h * (p : ℝ) ^ j β + s := by exact_mod_cast l.2
  have a := abs_lt.1 (castSubCastNatCast P D e)
  have b1Impl : (h : ℝ) ≤ comapInProof p j D d β * (p : ℝ) ^ D := by
    simpa using powBoundInProof_448 (c := 0) D (by simpa using l.1)
  have b2Impl : comapInProof p j D d β * (p : ℝ) ^ D ≤ h + (p : ℝ) ^ D := le_of_mul_le_mul_right
    (by rw [comapIdentity_11, add_mul]; nlinarith) (by linarith)
  rw [abs_le]; constructor <;> nlinarith

namespace LiftSubLiftInfCellData
variable {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c s : ℕ} {w : SubReadSurjReadData M j c} {η : ℝ} (g : LiftSubLiftInfCellData w s η)
omit [Fintype B] in
private theorem mono : Monotone g.lift := fun S T h => by
  rw [← inf_eq_left.2 h, g.lift_inf]; exact inf_le_right

omit [Fintype B] in
private theorem liftEqSucc : g.lift ⊥ = ⊥ :=
  CompleteRankLattice.aEqBot ((g.logLePow ⊥).trans (by rw [FiniteMassSubmoduleSystem.rank_bot, mul_zero]))
end LiftSubLiftInfCellData

private theorem MatrixMvPolynomialMatrixZeroLocus.topIdentity_70 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) : X.algebraicIndependentEqZero P ⊤ = ⊤ :=
  top_unique ((SumMapRangeIndexPolyTheory.finrankBoundEqTop _).symm.trans_le ((subInProof_31 _ Unit).mono le_top))

private theorem MatrixMvPolynomialMatrixZeroLocus.oneBound_117 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (S : Ω.Sub Unit) : rank (X.algebraicIndependentEqZero P S) ≤ 1 := by
  have t : rank (⊤ : Ω.Sub Unit) = 1 := by
    rw [← X.C.hCellEqTop, ← subCardEq, X.C.hCellEqReal _ .univ, X.law, existsCastSubmatrix]; simp
  refine (SumMapRangeIndexPolyTheory.finrankBoundIdentity _ S).trans_le ?_
  linarith [strictMono_rank.monotone (le_top : S ⊓ X.M P ≤ ⊤),
    strictMono_rank.monotone (bot_le : ⊥ ≤ S ⊓ X.submoduleMatrix_5 P), FiniteMassSubmoduleSystem.rank_bot (M := Ω) (ι := Unit)]

private theorem sumIdentity_180 (T : Finset B) (ω : subringInProof B) : natDegreeNeEval (aevalIdentity_3 T) 0 ω = ∑ β ∈ T, (ω β).1 := by
  simp [natDegreeNeEval, aevalIdentity_3, apply_ite, ite_mul, Finset.sum_ite_mem]

section Mod
variable {X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ} {P : IdealIndRenameBindData} {D c s : ℕ} {η : ℝ} {w : SubReadSurjReadData (X.FlipCondition P) j (c + 1)}
  (g : LiftSubLiftInfCellData w s η) (hw : ∀ H : Set (B → ℕ),
    w.G.intermediateFieldGt H = X.algebraicIndependentEqZero P (X.C.cell {ω | ∃ h ∈ H, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β}))

omit [DecidableEq B] [Fact p.Prime] in
private theorem measurableSetBound (d : B → ℕ) :
    MeasurableSet (P.subringPadicAlgCl ∩ {ω : subringInProof B | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2}) :=
  (MatrixMvPolynomialMatrixZeroLocus.measurableSetSubring_9 P).inter (by unfold IdealIndRenameBindData.y; measurability)

include hw
private theorem cellBound_4 {H : Set (B → ℕ)} {F : Set (subringInProof B)} (hF : MeasurableSet F)
    (h : MatrixMvPolynomialMatrixZeroLocus.ringHomBound p P D H ∩ P.subringPadicAlgCl ⊆ F) : w.G.intermediateFieldGt H ≤ X.algebraicIndependentEqZero P (X.C.cell F) :=
  (hw H).trans_le (X.cellBound_2 P (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_20 P D H) hF h)

private theorem liftBound_2 (hs : s ≤ p ^ D) (d : B → ℕ) :
    g.a.G.intermediateFieldGt {d} ≤
      g.lift (X.algebraicIndependentEqZero P (X.C.cell (P.subringPadicAlgCl ∩ {ω | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2}))) :=
  (g.liftBound d).trans (g.mono (cellBound_4 hw (measurableSetBound d)
    fun _ ⟨⟨_, l, e⟩, r⟩ => ⟨r, fun β => oneLeCastOut P hs (e β) (l β)⟩))

private theorem liftLeComap (hs : s ≤ p ^ D) (E : Set (subringInProof B)) (hE : MeasurableSet E) :
    g.lift (X.algebraicIndependentEqZero P (X.C.cell E)) ≤
      g.a.G.intermediateFieldGt {d | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2} := by
  refine (g.mono ?_).trans
    ((g.liftLePow {h | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, MatrixMvPolynomialMatrixZeroLocus.mvPolynomialEqZero (p := p) P D ω β = h β}).trans
      (g.a.G.sBoundSubLe fun d ⟨h, ⟨ω, m, e⟩, l⟩ _ =>
        ⟨ω, m, fun β => oneLeCastOut P hs (e β) (l β)⟩))
  rw [hw]
  refine X.cellBound_2 P hE (MatrixMvPolynomialMatrixZeroLocus.measurableSetInProof_20 P D _) fun ω m => ?_
  obtain ⟨h, -, e⟩ := MatrixMvPolynomialMatrixZeroLocus.boxMembership_4 P D m.2
  exact ⟨h, ⟨ω, m, e⟩, e⟩

private theorem top (hs : s ≤ p ^ D) (d : B → ℕ) (hd : g.a.G.π d ≠ 0) (β : B) :
    comapInProof p j D d β ≤ P.R + P.Δ + 2 := by
  by_contra hlt
  have : P.subringPadicAlgCl ∩ {ω : subringInProof B | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2} = ∅ :=
    Set.subset_empty_iff.1 fun ω ⟨r, n⟩ => hlt <| by
      obtain ⟨⟨a1, a2⟩, b1Impl, b2Impl⟩ := And.intro (r.1 β) (r.2 β)
      obtain ⟨c1, c2⟩ := abs_le.1 (n β)
      unfold IdealIndRenameBindData.y morGt at *; linarith
  refine hd (ComplSubsetComplComplUnionTheory.subIff_8.1 (le_bot_iff.1 ?_))
  rw [← g.a.G.inlIdentitySumEqSingleEq, ← SubalgebraEndIdemSupportIdentityData.intermediateFieldGt]
  refine (liftBound_2 g hw hs d).trans_eq ?_
  rw [this, X.C.cellEqBot, show X.algebraicIndependentEqZero P ⊥ = ⊥ from botIdentity_5 _ _, g.liftEqSucc]

private theorem move (u : SubalgebraEndPolyMeasurableSetCell X D c) (hc : c + 2 ≤ p ^ D)
    (hU : ∀ ξ S, S ≤ X.M P → (X.algebraicIndependentEqZero P S).subInProof_3 (w.U ξ).1 = X.algebraicIndependentEqZero P (S.subInProof_3 (u.U ξ).1))
    (z : B → ℤ) (T : Finset B) (d : B → ℕ) (a : ℝ)
    (ha : a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapInProof p j D d β)) :
    (g.a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan g.a.T (WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)) ≤
      g.lift (X.algebraicIndependentEqZero P (X.Y z (aevalIdentity_3 T) 0 a)) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · rw [X.fix _ _ _ _ fun β => by simp [aevalIdentity_3], X.oneIdentity_7,
      Set.eq_univ_of_forall (s := {ω : subringInProof B | a ≤ natDegreeNeEval (aevalIdentity_3 ∅) 0 ω}) fun ω => by
        simpa [natDegreeNeEval, aevalIdentity_3] using ha, X.C.hCellEqTop, X.topIdentity_70,
      g.lift_top]
    exact le_top
  have q : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have hc' : (c : ℝ) + 2 ≤ (p : ℝ) ^ D := by exact_mod_cast hc
  have matrixInProof_89 : MeasurableSet {ω : subringInProof B | a + c / (p : ℝ) ^ D ≤ natDegreeNeEval (aevalIdentity_3 T) 0 ω} :=
    measurableSet_le measurable_const (by unfold natDegreeNeEval; fun_prop)
  have incl : MatrixMvPolynomialMatrixZeroLocus.ringHomBound p P D {h | ∀ β, h β * p ^ j β ≤ d β + (c + 1) * p ^ j β} ∩ P.subringPadicAlgCl ⊆
      P.subringInProof_28 ∩ {ω | a + c / (p : ℝ) ^ D ≤ natDegreeNeEval (aevalIdentity_3 T) 0 ω} := fun ω ⟨⟨h, l, e⟩, r⟩ => by
    refine ⟨fun β => ⟨(r.1 β).1, (r.2 β).1⟩, ?_⟩
    have hb : ∀ β, P.A + P.Δ - 3 - comapInProof p j D d β + 2 ≤ (ω β).1 := fun β => by
      have h1 := (abs_lt.1 (castSubCastNatCast P D (e β))).2
      have h2 := powBoundInProof_448 D (l β)
      unfold IdealIndRenameBindData.y at h1; push_cast at h2; nlinarith
    have s := Finset.sum_le_sum fun β (_ : β ∈ T) => hb β
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at s
    have : (1 : ℝ) ≤ T.card := by exact_mod_cast hT.card_pos
    have : (c : ℝ) / (p : ℝ) ^ D ≤ 1 := (div_le_one q).2 (by linarith)
    rw [Set.mem_setOf_eq, sumIdentity_180]; linarith
  refine (g.move _ d).trans (g.mono (((Sub.galoisConnectionSub _).monotone_l
    (cellBound_4 hw ((MatrixMvPolynomialMatrixZeroLocus.measurableSetSubring_8 P).inter matrixInProof_89) incl)).trans ?_))
  rw [hU _ _ (X.expLeRange ((MatrixMvPolynomialMatrixZeroLocus.measurableSetSubring_8 P).inter matrixInProof_89) (MatrixMvPolynomialMatrixZeroLocus.measurableSetSubring_8 P) Set.inter_subset_left)]
  refine (subInProof_31 _ Unit).mono (((Sub.galoisConnectionSub _).monotone_l ?_).trans
    ((u.pt z T _).trans_eq (by rw [add_sub_cancel_right])))
  rw [X.oneIdentity_7]; exact X.expLeRange ((MatrixMvPolynomialMatrixZeroLocus.measurableSetSubring_8 P).inter matrixInProof_89) matrixInProof_89 Set.inter_subset_right
end Mod

theorem atTopInProof_4 (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) {P : IdealIndRenameBindData} (hP : P.SubringLamCondition j κ) (c : ℕ) :
    ∀ᶠ D in atTop, Nonempty (SubalgebraEndPolyMeasurableSetCell X D c) → Nonempty (distLeAdd X P D) := by
  have hAevalGt : 0 < P.Δ := pos_of_mul_pos_right (by linarith [hP.factorialBound]) hP.ε_pos.le
  have hη : 0 < P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B) :=
    mul_pos (pow_pos hP.ε_pos 2) (mul_pos hP.r_pos (pow_pos hAevalGt _))
  obtain ⟨s, hs⟩ := existsOutPrime_2 (p := p) j (c + 1) hη
  filter_upwards [eventually_ge_atTop (max s (c + 2))] with D hD ⟨u⟩
  have hq : D < p ^ D := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  have hs' : s ≤ p ^ D := by omega
  obtain ⟨w, hw, hU⟩ := primeLeIcc u P
  obtain ⟨g⟩ := hs _ w
  exact ⟨{
    N := g.N
    a := g.a
    lift := fun S => g.lift (X.algebraicIndependentEqZero P S)
    mono := g.mono.comp (subInProof_31 _ Unit).mono
    lift_inf := fun S S' h => by
      rw [show X.algebraicIndependentEqZero P (S ⊓ S') = X.algebraicIndependentEqZero P S ⊓ X.algebraicIndependentEqZero P S' from
        leInfSubmoduleSystemEq (X.diffSdiffSubsetLe P) (by rw [Sub.nIdentity]; exact h), g.lift_inf]
    hLiftIdentity := fun S => congrArg g.lift (SumMapRangeIndexPolyTheory.leAntisymmInfLeLeftEq _ S)
    lift_top := by simp only [X.topIdentity_70, g.lift_top]
    hLiftBound := fun S => (SumMapRangeIndexPolyTheory.finrankBoundIdentity _ S).symm.trans_le (g.hLiftBound _)
    logLePow := fun S => (g.logLePow _).trans (by
      rw [← SumMapRangeIndexPolyTheory.finrankBoundIdentity (X.diffSdiffSubsetLe P) S]; nlinarith [X.oneBound_117 P S])
    top := top g hw hs'
    liftBound_2 := liftBound_2 g hw hs'
    liftLeComap := liftLeComap g hw hs'
    move := move g hw u (by omega) hU }⟩

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
