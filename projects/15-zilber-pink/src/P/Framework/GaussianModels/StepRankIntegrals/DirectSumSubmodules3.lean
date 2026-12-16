module
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas3
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Isomorphic

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework.IsomTendstoInvNatNhdsZeroTheory
open ClosedSubmoduleSystem GenDirectSumSubmodulesMatrixSubCases

variable {T : ClosedSubmoduleSystem} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

private theorem closedNIdentityMem_3 : T.o ∈ T.C Unit := by
  simpa only [ClosedSubmoduleSystem.nIdentity] using (hSSIdentityMem : T.o.pow Unit ∈ T.C Unit)

private theorem evalMembership_11 (hU : ∀ a, U a ∈ T.L Unit) (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι) : e.eval U ∈ T.C ι :=
  T.L_le_C ι (T.toLatticeSystem.evalBoundInProof_2 hU e)

theorem isomMem (φ : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ S ∈ T.L ι := T.sup_scale_mem_L φ S hS

theorem supAssocSupEqRightEq_2 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.subInProof φ (T.subInProof φ' S) = T.subInProof φ S := by
  unfold ClosedSubmoduleSystem.subInProof; rw [sup_assoc, sup_eq_right.2 (subAddCancelSubNonnegLe h hSSIdentityMem)]

theorem supSupDistribRightEq (φ : ℝ) (S X : T.Sub ι) : T.subInProof φ (S ⊔ X) = T.subInProof φ S ⊔ T.subInProof φ X := by
  unfold ClosedSubmoduleSystem.subInProof; exact sup_sup_distrib_right _ _ _

theorem monotoneSubmoduleSystemEq (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.subInProof φ (S.map t) = (T.subInProof φ S).map t ⊔ T.scale φ (T.o.pow κ) := by
  have hle : (T.scale φ (T.o.pow ι)).map t ≤ T.scale φ (T.o.pow κ) := by
    rw [univIdentitySupIdentityEq φ closedNIdentityMem_3, univIdentitySupIdentityEq φ closedNIdentityMem_3]; exact SubmoduleSystem.Sub.arithmeticActionSumMemLe t _
  unfold ClosedSubmoduleSystem.subInProof; rw [SubmoduleSystem.Sub.subDirectSumSubmodules, sup_assoc, sup_eq_right.2 hle]

theorem directSumSubmodulesIdentity_16 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.subInProof φ (S.directSum B) =
    (T.subInProof φ S).directSum (T.subInProof φ B) := by
  unfold ClosedSubmoduleSystem.subInProof; rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_5, SubmoduleSystem.Sub.directSumSubmodulesIdentity_2, directSumSubmodulesIdentity_7 φ hSSIdentityMem hSSIdentityMem]

theorem subIdentity_22 (φ t : ℝ) (hS : S ∈ T.C ι) : T.subInProof φ (T.scale t S) = T.scale t (T.subInProof (φ - t) S) :=
    T.scale_sup_scale t φ S hS

theorem sMembership_21 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → GenDirectSumSubmodulesMatrixSubCases ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.toLatticeSystem.evalBoundInProof_2 hU (e n)) (EMetricSpaceEqOfEdistEqZeroTheory.filterIff.1 h)

theorem sMembership_25 (gen : T.toLatticeSystem.GeneralPositionImpl U) (hS : S ∈ T.L ι) : S ∈ isAlgClosedIsLocalRing (M := T.toCompleteMeasuredSubmoduleSystem) U ι := by
  have h : ∀ n : ℕ, ∃ e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine GenDirectSumSubmodulesMatrixSubCases.algebraicIndependentIffIsAlgebraic_2.2 ⟨e, EMetricSpaceEqOfEdistEqZeroTheory.filterIff.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem evalIdentity_252 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : GenDirectSumSubmodulesMatrixSubCases ℤ A ι) :
    (e.eval fun a => T.scale t (U a)) = T.scale t (e.eval U) := by
  induction e with
  | gen a => rfl
  | directSumSubmodules e e' ih ih' =>
    simp only [GenDirectSumSubmodulesMatrixSubCases.eval]; rw [ih, ih', directSumSubmodulesIdentity_7 t (evalMembership_11 hU e) (evalMembership_11 hU e')]
  | map g _ e ih => simp only [GenDirectSumSubmodulesMatrixSubCases.eval]; rw [ih, mapMatrixEqUnits t g (evalMembership_11 hU e)]
  | elimFromRows g e e' ih ih' =>
    simp only [GenDirectSumSubmodulesMatrixSubCases.eval]; rw [ih, ih', comapSubmoduleIdentity_8 t g (evalMembership_11 hU e) (evalMembership_11 hU e')]

theorem tendstoGtEval_4 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → GenDirectSumSubmodulesMatrixSubCases ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.scale t (U a)) atTop (𝓝 (T.scale t S)) := by
  have hS := T.L_le_C ι (sMembership_21 hU h)
  refine (?_ : Tendsto (fun n => T.scale t ((e n).eval U)) atTop _).congr
      fun n => (evalIdentity_252 hU t (e n)).symm
  rw [EMetricSpaceEqOfEdistEqZeroTheory.filterIff] at h ⊢
  refine h.congr fun n => ?_
  rw [relEqENNReal t (evalMembership_11 hU _) hS, relEqENNReal t hS (evalMembership_11 hU _)]

variable (U V) in
structure SymMapSymSymMapData : Prop where
  gen : T.toLatticeSystem.GeneralPositionImpl U
  mem : ∀ a, V a ∈ T.L Unit
  isom : RelEvalCondition (M := T.toCompleteMeasuredSubmoduleSystem) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.scale t (U a) ∧ V a' = T.scale t (V a)

namespace SymMapSymSymMapData
variable (c : SymMapSymSymMapData U V)
include c

theorem existsIsomSMembership (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨S', h⟩ := c.isom.existsIsomSMembership (sMembership_25 c.gen hS)
  obtain ⟨e, -, he⟩ := tendstoGtEval_3.1 h
  exact ⟨S', sMembership_21 c.mem he, h⟩

theorem baseMem_2 : (T.o.pow ι, T.o.pow ι) ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨a, hU, hV⟩ := c.base
  have h := evalIdentityEvalMembershipMem (M := T.toCompleteMeasuredSubmoduleSystem) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem shiftCompDef (t : ℝ) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    (T.scale t S, T.scale t S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι := by
  obtain ⟨e, hU, hV⟩ := tendstoGtEval_3.1 h
  choose f hfU hfVImpl using fun a => c.shift t a
  have toFunFinsupp : U ∘ f = fun a => T.scale t (U a) := funext hfU
  have eVImpl : V ∘ f = fun a => T.scale t (V a) := funext hfVImpl
  refine tendstoGtEval_3.2 ⟨fun n => (e n).genDirectSumSubmodules f, ?_, ?_⟩
  · simp only [GenDirectSumSubmodulesMatrixSubCases.evalIdentity_73, toFunFinsupp]; exact tendstoGtEval_4 c.gen.1 t hU
  · simp only [GenDirectSumSubmodulesMatrixSubCases.evalIdentity_73, eVImpl]; exact tendstoGtEval_4 c.mem t hV

theorem baseMem_3 (φ : ℝ) (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    (T.subInProof φ S, T.subInProof φ S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι :=
        subSubMemMem h (c.shiftCompDef φ c.baseMem_2)
end SymMapSymSymMapData

variable (U V) in
structure SubInfinitePlaceBasicTagCases (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  subInProof : ∀ φ, (T.subInProof φ S, T.subInProof φ S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι

namespace SubInfinitePlaceBasicTagCases

theorem reflImpl (gen : T.toLatticeSystem.GeneralPositionImpl U) (hS : S ∈ T.C ι) : SubInfinitePlaceBasicTagCases U U S S :=
    ⟨hS, hS, fun φ => sMembership_25 gen (isomMem φ hS)⟩

theorem submoduleEqTop (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : SubInfinitePlaceBasicTagCases U V (S ⊔ X) (S' ⊔ X') :=
    ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
  rw [supSupDistribRightEq, supSupDistribRightEq]; exact subSubMemMem (h.subInProof φ) (h'.subInProof φ)⟩

theorem directSumSubmodules (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V B B') : SubInfinitePlaceBasicTagCases U V (S.directSum B) (S'.directSum B') :=
    ⟨T.directSum_mem_C _ h.left _ h'.left, T.directSum_mem_C _ h.right _ h'.right, fun φ => by
  rw [directSumSubmodulesIdentity_16, directSumSubmodulesIdentity_16]; exact directSumSubmodulesMembership (h.subInProof φ) (h'.subInProof φ)⟩
end SubInfinitePlaceBasicTagCases

namespace SymMapSymSymMapData
variable (c : SymMapSymSymMapData U V)
include c

theorem hSBaseMem (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ evalDistinctEqComapSubmodule (M := T.toCompleteMeasuredSubmoduleSystem) U V ι) :
    SubInfinitePlaceBasicTagCases U V S S' := ⟨hS, hS', fun φ => c.baseMem_3 φ h⟩

theorem genMem (a : A) : SubInfinitePlaceBasicTagCases U V (U a) (V a) :=
    c.hSBaseMem (T.L_le_C Unit (c.gen.1 a)) (T.L_le_C Unit (c.mem a))
    (evalMembership_2 (M := T.toCompleteMeasuredSubmoduleSystem) (GenDirectSumSubmodulesMatrixSubCases.gen a : GenDirectSumSubmodulesMatrixSubCases ℤ A Unit))

theorem subtypeInProof : SubInfinitePlaceBasicTagCases U V (T.o.pow ι) (T.o.pow ι) :=
    c.hSBaseMem hSSIdentityMem hSSIdentityMem c.baseMem_2

theorem existsMemHS (hS : S ∈ T.C ι) : ∃ S', SubInfinitePlaceBasicTagCases U V S S' := by
  choose W withTopInProof_6 hTotalDegreeLeG using fun n : ℕ => c.existsIsomSMembership (isomMem n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.scale n (T.o.pow ι) := fun n => by
    have h := c.baseMem_3 (n : ℝ) (hTotalDegreeLeG (n + 1))
    rw [supAssocSupEqRightEq_2 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.isomorphicImpl (hTotalDegreeLeG n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W withTopInProof_6 step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.baseMem_3 φ (hTotalDegreeLeG n)
  rwa [← hlim n, show S' ⊔ T.scale n (T.o.pow ι) = T.subInProof n S' from rfl, supAssocSupEqRightEq_2 hn, supAssocSupEqRightEq_2 hn] at h

theorem idealIdentity_5 (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.rel_eq_iSup_rel_sup_scale S h.left X h'.left, T.rel_eq_iSup_rel_sup_scale S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.idealIdentity_5 (subSubMemMem (h.subInProof n) (h'.subInProof n)) (h'.subInProof n)
  rw [← supSupDistribRightEq, ← supSupDistribRightEq] at e
  exact e

theorem valuationIffComap (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.idealIdentity_5 h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.rel_eq_zero_of_le hle),
    fun hle => T.strict (by rw [e]; exact T.rel_eq_zero_of_le hle)⟩

theorem isomorphicImpl (h : SubInfinitePlaceBasicTagCases U V S S') (h' : SubInfinitePlaceBasicTagCases U V S X') : S' = X' :=
    le_antisymm ((c.valuationIffComap h h').2 le_rfl) ((c.valuationIffComap h' h).2 le_rfl)

theorem baseMem (t : Matrix κ ι ℤ) (h : SubInfinitePlaceBasicTagCases U V S S') : SubInfinitePlaceBasicTagCases U V (S.map t) (S'.map t) :=
    ⟨T.map_mem_C t S h.left, T.map_mem_C t S' h.right, fun φ => by
  rw [monotoneSubmoduleSystemEq, monotoneSubmoduleSystemEq]; exact subMem t (h.subInProof φ) (c.shiftCompDef φ c.baseMem_2)⟩

theorem subIdentity_83 (t : ℝ) (h : SubInfinitePlaceBasicTagCases U V S S') : SubInfinitePlaceBasicTagCases U V (T.scale t S) (T.scale t S') :=
    ⟨T.scale_mem_C t S h.left, T.scale_mem_C t S' h.right, fun φ => by
  rw [subIdentity_22 φ t h.left, subIdentity_22 φ t h.right]; exact c.shiftCompDef t (h.subInProof (φ - t))⟩

theorem sInProof {f : A → A} {S'' : T.Sub ι} (h : SubInfinitePlaceBasicTagCases U (U ∘ f) S S') (h' : SubInfinitePlaceBasicTagCases U V S' S'') :
    SubInfinitePlaceBasicTagCases U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.sMembership_6 (h.subInProof φ) (h'.subInProof φ)⟩

theorem comapSubmodule_9 (gEqInl : ∀ Y' ∈ T.C ι, ∃ Y, SubInfinitePlaceBasicTagCases U V Y Y') (t : Matrix κ ι ℤ)
    (h : SubInfinitePlaceBasicTagCases U V S S')
    (h' : SubInfinitePlaceBasicTagCases U V B B') : SubInfinitePlaceBasicTagCases U V (S ⊓ B.comap t) (S' ⊓ B'.comap t) := by
  obtain ⟨Y', hY⟩ := c.existsMemHS (T.inf_comap_mem_C t S h.left B h'.left)
  obtain ⟨Z, hZImpl⟩ := gEqInl _ (T.inf_comap_mem_C t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.comap t by rwa [← e]
  refine le_antisymm (le_inf ((c.valuationIffComap hY h).2 inf_le_left) (SubmoduleSystem.Sub.comapSubmoduleIff.1
    ((c.valuationIffComap (c.baseMem t hY) h').2 (SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right)))) ?_
  refine (c.valuationIffComap hZImpl hY).2 (le_inf ((c.valuationIffComap hZImpl h).1 inf_le_left) (SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_))
  exact (c.valuationIffComap (c.baseMem t hZImpl) h').1 (SubmoduleSystem.Sub.comapSubmoduleIff.2 inf_le_right)

open Classical in
def eNNRealIdentity (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.existsMemHS h).choose else S

theorem diteEqLeft (hS : S ∈ T.C ι) : SubInfinitePlaceBasicTagCases U V S (c.eNNRealIdentity S) := by
  unfold SymMapSymSymMapData.eNNRealIdentity; simp only [hS, ↓reduceDIte]; exact (c.existsMemHS hS).choose_spec

theorem isomorphicEq (h : SubInfinitePlaceBasicTagCases U V S S') : c.eNNRealIdentity S = S' := c.isomorphicImpl (c.diteEqLeft h.left) h
end SymMapSymSymMapData

end ArithmeticProofFramework.IsomTendstoInvNatNhdsZeroTheory
