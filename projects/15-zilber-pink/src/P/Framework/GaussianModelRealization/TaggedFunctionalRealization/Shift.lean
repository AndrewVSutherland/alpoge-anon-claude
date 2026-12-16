module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Isomorphic
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder

@[expose] public section

open Filter Topology
open scoped ENNReal ArithmeticProofFramework.EMetricSpaceEqOfEdistEqZeroTheory
noncomputable section
namespace ArithmeticProofFramework
universe u
open SubmoduleSystem SubmoduleSystem.Sub GenDirectSumSubmodulesMatrixSubCases

structure SubIsomFinIsomData {R : Type} [CommRing R] (M : CompleteMeasuredSubmoduleSystem.{u} R) (A : Type) where
  U : A → M.toSubmoduleSystem.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, RelEvalCondition U (U ∘ σ s)
  hAddIdentity_3 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  hEqInProof_4 : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  hRelEqENNReal : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace SubIsomFinIsomData
variable {R : Type} [CommRing R] {M : CompleteMeasuredSubmoduleSystem.{u} R} {A : Type} (X : SubIsomFinIsomData M A) {ι κ : Type} [Fintype ι]
  [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toSubmoduleSystem.Sub ι) where
  carrier := isAlgClosedIsLocalRing X.U ι
  supClosed' _ h _ h' := subSubMemMem h h'
  infClosed' _ h _ h' := subMem_2 h h'

def submoduleInProof_228 (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).existsIsomSMembership S.2).choose,
    evalIdentityMem ((X.isom s).existsIsomSMembership S.2).choose_spec⟩

theorem submoduleMembership_110 (s : ℝ) (S : X.L ι) :
    (S.1, (X.submoduleInProof_228 s S).1) ∈ evalDistinctEqComapSubmodule X.U (X.U ∘ X.σ s) ι := by
  exact ((X.isom s).existsIsomSMembership S.2).choose_spec
theorem submoduleIdentity_162 {s : ℝ} {S : X.L ι} {S' : M.toSubmoduleSystem.Sub ι}
    (h : (S.1, S') ∈ evalDistinctEqComapSubmodule X.U (X.U ∘ X.σ s) ι) :
    (X.submoduleInProof_228 s S).1 = S' := by
  exact (X.isom s).isomorphicImpl (X.submoduleMembership_110 s S) h
theorem submoduleIdentity_69 (s t : ℝ) (S : X.L ι) :
    X.submoduleInProof_228 (s + t) S = X.submoduleInProof_228 s (X.submoduleInProof_228 t S) := by
  have h := (X.isom s).sMembership_6 (X.submoduleMembership_110 t S) (X.submoduleMembership_110 s _)
  exact Subtype.ext (X.submoduleIdentity_162 (by simpa only [Function.comp_def, X.hAddIdentity_3] using h))
theorem submoduleIdentity_75 (S : X.L ι) : X.submoduleInProof_228 0 S = S := by
  exact Subtype.ext (X.submoduleIdentity_162 (by simp only [Function.comp_def, X.hEqInProof_4]; exact S.2))
def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.submoduleInProof_228 s
  invFun := X.submoduleInProof_228 (-s)
  left_inv S := by rw [← submoduleIdentity_69, neg_add_cancel, submoduleIdentity_75]
  right_inv S := by rw [← submoduleIdentity_69, add_neg_cancel, submoduleIdentity_75]
  map_rel_iff' := (X.isom s).valuationIffComap (X.submoduleMembership_110 s _) (X.submoduleMembership_110 s _)

theorem submoduleIdentity_185 (s : ℝ) (a : A) :
    (X.submoduleInProof_228 s ⟨(X.U a).pow ι, evalIdentityEvalMembershipMem a⟩).1 = (X.U (X.σ s a)).pow ι := by
  exact X.submoduleIdentity_162 (evalIdentityEvalMembershipMem a)
theorem relDistinct_16 {S : M.toSubmoduleSystem.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := edistStrictBound hS one_pos
  have h₁ := relDistinct_12 (V := fun _ => X.U X.o) (fun a => (X.fin a).1) e
  have h₂ := relDistinct_12 (U := fun _ => X.U X.o) (fun a => (X.fin a).2) e
  rw [evalIdentity_101] at h₁ h₂
  exact ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(le_self_add.trans_lt he).ne_top, h₁⟩)
      (M.relBound_2 _ _ _),
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h₂, (le_add_self.trans_lt he).ne_top⟩)
      (M.relBound_2 _ _ _)⟩
theorem relEqENNReal_49 {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.relEqCard, X.hRelEqENNReal s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]
def finRelDistinct : LatticeSystem.{u} R where
  toCompleteMeasuredSubmoduleSystem := M
  o := X.U X.o
  L := X.L
  pow_mem _ _ := evalIdentityEvalMembershipMem X.o
  fin _ h := X.relDistinct_16 h
  inf_comap_mem t _ h _ h' := comapSubmoduleMembership t h h'
  map_sup_mem t _ h _ h' := subMem t h h'
  map_mem' _ s htsImpl :=
    ⟨fun _ h => tendstoGtMem (matrixIff_11.2 ⟨s, htsImpl⟩) h, fun _ h => comapSubmoduleMembership_3 htsImpl h⟩
  directSum_mem _ h _ h' := directSumSubmodulesMembership h h'
  closed _ _ h hlim := isClosedInProof_7.mem_of_tendsto (EMetricSpaceEqOfEdistEqZeroTheory.filterIff.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.submoduleIdentity_69 s t
  rel_shift_shift s _ _ S T := (X.isom s).idealIdentity_5 (X.submoduleMembership_110 s S) (X.submoduleMembership_110 s T)
  pow_le_shift_and_rel_eq s _ _ hs :=
    ⟨sBound_12 (X.chain s hs) (X.submoduleMembership_110 s ⟨_, evalIdentityEvalMembershipMem X.o⟩),
      (congrArg (M.rel · _) (X.submoduleIdentity_185 s X.o)).trans (X.relEqENNReal_49 hs)⟩
  shift_map_sup s _ _ _ _ t S B :=
    X.submoduleIdentity_162 (subMem t (X.submoduleMembership_110 s S) (X.submoduleMembership_110 s B))
  shift_inf_comap s _ _ _ _ t S B :=
    X.submoduleIdentity_162 (comapSubmoduleMembership t (X.submoduleMembership_110 s S) (X.submoduleMembership_110 s B))
  shift_map_and_comap r _ _ _ _ _ _ s htsImpl S :=
    ⟨X.submoduleIdentity_162 (tendstoGtMem (matrixIff_11.2 ⟨s, htsImpl⟩) (X.submoduleMembership_110 r S)),
      X.submoduleIdentity_162 (comapSubmoduleMembership_3 htsImpl (X.submoduleMembership_110 r S))⟩
  shift_directSum r _ _ _ _ S B :=
    X.submoduleIdentity_162 (directSumSubmodulesMembership (X.submoduleMembership_110 r S) (X.submoduleMembership_110 r B))

theorem negNegEq (φ : ℝ) (ι : Type) [Fintype ι] : X.finRelDistinct.subInProof_45 φ ι = (X.U (X.σ (-φ) X.o)).pow ι := by
  exact X.submoduleIdentity_185 (-φ) X.o
theorem gen : X.finRelDistinct.GeneralPositionImpl X.U := by
  exact ⟨fun a => evalMembership_2 (GenDirectSumSubmodulesMatrixSubCases.gen a), fun _ _ _ hS _ hε => edistStrictBound hS hε⟩
theorem shiftIdentity_12 (s : ℝ) (a : A) (h : X.U a ∈ X.finRelDistinct.L Unit) :
    (X.finRelDistinct.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := by
  exact X.submoduleIdentity_162 (S := ⟨_, h⟩) (evalMembership_2 (GenDirectSumSubmodulesMatrixSubCases.gen a))
theorem tendstoGtRel_10 {α : Type} {l : Filter α} {V V' : α → M.toSubmoduleSystem.Sub Unit}
    (h : ∀ a, M.CondSuccCondition l (fun _ => X.U a) V) (h' : ∀ a, M.CondSuccCondition l V' fun _ => X.U a) {S : M.toSubmoduleSystem.Sub ι}
    (hS : S ∈ X.L ι) :
    Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := edistStrictBound hS (ENNReal.half_pos hε.ne')
  have h₁ := evalGt_12 (U := fun _ => X.U) (V := fun x _ => V x) h e
  have h₂ := evalGt_12 (U := fun x _ => V' x) (V := fun _ => X.U) h' e
  simp only [evalIdentity_101] at h₁ h₂
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (by simpa using h₁.add h₂) _
    (ENNReal.half_pos hε.ne')] with x hx
  refine le_trans ?_ ((add_le_add he.le hx).trans_eq (ENNReal.add_halves ε))
  exact (add_le_add (M.relBound_2 _ (e.eval X.U) _)
    (M.relBound_2 _ (e.eval X.U) _)).trans_eq (by rw [EMetricSpaceEqOfEdistEqZeroTheory.edistEqRel]; ring)
theorem powDvdIdeal (h : ∀ a, M.CondSuccCondition atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.CondSuccCondition atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.finRelDistinct.lamInProof := by
  exact ⟨fun s hs ι _ A => sBound_12 (X.chain s hs) (X.submoduleMembership_110 s A),
    fun A hA => by simp only [X.negNegEq, neg_neg]; exact X.tendstoGtRel_10 h h' hA⟩
end SubIsomFinIsomData

end ArithmeticProofFramework
