module
public import P.Framework.GaussianModels.StepRankIntegrals.SubUZero
import P.Framework.GaussianModels.StepRankIntegrals.UZeroMem
import P.Framework.GaussianModels.StepRankIntegrals.DirectSumSubmodules2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

theorem uZero (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) : Nonempty (ClosedSubUZeroData Q f) :=
  ⟨BGtIsAdmissibleSubData.uZeroMem (hf.aevalIffMonotone hQ h).localResolutionDataNeZero_2.some⟩

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f) (hQ : PlusAevalIffScaleMoveAddData Q)
theorem fMembershipMem {x : PartitionPath N} (hx : Q x) : R.U x ∈ R.T.L Unit := by
  simpa only [ClosedSubmoduleSystem.sIdentity (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
private theorem integralIdentityIdentity_29 {x : PartitionPath N} (hx : Q x) (hf : ColumnFunctionalAxioms Q f) (ϑ : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-ϑ) (R.U x)) = ϑ := by
  simpa [FilteredColumnSystem.identitySystem, SubmoduleSystem.Sub.matrixEqU] using (R.value (FilteredColumnSystem.identitySystem (fun _ : Unit => x) fun _ => ϑ)
    (FilteredColumnSystem.isAdmissibleInProof (fun _ => hx) _)).trans (hf.diag _ _ fun _ => hx)
private theorem integralIdentityEqNatAbs {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) = f (FilteredColumnSystem.starIdentity x β x' β') := by
  rw [← R.value _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β'), SubmoduleSystem.Sub.scalarColumnImageIdentity_4]
  simp [FilteredColumnSystem.starIdentity, SubmoduleSystem.Sub.submoduleSystemEqU]
theorem relEqENNReal_9 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) (ϑ : ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = f (FilteredColumnSystem.twoColumnTest x x' ϑ) - ϑ := by
  have e := R.integralIdentityEqNatAbs hx hx' 0 ϑ
  rw [neg_zero, ClosedSubmoduleSystem.sIdentity (R.mem x hx), hf.starIdentityEqAdd hx hx', sub_zero, add_zero] at e
  rw [ClosedSubmoduleSystem.relIdentity_4 (R.fMembershipMem hx) (ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem hx')), e, R.integralIdentityIdentity_29 hx' hf]
private theorem shiftIdentity_33 {x : PartitionPath N} (hx : Q x) (s : ℝ) :
    (ShiftLattice.shift s (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit)).1 = R.T.scale (-s) (R.U x) := by
  have e := R.T.scale_eq_shift_neg (-s) ⟨_, R.fMembershipMem hx⟩
  rw [neg_neg] at e
  exact e.symm
private theorem mvPolynomialGt_11 {x : PartitionPath N} (hx : Q x) {s : ℝ} (hs : 0 ≤ s) :
    (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) ≤ ShiftLattice.shift s ⟨_, R.fMembershipMem hx⟩ := by
  exact ((ClosedSubmoduleSystem.sIdentity (R.mem x hx)).symm.le.trans (ClosedSubmoduleSystem.subAddCancelSubNonnegLe (neg_nonpos.2 hs) (R.mem x hx))).trans
    (R.shiftIdentity_33 hx s).ge
private theorem relEqSub_5 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) (r : ℝ) :
    RealValuedLattice.rel (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.fMembershipMem hx'⟩) = f (FilteredColumnSystem.twoColumnTest x x' r) - r := by
  have m := LatticeSystem.addIdentity_78 (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.fMembershipMem hx'⟩)
  have e := R.relEqENNReal_9 hx hx' hf r
  rw [ClosedSubmoduleSystem.relIdentity_4 (R.fMembershipMem hx) (ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem hx'))] at e
  simp only [Sublattice.coe_sup, Sublattice.coe_inf, R.shiftIdentity_33 hx'] at m
  change R.T.toLatticeSystem.logIndex (R.U x) - R.T.toLatticeSystem.logIndex (R.U x ⊓ (ShiftLattice.shift r _ : R.T.L Unit).1) = _
  rw [R.shiftIdentity_33 hx']
  linarith
private theorem integrableOnGtRel_6 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (hf : ColumnFunctionalAxioms Q f) {d : ℝ}
    (h : ∀ r, f (FilteredColumnSystem.twoColumnTest x x' r) - r ≤ gaussianPositivePart d r) : IntegrableOn (fun r =>
      RealValuedLattice.rel (⟨_, R.fMembershipMem hx⟩ : R.T.L Unit) (ShiftLattice.shift r ⟨_, R.fMembershipMem hx'⟩)) (Set.Ioi 0) := by
  refine integrableOnIoi_3 (fun r r' hr => ?_) (fun r => ?_) (d := d) fun r => ?_
  · refine sub_le_sub_left (RealValuedLattice.strictMonotoneLe (inf_le_inf_left _ ?_)) _
    rw [show r' = r + (r' - r) by ring, ShiftLattice.shift_add]
    exact (ShiftLattice.shift r).monotone (R.mvPolynomialGt_11 hx' (sub_nonneg.2 hr))
  · exact sub_nonneg.2 (RealValuedLattice.strictMonotoneLe inf_le_left)
  · exact (R.relEqSub_5 hx hx' hf r).trans_le (h r)
include hQ in
theorem integralIdentityIdentity_13 (hf : ColumnFunctionalAxioms Q f)
    (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.OnCommonChain I x x' →
      f (FilteredColumnSystem.twoColumnTest x x' ϑ) ≤ ϑ + gaussianPositivePart (PartitionPath.entropyProfileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toLatticeSystem.logIndex (R.U x) = 0 := by
  have hb : (ShiftLattice.base : R.T.L Unit) = ⟨_, R.fMembershipMem hQ.zero⟩ :=
    Subtype.ext ((SubmoduleSystem.Sub.nIdentity R.T.o).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.fMembershipMem hx⟩, fun s hs => R.mvPolynomialGt_11 hx hs, ?_, ?_⟩, rfl, ?_⟩
  · exact hb ▸ R.integrableOnGtRel_6 hx hQ.zero hf fun r => (hQ.subLeNorm hp hx r).1
  · exact hb ▸ R.integrableOnGtRel_6 hQ.zero hx hf fun r => (hQ.subLeNorm hp hx r).2
  · simpa [ClosedSubmoduleSystem.sIdentity (R.mem x hx)] using R.integralIdentityIdentity_29 hx hf 0
include hQ in
theorem cDistinct (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) {x : PartitionPath N} (hx : Q x) :
    ∃ n : R.T.X, n.pt.1 = R.U x ∧ R.T.toLatticeSystem.logIndex (R.U x) = 0 :=
  R.integralIdentityIdentity_13 hQ hf.bGt (fun I x x' ϑ => BGtIsAdmissibleSubData.expBound_13 h hf I x x' ϑ) hx
include hQ in
private theorem integralIdentityIdentity_27 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ)
    (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim s.v fun i => R.T.scale (-s.β i) (R.U (s.x i)))) = f (s.subInProof φ) := by
  rw [← R.value _ (FilteredColumnSystem.isAdmissibleInProof_6 hQ.zero hx φ)]
  have e : (fun i => R.T.scale (-(s.subInProof φ).β i) (R.U ((s.subInProof φ).x i))) =
      Sum.elim (fun i => R.T.scale (-s.β i) (R.U (s.x i))) fun _ => R.T.scale φ R.T.o := by
    funext i; rcases i with i | i <;> simp [FilteredColumnSystem.subInProof, R.U_zero]
  rw [e, show (s.subInProof φ).v = Matrix.fromCols s.v 1 from rfl, SubmoduleSystem.Sub.matrixEqInl, SubmoduleSystem.Sub.matrixIdentity_133, ClosedSubmoduleSystem.subInProof,
    ClosedSubmoduleSystem.univIdentitySupIdentityEq _ (R.U_zero ▸ R.mem _ hQ.zero)]
include hQ in
theorem integralIdentityIdentity_24 {infinitePlaceInProof : Type} (x x' : infinitePlaceInProof → PartitionPath N) (hx : ∀ a, Q (x a)) (hx' : ∀ a, Q (x' a))
    (z : ∃ a, x a = PartitionPath.zero ∧ x' a = PartitionPath.zero) (c : ℝ)
    (e : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → infinitePlaceInProof) (β : κ → ℝ),
      GaussianRealCondition v → f ⟨v, fun i => x' (a i), fun i => c * β i⟩ = c * f ⟨v, fun i => x (a i), β⟩) (hc : 0 < c)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (hvImpl : ValuationSubringFintyCondition v) (a : κ → infinitePlaceInProof) (β : κ → ℝ) :
    R.T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (c * β i) (R.U (x' (a i)))) =
      c * R.T.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨z, hz, hz'⟩ := z
  have mem : ∀ (y : infinitePlaceInProof → PartitionPath N), (∀ a, Q (y a)) → ∀ γ : κ → ℝ,
      SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.T.scale (γ i) (R.U (y (a i)))) ∈ R.T.L ρ := fun y hy γ =>
    R.T.toLatticeSystem.submoduleSystemMembership hvImpl fun i => ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem (hy _))
  have key : ∀ φ, R.T.toLatticeSystem.logIndex (R.T.subInProof (c * φ) (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (c * β i) (R.U (x' (a i))))) =
      c * R.T.toLatticeSystem.logIndex (R.T.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.T.scale (β i) (R.U (x (a i))))) := fun φ => by
    have h₁ := R.integralIdentityIdentity_27 hQ ⟨v, fun i => x' (a i), fun i => -(c * β i)⟩ (fun i => hx' _) (c * φ)
    have h₂ := R.integralIdentityIdentity_27 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
    simp only [neg_neg] at h₁ h₂
    rw [h₁, h₂]
    have u : GaussianRealCondition (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) := fun j => ⟨Sum.inr j, fun j' => by
      simp [Matrix.one_apply]⟩
    simp only [FilteredColumnSystem.subInProof]
    convert e _ (Sum.elim a fun _ => z) (Sum.elim (fun i => -β i) fun _ => -φ) u using 3 <;>
      (try simp only [FilteredColumnSystem.mk.injEq, true_and, and_true]) <;> funext i <;> rcases i with i | i <;> simp [hz, hz']
  refine tendsto_nhds_unique (((ClosedSubmoduleSystem.tendstoGtIntegralIdentity (mem x' hx' _)).comp
    (tendsto_id.const_mul_atTop hc)).congr key) ((ClosedSubmoduleSystem.tendstoGtIntegralIdentity (mem x hx _)).const_mul c)
include hQ in
theorem subEqApp (hf : ColumnFunctionalAxioms Q f) :
    ∃ a : R.T.Action (renamingGroup N), ∀ (g : renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  classical
  have ho : R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
  have hq : ∀ o : Option {x // Q x}, Q (o.elim PartitionPath.zero Subtype.val) := fun o => by
    cases o <;> simp [hQ.zero, Subtype.prop]
  obtain ⟨a, ha⟩ := R.T.subEqApp _ R.gen (Γ := renamingGroup N)
    (fun g p => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun p => by simp [PartitionPath.tagIdentity_3])
    (fun g h p => by simp [PartitionPath.move_mul]) (fun g ρ κ _ _ v p hvImpl => by
      simpa using R.integralIdentityIdentity_24 hQ (fun o : Option {x // Q x} => o.elim PartitionPath.zero Subtype.val)
        (fun o => (o.elim PartitionPath.zero Subtype.val).move g.1) hq (fun o => hQ.move (hq o) g.2)
        ⟨none, rfl, PartitionPath.aevalIffIdentity_2 _⟩ 1 (fun w b γ hw => by
          simp only [one_mul]
          exact hf.move ⟨w, _, γ⟩ g.1 ⟨fun i => hq (b i), hw⟩ g.2)
        one_pos v hvImpl (fun i => some (p i).1) fun i => (p i).2)
    ⟨(⟨PartitionPath.zero, hQ.zero⟩, 0), by simp [R.U_zero, ClosedSubmoduleSystem.sIdentity ho], fun g => by
      simp [PartitionPath.aevalIffIdentity_2, R.U_zero, ClosedSubmoduleSystem.sIdentity ho]⟩
    (fun t p => ⟨(p.1, t + p.2), ClosedSubmoduleSystem.singleEqMul _ _ (R.mem _ p.1.2),
      fun g => ClosedSubmoduleSystem.singleEqMul _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩)
  exact ⟨a, fun g x hx => by
    simpa [ClosedSubmoduleSystem.sIdentity (R.mem _ hx), ClosedSubmoduleSystem.sIdentity (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)⟩
section Scalar
variable {q : ℤ} {t : ℝ}
  (H : ∀ s : FilteredColumnSystem N Unit Bool, s.IsAdmissible Q → (s.scaleAndShiftColumn true q t).IsAdmissible Q → f (s.scaleAndShiftColumn true q t) = f s)
include H
include hQ
private theorem integralIdentityIdentity_31 {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ (R.T.scale (-(β' + t)) (R.U x')).smul q) =
      R.T.toLatticeSystem.logIndex (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) := by
  have hvImpl : ((FilteredColumnSystem.starIdentity x β x' β').scaleAndShiftColumn true q t).IsAdmissible Q :=
    ⟨fun b => by cases b <;> simpa [FilteredColumnSystem.scaleAndShiftColumn, FilteredColumnSystem.starIdentity], fun _ => ⟨false, fun _ => by simp [FilteredColumnSystem.scaleAndShiftColumn, FilteredColumnSystem.starIdentity]⟩⟩
  rw [R.integralIdentityEqNatAbs hx hx', ← H _ (FilteredColumnSystem.starIdentityIsAdmissible hx hx' β β') hvImpl, ← R.value _ hvImpl, SubmoduleSystem.Sub.scalarColumnImageIdentity_4]
  simp [FilteredColumnSystem.scaleAndShiftColumn, FilteredColumnSystem.starIdentity, SubmoduleSystem.Sub.submoduleSystemEqU, SubmoduleSystem.Sub.scalarColumnImageEqMatrix, SubmoduleSystem.Sub.smulEqMatrix]
private theorem memClosed {x : PartitionPath N} (hx : Q x) : R.T.LocSubmoduleCondition_2 q t (R.U x) := by
  have hU := R.mem x hx
  have hA : (R.T.scale (-t) (R.U x)).smul q ∈ R.T.C Unit := ClosedSubmoduleSystem.smulMembership q (R.T.scale_mem_C _ _ hU)
  have le : (R.T.scale (-t) (R.U x)).smul q ≤ R.U x := by
    have v := R.integralIdentityIdentity_31 hQ H hx hx 0 0
    simp only [neg_zero, zero_add, ClosedSubmoduleSystem.sIdentity hU, sup_idem] at v
    have hAB : R.U x ⊔ (R.T.scale (-t) (R.U x)).smul q ∈ R.T.L Unit := by
      rw [sup_comm, SubmoduleSystem.Sub.smulEqMatrix]
      exact R.T.map_sup_mem _ _ (ClosedSubmoduleSystem.hSTendstoMem _ (R.fMembershipMem hx)) _ (R.fMembershipMem hx)
    exact le_sup_right.trans (ClosedSubmoduleSystem.sIdentity_17 (R.fMembershipMem hx) hAB le_sup_left v.le).ge
  have e : (R.T.scale (-t) (R.U x)).smul q = R.U x := le_antisymm le (ClosedSubmoduleSystem.sBound hU hA fun φ => by
    refine (ClosedSubmoduleSystem.isAdmissibleReflLe _ _).trans (ClosedSubmoduleSystem.sIdentity_17 (ClosedSubmoduleSystem.isomMem _ hA) (ClosedSubmoduleSystem.isomMem _ hU)
      (sup_le_sup_right le _) ?_).ge
    have v := R.integralIdentityIdentity_31 hQ H hQ.zero hx (-φ) 0
    simp only [neg_neg, zero_add, neg_zero, ClosedSubmoduleSystem.sIdentity hU, R.U_zero] at v
    simp only [ClosedSubmoduleSystem.subInProof, SubmoduleSystem.Sub.nIdentity, sup_comm _ (R.T.scale (φ : ℝ) R.T.o), v, le_refl])
  refine ⟨hU, ?_⟩
  rw [← congrArg (R.T.scale t) e, ClosedSubmoduleSystem.smulIdentity t q (R.T.scale_mem_C _ _ hU), ← ClosedSubmoduleSystem.singleEqMul _ _ hU, add_neg_cancel,
    ClosedSubmoduleSystem.sIdentity hU]
private theorem smulIdentity_18 {ι : Type} [Fintype ι] {S : R.T.Sub ι} (hS : S ∈ R.T.C ι) : S.smul q = R.T.scale t S :=
  (ClosedSubmoduleSystem.LocSubmoduleCondition_2.smulGen (R.U_zero ▸ R.memClosed hQ H hQ.zero) R.gen
    (fun p => (R.memClosed hQ H p.1.2).finrankEqSubmodule p.2) hS).eq
end Scalar
end ClosedSubUZeroData
theorem ClosedSubUZeroData.subgroupEquivProd {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData Q (Δ ℓ)) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    R.T.SubmoduleSystemSubCondition ℓ :=
  ClosedSubmoduleSystem.padicValIntDvdHq (fun _ hS => R.smulIdentity_18 hQ (q := ℓ) (t := 1)
    (fun s hs hs' => h.primeDefectAxioms.prime ℓ hℓ s true hs hs') hS) hℓ
theorem ClosedSubUZeroData.endDep (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) : R.T.SubmoduleSystemSubCondition_2 := by
  intro ι _ _ S hS q hq
  rw [← SubmoduleSystem.Sub.smulEqMatrix, R.smulIdentity_18 hQ (t := 0) (fun s hs hs' => h.unit s true q hq hs hs') hS, ClosedSubmoduleSystem.sIdentity hS]
set_option linter.unusedVariables false in
theorem BGtIsAdmissibleSubData.coordLeWithZero (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) (hf : BGtIsAdmissibleSubData Q J f) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (x' : κ → PartitionPath N) (hs : s.IsAdmissible Q) (hx' : ∀ i, Q (x' i)) :
    f s - f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (FilteredColumnSystem.twoColumnTest (s.x i) (x' i) 0) := by
  refine sub_le_iff_le_add'.2 ((hf.bGt.starIdentityBound (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.bGt.starIdentityIdentity (hx' i) (hs.1 i), hf.bGt.starIdentityEqAdd (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (FilteredColumnSystem.starIdentityIsAdmissible (hs.1 i) (hx' i) 0 0)

end ArithmeticProofFramework
