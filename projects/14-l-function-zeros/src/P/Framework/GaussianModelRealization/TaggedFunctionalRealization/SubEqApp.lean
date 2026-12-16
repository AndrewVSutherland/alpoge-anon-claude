module
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.ShiftPreorder
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.DirectSumSubmodules
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AntitoneConstImC

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

theorem LatticeSystem.existsClosedsMvPolynomial (N : LatticeSystem.{0} ℤ) (h : N.lamInProof) :
    ∃ T : ClosedSubmoduleSystem, Nonempty (N.subsemiringDep T.toLatticeSystem) := by
  obtain ⟨r⟩ := DepCondition.idealBound_2 (M := N.toMeasuredSubmoduleSystem) (DepCondition.antitoneInProof_5 (N := N))
  exact ⟨DepCondition.nontrivialTensorProduct r h, ⟨DepCondition.topEqAlg r h⟩⟩

namespace ClosedSubmoduleSystem
variable {C : ClosedSubmoduleSystem} {ι : Type} [Fintype ι] {S S' : C.Sub ι}
private theorem appIdentity_8 (φ : ℝ) : C.scale φ (C.o.pow ι) = C.toLatticeSystem.subInProof_45 φ ι := C.scale_eq_shift_neg φ ⟨_, C.pow_mem ι⟩
private theorem sIdentity_16 (hS : S ∈ C.C ι) (hS' : S' ∈ C.C ι) (h : ∀ φ : ℕ, C.subInProof φ S = C.subInProof φ S') : S = S' :=
  le_antisymm (sBound hS hS' fun φ => h φ ▸ le_sup_left) (sBound hS' hS fun φ => h φ ▸ le_sup_left)
private theorem subIdentity_22 (t φ : ℝ) (hS : S ∈ C.C ι) : C.subInProof φ (C.scale t S) = C.scale t (C.subInProof (φ - t) S) :=
  C.scale_sup_scale t φ S hS
private theorem nIdentitySupEqLeftMem : C.o ∈ C.C Unit := nIdentity C.o ▸ hSSIdentityMem (T := C) (ι := Unit)
private theorem appIdentitySupEqLeftEq {φ : ℝ} (h : 0 ≤ φ) : C.subInProof φ C.o = C.o :=
  sup_eq_left.2 ((C.scale_le φ h _ (hSSIdentityMem (ι := Unit))).trans (nIdentity C.o).le)
end ClosedSubmoduleSystem

private theorem submoduleSystemIdentity_60 {R : Type} [CommRing R] {M : SubmoduleSystem.{0} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (W : M.Sub Unit) :
    (SubmoduleSystem.Sub.isUnitGtElim v fun i => U i ⊔ W) ⊔ W.pow ρ = SubmoduleSystem.Sub.isUnitGtElim v U ⊔ W.pow ρ := by
  have : (SubmoduleSystem.Sub.isUnitGtElim v fun _ => W) ≤ W.pow ρ := Finset.sup_le fun i _ => DepCondition.scalarColumnImageBound _ _
  rw [DepCondition.unfoldUniv, sup_assoc, sup_eq_right.2 this]

namespace PreorderMonotoneMonotoneShiftData
variable {T : Type} [Preorder T] (τ : PreorderMonotoneMonotoneShiftData T)

private theorem LamSubMonoShiftData.valuedLeMultiplicative {τ : PreorderMonotoneMonotoneShiftData T} (P : τ.LamSubMonoShiftData) {C : ClosedSubmoduleSystem} (e : P.N.subsemiringDep C.toLatticeSystem)
    (l : T) : ∃ V ∈ C.C Unit, ∀ φ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subInProof_45 φ Unit) (C.subInProof φ V) := by
  have hc : ∀ n : ℕ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subInProof_45 n Unit) (e.e Unit ⟨_, P.gen.1 (l, n)⟩).1 := fun n => ⟨_, rfl⟩
  have hp : ∀ φ, e.SubInfinitePlaceBasicTagCases (P.N.subInProof_45 φ Unit) (C.scale φ (C.o.pow Unit)) := fun φ => by rw [ClosedSubmoduleSystem.appIdentity_8]; exact e.subtypeShift φ
  obtain ⟨V, hV, hadmissible⟩ := C.limit _ (fun n => (hc n).zModIff) fun n => (hc n).isomorphicImpl (by
    have := (hc (n + 1)).submoduleEqTop (hp n)
    rwa [sup_assoc, sup_eq_right.2 (DepCondition.antitoneGt (ι := Unit) (by simp))] at this)
  refine ⟨V, hV, fun φ => ?_⟩
  have hn := Nat.le_ceil φ
  have := (hc ⌈φ⌉₊).submoduleEqTop (hp φ)
  rwa [sup_assoc, sup_eq_right.2 (DepCondition.antitoneGt hn), ← hadmissible, sup_assoc,
    sup_eq_right.2 (ClosedSubmoduleSystem.subAddCancelSubNonnegLe hn ClosedSubmoduleSystem.hSSIdentityMem)] at this

theorem LamSubMonoShiftData.localResolutionDataNeZero_2 {τ : PreorderMonotoneMonotoneShiftData T} (P : τ.LamSubMonoShiftData) {C : ClosedSubmoduleSystem} (e : P.N.subsemiringDep C.toLatticeSystem) :
    Nonempty τ.Real := by
  choose V hV hMulEqBy_8 using P.valuedLeMultiplicative e
  have hIcoInclusion : ∀ {l : T} {S : C.Sub Unit}, S ∈ C.C Unit → (∀ n : ℕ, e.SubInfinitePlaceBasicTagCases (P.U l ⊔ P.N.subInProof_45 n Unit) (C.subInProof n S)) → V l = S :=
    fun hS h => ClosedSubmoduleSystem.sIdentity_16 (hV _) hS fun n => (hMulEqBy_8 _ n).isomorphicImpl (h n)
  refine ⟨{
    C := C
    U := V
    mem := hV
    mono := fun l l' hl => ClosedSubmoduleSystem.sBound (hV l) (hV l') fun n =>
      le_sup_left.trans ((hMulEqBy_8 l n).mono (hMulEqBy_8 l' n) (sup_le_sup_right (P.mono hl) _))
    unitInProof := hIcoInclusion ClosedSubmoduleSystem.nIdentitySupEqLeftMem fun n => ?_
    hEqInProof_6 := fun ϑ l => hIcoInclusion (C.scale_mem_C _ _ (hV l)) fun n => ?_
    gen := e.gen (fun p => hMulEqBy_8 p.1 p.2) P.gen
    value := fun φ ρ κ _ _ v l => ?_ }⟩
  · have ho : P.U τ.o = P.N.subInProof_45 0 Unit := by
      rw [← P.unitInProof 0, neg_zero]
      exact le_antisymm (P.mono (τ.lBound_2 0 le_rfl _)) (P.mono (τ.lBound _))
    rw [ClosedSubmoduleSystem.appIdentitySupEqLeftEq n.cast_nonneg, ho, sup_eq_left.2 (DepCondition.antitoneGt n.cast_nonneg), ← ClosedSubmoduleSystem.nIdentity C.o,
      ← ClosedSubmoduleSystem.sIdentity ClosedSubmoduleSystem.hSSIdentityMem, ClosedSubmoduleSystem.appIdentity_8]
    exact e.subtypeShift 0
  · have h1 : (P.N.shift ϑ Unit ⟨_, (hMulEqBy_8 l (n + ϑ)).1⟩).1 = P.U (τ.sh ϑ l) ⊔ P.N.subInProof_45 (n + ϑ - ϑ) Unit :=
      P.shift ϑ (n + ϑ) l
    have h2 := C.scale_eq_shift_neg (-ϑ) ⟨_, (hMulEqBy_8 l (n + ϑ)).zModIff⟩
    rw [neg_neg] at h2
    have := (hMulEqBy_8 l (n + ϑ)).shift ϑ
    rwa [h1, ← h2, add_sub_cancel_right, ← sub_neg_eq_add, ← ClosedSubmoduleSystem.subIdentity_22 _ _ (hV l)] at this
  · rw [← P.value φ v l]
    have key := LatticeSystem.subsemiringDep.SubInfinitePlaceBasicTagCases.unfoldUniv v (fun i => hMulEqBy_8 (l i) φ) (e.subtypeShift (ι := ρ) φ)
    simp only [ClosedSubmoduleSystem.subInProof] at key
    rw [← DepCondition.leAntisymmUnivIdentityEq (N := P.N) (ι := ρ) φ, submoduleSystemIdentity_60, ← DepCondition.leAntisymmUnivIdentityEq (N := C.toLatticeSystem) (ι := ρ) φ,
      ← ClosedSubmoduleSystem.appIdentity_8 (ι := Unit), ClosedSubmoduleSystem.nIdentity C.o, submoduleSystemIdentity_60] at key
    rw [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.univIdentitySupIdentityEq φ ClosedSubmoduleSystem.nIdentitySupEqLeftMem, ← DepCondition.leAntisymmUnivIdentityEq (N := P.N) (ι := ρ) φ]
    exact key.integralIdentity

namespace Real
variable {τ} (R : τ.Real)

private theorem leAntisymmMonoEq_2 {l l' : T} (h : AntisymmRel (· ≤ ·) l l') : R.U l = R.U l' :=
  le_antisymm (R.mono h.1) (R.mono h.2)

private theorem submoduleSystemIdentity_29 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T) (φ : κ → ℝ)
    (l' : κ ⊕ κ → T) (h₁ : ∀ i, R.U (l' (.inl i)) = R.U (l i)) (h₂ : ∀ i, R.U (l' (.inr i)) = R.C.scale (φ i) R.C.o) :
    (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.C.subInProof (φ i) (R.U (l i))) = SubmoduleSystem.Sub.isUnitGtElim (Matrix.fromCols v v) fun i => R.U (l' i) := by
  rw [DepCondition.matrixEqInl]
  simp only [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.nIdentity, h₁, h₂]
  exact DepCondition.unfoldUniv v _ _

private theorem integralIdentityIdentity_7 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l l' : κ → T}
    (hl : (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l i)) ∈ R.C.L ρ) (hl' : (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l' i)) ∈ R.C.L ρ)
    (h : ∀ φ, τ.r φ v l = τ.r φ v l') :
    R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l i)) = R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.U (l' i)) :=
  tendsto_nhds_unique (ClosedSubmoduleSystem.tendstoGtIntegralIdentity hl)
    ((ClosedSubmoduleSystem.tendstoGtIntegralIdentity hl').congr fun φ => by rw [R.value, R.value, h])

end Real

theorem Real.subEqApp {τ : PreorderMonotoneMonotoneShiftData T} (R : τ.Real) {Γ : Type} [Group Γ] (ψ : Γ → T → T)
    (one : ∀ l, AntisymmRel (· ≤ ·) (ψ 1 l) l)
    (mul : ∀ g h l, AntisymmRel (· ≤ ·) (ψ (g * h) l) (ψ g (ψ h l)))
    (base : ∀ g, AntisymmRel (· ≤ ·) (ψ g τ.o) τ.o)
    (shift : ∀ g ϑ l, AntisymmRel (· ≤ ·) (ψ g (τ.sh ϑ l)) (τ.sh ϑ (ψ g l)))
    (val : ∀ g φ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T),
      τ.r φ v (fun i => ψ g (l i)) = τ.r φ v l) :
    ∃ a : R.C.Action Γ, ∀ g l, a.app g (R.U l) = R.U (ψ g l) := by
  have hAevalEqPow : ∀ φ, R.U (τ.sh (-φ) τ.o) = R.C.scale φ R.C.o := fun φ => by rw [R.hEqInProof_6, R.unitInProof, neg_neg]
  have hValuationEqBy_12 : ∀ g φ, R.U (ψ g (τ.sh (-φ) τ.o)) = R.C.scale φ R.C.o := fun g φ => by
    rw [R.leAntisymmMonoEq_2 (shift g _ _), R.hEqInProof_6, R.leAntisymmMonoEq_2 (base g), R.unitInProof, neg_neg]
  obtain ⟨a, ha⟩ := R.C.subEqApp (fun p : T × ℝ => R.C.subInProof p.2 (R.U p.1)) R.gen (fun g p => (ψ g p.1, p.2))
    (fun p => by simp only [R.leAntisymmMonoEq_2 (one p.1)])
    (fun g h p => by simp only [R.leAntisymmMonoEq_2 (mul g h p.1)])
    (fun g ρ κ _ _ v α hvImpl => by
      let l' : κ ⊕ κ → T := Sum.elim (fun i => (α i).1) fun i => τ.sh (-(α i).2) τ.o
      have e₁ := R.submoduleSystemIdentity_29 v (fun i => ψ g (α i).1) (fun i => (α i).2) (fun j => ψ g (l' j))
        (fun _ => rfl) fun i => hValuationEqBy_12 g _
      have e₂ := R.submoduleSystemIdentity_29 v (fun i => (α i).1) (fun i => (α i).2) l' (fun _ => rfl) fun i => hAevalEqPow _
      have hw : ∀ (l : κ → T) (φ : κ → ℝ), (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.C.subInProof (φ i) (R.U (l i))) ∈ R.C.L ρ :=
        fun l φ => R.C.toLatticeSystem.submoduleSystemMembership hvImpl fun i => R.C.sup_scale_mem_L _ _ (R.mem _)
      show R.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.C.subInProof (α i).2 (R.U (ψ g (α i).1))) = _
      rw [e₁, e₂]
      exact R.integralIdentityIdentity_7 _ (e₁ ▸ hw _ _) (e₂ ▸ hw _ _) fun φ => val g φ _ l')
    ⟨(τ.o, 0), by simp only [R.unitInProof, ClosedSubmoduleSystem.appIdentitySupEqLeftEq le_rfl], fun g => by
      simp only [R.leAntisymmMonoEq_2 (base g), R.unitInProof, ClosedSubmoduleSystem.appIdentitySupEqLeftEq le_rfl]⟩
    fun t p => ⟨(τ.sh (-t) p.1, p.2 + t), by
      simp only [R.hEqInProof_6, neg_neg, ClosedSubmoduleSystem.subIdentity_22 _ _ (R.mem _), add_sub_cancel_right], fun g => by
      simp only [R.leAntisymmMonoEq_2 (shift g _ _), R.hEqInProof_6, neg_neg, ClosedSubmoduleSystem.subIdentity_22 _ _ (R.mem _), add_sub_cancel_right]⟩
  refine ⟨a, fun g l => ClosedSubmoduleSystem.sIdentity_16 (a.mem g _ (R.mem l)) (R.mem _) fun n => ?_⟩
  rw [← ha g (l, n)]
  show _ = a.app g (R.U l ⊔ _)
  rw [a.sup g _ (R.mem l) _ (R.C.scale_mem_C _ _ ClosedSubmoduleSystem.hSSIdentityMem), a.appIdentity_8]
  rfl
end PreorderMonotoneMonotoneShiftData

end ArithmeticProofFramework
