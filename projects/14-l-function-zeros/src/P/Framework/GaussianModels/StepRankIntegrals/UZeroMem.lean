module
public import P.Framework.GaussianModels.StepRankIntegrals.AevalIffMonotone
public import P.Framework.GaussianModels.StepRankIntegrals.SMembership

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}
  {hQ : PlusAevalIffScaleMoveAddData Q} {h : GaussianFunctionalAxioms Q J Δ} {hf : BGtIsAdmissibleSubData Q J f} (W : (hf.aevalIffMonotone hQ h).Real)

namespace BGtIsAdmissibleSubData
theorem memIdentity (l : MemFromBlocksData Q) : W.U l = W.C.scale (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.hEqInProof_6]
  exact congrArg W.U (show l = MemFromBlocksData.mvPolynomialPolynomial_2 l.β ⟨l.x, l.mem, 0⟩ by cases l; simp [MemFromBlocksData.mvPolynomialPolynomial_2])

theorem submoduleSystemIdentity_36 {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → MemFromBlocksData Q)
    (hvImpl : (MemFromBlocksData.linearIndependentEqInl v l).IsAdmissible Q) : SubmoduleSystem.Sub.isUnitGtElim v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim v fun i => W.U (l i)) = f (MemFromBlocksData.linearIndependentEqInl v l) := by
  have hC := ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => W.mem (l i)
  have hvol : ∀ φ, W.C.toLatticeSystem.logIndex (W.C.subInProof φ (SubmoduleSystem.Sub.isUnitGtElim v fun i => W.U (l i))) =
      f ((MemFromBlocksData.linearIndependentEqInl v l).subInProof φ) := fun φ => by
    rw [W.value]
    show MemFromBlocksData.uNeFinrank f φ v l - _ = _
    rw [MemFromBlocksData.cardIdentity_35]
    ring
  have hL := ClosedSubmoduleSystem.sMembership_8 hC fun φ => by rw [hvol]; exact hf.bGt.isAdmissibleReflLe hQ.zero hvImpl φ
  exact ⟨hL, tendsto_nhds_unique (ClosedSubmoduleSystem.tendstoGtIntegralIdentity hL)
    ((BGtIsAdmissibleSubData.tendstoGtAtTop_30 hQ h hf hvImpl).congr fun φ => (hvol φ).symm)⟩

theorem isAdmissibleMemMem (l : MemFromBlocksData Q) : W.U l ∈ W.C.L Unit := by
  have hvImpl : (MemFromBlocksData.linearIndependentEqInl (1 : Matrix Unit Unit ℤ) fun _ => l).IsAdmissible Q :=
    FilteredColumnSystem.isAdmissibleInProof (fun _ => l.mem) _
  simpa only [SubmoduleSystem.Sub.matrixEqU] using (submoduleSystemIdentity_36 W 1 (fun _ => l) hvImpl).1

open Classical in
def subInProof_153 (x : PartitionPath N) : W.C.Sub Unit := if hx : Q x then W.U ⟨x, hx, 0⟩ else ⊥

theorem diteEqLeftEq_3 {x : PartitionPath N} (hx : Q x) : subInProof_153 W x = W.U ⟨x, hx, 0⟩ := by simp [subInProof_153, hx]

theorem aevalIffIdentity_14 : subInProof_153 W PartitionPath.zero = W.C.o := by rw [diteEqLeftEq_3 W hQ.zero]; exact W.unitInProof

theorem generalPositionGt_2 : W.C.toLatticeSystem.GeneralPositionImpl fun p : {x // Q x} × ℝ => W.C.scale p.2 (subInProof_153 W p.1.1) := by
  refine ⟨fun p => ?_, fun ι _ S hS ε hε => ?_⟩
  · show W.C.scale p.2 (subInProof_153 W p.1.1) ∈ W.C.L Unit
    rw [diteEqLeftEq_3 W p.1.2]; exact ClosedSubmoduleSystem.hSTendstoMem _ (isAdmissibleMemMem W _)
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', heImpl⟩ := GenDirectSumSubmodulesMatrixSubCases.polynomialEqAlgebraMap (U := fun p : MemFromBlocksData Q × ℝ => W.C.subInProof p.2 (W.U p.1)) (fun a => by
    obtain ⟨d, hd⟩ := GenDirectSumSubmodulesMatrixSubCases.lIdentity_3 (fun p : {x // Q x} × ℝ => W.C.scale p.2 (subInProof_153 W p.1.1))
      (⟨a.1.x, a.1.mem⟩, -a.1.β) (⟨PartitionPath.zero, hQ.zero⟩, a.2)
    refine ⟨d, hd.trans ?_⟩
    dsimp only
    rw [ClosedSubmoduleSystem.subInProof, ClosedSubmoduleSystem.nIdentity, aevalIffIdentity_14, diteEqLeftEq_3 W a.1.mem, ← memIdentity W a.1]) e
  exact ⟨e', by rw [heImpl]; exact he⟩

def uZeroMem : ClosedSubUZeroData Q f where
  T := W.C
  U := subInProof_153 W
  U_zero := aevalIffIdentity_14 W
  mem _ hx := by rw [diteEqLeftEq_3 W hx]; exact W.mem _
  gen := generalPositionGt_2 W
  value s hs := by
    have e : (fun i => W.C.scale (-s.β i) (subInProof_153 W (s.x i))) = fun i => W.U ⟨s.x i, hs.1 i, s.β i⟩ :=
      funext fun i => by rw [diteEqLeftEq_3 W (hs.1 i)]; exact (memIdentity W ⟨s.x i, hs.1 i, s.β i⟩).symm
    show W.C.toLatticeSystem.logIndex (SubmoduleSystem.Sub.isUnitGtElim s.v fun i => W.C.scale (-s.β i) (subInProof_153 W (s.x i))) = f s
    rw [e]; exact (submoduleSystemIdentity_36 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
end BGtIsAdmissibleSubData

end ArithmeticProofFramework
