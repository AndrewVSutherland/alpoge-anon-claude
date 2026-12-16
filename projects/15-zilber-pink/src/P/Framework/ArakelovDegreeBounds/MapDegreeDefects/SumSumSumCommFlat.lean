module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.BlockDiagonalApplyToRealNatCast

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem zeroMemMem_3 (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem flatEqT (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (directSumSubspace S T) = T :=
  sIdentity_6 fun x => by
    rw [flatIffElim, inlIff]
    simp [zeroMemMem_3]

private theorem elimEqS (S : A.M.Sub ι) (T : A.M.Sub κ) : firstProjection (directSumSubspace S T) = S :=
  sIdentity_6 fun x => by
    rw [castRingHomIffElim]
    constructor
    · rintro ⟨z, hz⟩
      exact ((inlIff _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (inlIff _ _ _).2 ⟨hx, zeroMemMem_3 T⟩⟩

private theorem addIdentity_1128 (S : A.M.Sub ι) (T : A.M.Sub κ) : FiniteMassSubmoduleSystem.rank (directSumSubspace S T) = FiniteMassSubmoduleSystem.rank S + FiniteMassSubmoduleSystem.rank T := by
  have h := flatIdentity_3 (directSumSubspace S T)
  rw [flatEqT, elimEqS] at h
  linarith

theorem flatSIdentity {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.SubSupportMonomialCondition S α s) (hT : A.SubSupportMonomialCondition T α s') :
    A.SubSupportMonomialCondition (directSumSubspace S T) α (s + s') := by
  have h1 : A.SubSupportMonomialCondition (flat (directSumSubspace S T)) α s' := by rw [flatEqT]; exact hT
  have h2 : A.SubSupportMonomialCondition (firstProjection (directSumSubspace S T)) α s := by rw [elimEqS]; exact hS
  exact (SubSupportMonomialCondition.primesENNRealLeX h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.globalImageDefectENNReal (projLeftMatrix ι κ) (directSumSubspace S T))])

def subInProof_146 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace X (directSumSubspace Y Z))

theorem elimIff_10 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (subInProof_146 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [subInProof_146, iffSub, inlIff, inlIff, h]
  rfl

theorem flatIdentity_17 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (subInProof_146 X Y Z) = directSumSubspace (flat X) Z :=
  sIdentity_6 fun z => by
    rw [flatIffElim, elimIff_10, inlIff, flatIffElim]
    simp [zeroMemMem_3]

theorem elimIdentity_53 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    firstProjection (subInProof_146 X Y Z) = directSumSubspace (firstProjection X) Y :=
  sIdentity_6 fun x => by
    rw [castRingHomIffElim, inlIff, castRingHomIffElim]
    constructor
    · rintro ⟨z, hz⟩
      rw [elimIff_10] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [elimIff_10]
      exact ⟨hz, hy, zeroMemMem_3 Z⟩

private theorem primesENNRealIdentity_7 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.globalImageDefectENNReal (projLeftMatrix (ι ⊕ μ) (κ ⊕ ν)) (subInProof_146 X Y Z) = A.globalImageDefectENNReal (projLeftMatrix ι κ) X + A.globalImageDefectENNReal (projLeftMatrix μ ν) (directSumSubspace Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have e3Impl : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have e4 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, projLeftMatrix (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (projLeftMatrix ι κ) 0 0 (projLeftMatrix μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [e3Impl] | rw [e4]) <;> simp [projLeftMatrix, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [subInProof_146, primesENNRealIdentity_4 _ _ h, primesENNRealIdentity_3]

theorem reflMatrixLe (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.globalImageDefectENNReal (projLeftMatrix ι κ) X ≤ A.globalImageDefectENNReal (projLeftMatrix _ _) (subInProof_146 X Y Z) := by
  rw [primesENNRealIdentity_7]
  exact le_self_add

theorem flatIdentityHopen {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.IsStepGenerated X) (hY : A.IsStepGenerated Y)
    (hZImpl : A.IsStepGenerated Z) (hopen : A.SubSupportMonomialCondition (directSumSubspace (flat X) Z) α s') (elimInProof_172 : A.SubSupportMonomialCondition (directSumSubspace (firstProjection X) Y) α s) :
    A.SubSupportMonomialCondition (directSumSubspace X (directSumSubspace Y Z)) α (s + s' + A.globalImageDefect (projLeftMatrix ι κ) X) := by
  have h1 : A.SubSupportMonomialCondition (flat (subInProof_146 X Y Z)) α s' := by rw [flatIdentity_17]; exact hopen
  have h2 : A.SubSupportMonomialCondition (firstProjection (subInProof_146 X Y Z)) α s := by rw [elimIdentity_53]; exact elimInProof_172
  have hfin : A.globalImageDefectENNReal (projLeftMatrix (ι ⊕ μ) (κ ⊕ ν)) (subInProof_146 X Y Z) ≠ ∞ := by
    rw [primesENNRealIdentity_7]
    exact ENNReal.add_ne_top.2 ⟨summableFinrankNe _ hX, summableFinrankNe _ (submoduleSystemDirectSumSubmodules hY hZImpl)⟩
  have hle := ENNReal.toReal_mono hfin (reflMatrixLe X Y Z)
  rw [← primesENNRealIdentity (summableFinrankNe _ hX)] at hle
  have h3 : A.SubSupportMonomialCondition (subInProof_146 X Y Z) α (s + s' + A.globalImageDefect (projLeftMatrix ι κ) X) :=
    (SubSupportMonomialCondition.primesENNRealLeX h1 h2).mono (by linarith)
  exact (subsemiringDep.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : subsemiringDep (subInProof_146 X Y Z) (directSumSubspace X (directSumSubspace Y Z))).subsemiringDep_10 h3

theorem elimInProof_93 {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsStepGenerated X) (hmid : A.SubSupportMonomialCondition (directSumSubspace (flat X) (firstProjection X)) α s)
    (q : ℕ) :
    A.SubSupportMonomialCondition (directSumSubspace (firstProjection X) (existsMatrixDiagonal q X)) α (α * FiniteMassSubmoduleSystem.rank (firstProjection X) + q * (s + A.globalImageDefect (projLeftMatrix ι κ) X)) := by
  induction q with
  | zero =>
    exact ((subsemiringDep_15 (firstProjection X) (existsMatrixDiagonal 0 X)).symm.subsemiringDep_10 (SubSupportMonomialCondition.mulGt_3 _ α)).mono (by simp)
  | succ q ih =>
    have himageInProof : A.IsStepGenerated (firstProjection X) := subInProof_16 _ hX
    have h1 := flatIdentityHopen hX (blockDiagonalApply_2 q hX) himageInProof hmid ih
    have hiso : subsemiringDep (directSumSubspace X (directSumSubspace (existsMatrixDiagonal q X) (firstProjection X))) (directSumSubspace (firstProjection X) (existsMatrixDiagonal (q + 1) X)) :=
      ((subsemiringDep_13 X (existsMatrixDiagonal q X) (firstProjection X)).symm.trans (subsemiringDep_14 _ _)).trans
        ((subsemiringDep.reflImpl _).subInProof_5 (subsemiringDep_18 q X))
    exact (hiso.subsemiringDep_10 h1).mono (le_of_eq (by push_cast; ring))

theorem emptySubsemiringDep {X : A.M.Sub (ι ⊕ κ)} (hX : A.IsStepGenerated X) (hmid : A.SubSupportMonomialCondition (directSumSubspace (flat X) (firstProjection X)) α s)
    (q : ℕ) : A.SubSupportMonomialCondition (existsMatrixDiagonal (q + 1) X) α (α * FiniteMassSubmoduleSystem.rank X + q * s + (q + 1) * A.globalImageDefect (projLeftMatrix ι κ) X) := by
  have h0 : A.SubSupportMonomialCondition (directSumSubspace (flat X) (existsMatrixDiagonal 0 X)) α (α * FiniteMassSubmoduleSystem.rank (flat X)) :=
    (subsemiringDep_15 (flat X) (existsMatrixDiagonal 0 X)).symm.subsemiringDep_10 (SubSupportMonomialCondition.mulGt_3 _ α)
  have h1 := flatIdentityHopen hX (blockDiagonalApply_2 q hX) (blockDiagonalApply_2 0 hX) h0 (elimInProof_93 hX hmid q)
  have hiso : subsemiringDep (directSumSubspace X (directSumSubspace (existsMatrixDiagonal q X) (existsMatrixDiagonal 0 X))) (existsMatrixDiagonal (q + 1) X) :=
    ((subsemiringDep.reflImpl X).subInProof_5 (subsemiringDep_15 _ _)).trans (subsemiringDep_18 q X)
  have hCutEqMin := flatIdentity_3 X
  exact (hiso.subsemiringDep_10 h1).mono (le_of_eq (by linear_combination (-α) * hCutEqMin))

theorem binEntropyInProof_2 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.stepSubspaces) (hc : subsemiringDep (directSumSubspace (directSumSubspace I K) (BinaryForms.piSubspace U)) (directSumSubspace S T))
    (hl : FiniteMassSubmoduleSystem.rank K + FiniteMassSubmoduleSystem.rank I = FiniteMassSubmoduleSystem.rank S) (n : ℕ) (h : A.SubSupportMonomialCondition (existsMatrixDiagonal n S) α s) :
    A.SubSupportMonomialCondition (directSumSubspace (existsMatrixDiagonal n K) (existsMatrixDiagonal n I)) α (s - n * ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j))) := by
  have hT : FiniteMassSubmoduleSystem.rank T = ∑ j, FiniteMassSubmoduleSystem.rank (U j) := by
    have h' := hc.relIdentity_11
    simp only [addIdentity_1128, sumIdentity_7] at h'
    linarith
  have h2 : A.SubSupportMonomialCondition (directSumSubspace (existsMatrixDiagonal n S) (existsMatrixDiagonal n T)) α (s + α * (n * FiniteMassSubmoduleSystem.rank T)) := by
    have h' := flatSIdentity h (SubSupportMonomialCondition.mulGt_3 (existsMatrixDiagonal n T) α)
    rwa [mulIdentity_209] at h'
  have i1Impl : subsemiringDep (directSumSubspace (existsMatrixDiagonal n S) (existsMatrixDiagonal n T)) (existsMatrixDiagonal n (directSumSubspace S T)) := (subsemiringDep_19 n S T).symm
  have i2Impl : subsemiringDep (existsMatrixDiagonal n (directSumSubspace S T)) (existsMatrixDiagonal n (directSumSubspace (directSumSubspace I K) (BinaryForms.piSubspace U))) := hc.symm.existsMatrixDiagonal n
  have i3Impl : subsemiringDep (existsMatrixDiagonal n (directSumSubspace (directSumSubspace I K) (BinaryForms.piSubspace U))) (directSumSubspace (existsMatrixDiagonal n (directSumSubspace I K)) (existsMatrixDiagonal n (BinaryForms.piSubspace U))) :=
    subsemiringDep_19 n _ _
  have i4Impl : subsemiringDep (existsMatrixDiagonal n (directSumSubspace I K)) (directSumSubspace (existsMatrixDiagonal n K) (existsMatrixDiagonal n I)) :=
    (subsemiringDep_19 n I K).trans (subsemiringDep_14 _ _)
  have powBoundInProof_12 : subsemiringDep (directSumSubspace (existsMatrixDiagonal n (directSumSubspace I K)) (existsMatrixDiagonal n (BinaryForms.piSubspace U)))
      (directSumSubspace (directSumSubspace (existsMatrixDiagonal n K) (existsMatrixDiagonal n I)) (existsMatrixDiagonal n (BinaryForms.piSubspace U))) := i4Impl.subInProof_5 (subsemiringDep.reflImpl _)
  have h3 := (i1Impl.trans (i2Impl.trans (i3Impl.trans powBoundInProof_12))).subsemiringDep_10 h2
  rw [sIdentityForallCommGt] at h3
  have h4 := SubSupportMonomialCondition.indepFunGt (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [binEntropyInProof, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
