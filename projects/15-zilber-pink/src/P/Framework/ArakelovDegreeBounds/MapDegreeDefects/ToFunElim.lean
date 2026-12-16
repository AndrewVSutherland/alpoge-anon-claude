module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace AnalyticOnNhdBallMapsToKroneckerData
variable {A : ArithmeticGaussianGeometry} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem sIdentity_6 {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := SubmoduleSystem.Sub.ext h

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (reindexMatrix ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [arithmeticActionEqSum, reindexMatrix, ← Equiv.eq_symm_apply]

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [arithmeticActionEqSum, intMatrixCast, projLeftMatrix]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → A.M.W) : ArithmeticProofFramework.arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [arithmeticActionEqSum, intMatrixCast, inclRightMatrix]

theorem subIff_3 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem inlIff {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (directSumSubspace S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSubspace e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [SubmoduleSystem.Sub.specIffTop]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [arithmeticActionIdentity_15]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [arithmeticActionIdentity_15, Function.comp_def] using hy

theorem flatIffElim {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionCastRingHom]

theorem castRingHomIffElim {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (firstProjection S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [SubmoduleSystem.Sub.specIffTop]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [arithmeticActionEqInl (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, arithmeticActionEqInl (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem iffKeyInf {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.toSubmoduleSystem.limInfMem fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem iffEquivIdentity {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [BinaryForms.piSubspace, iffKeyInf]; refine forall_congr' fun j => ?_
  change ArithmeticProofFramework.arithmeticAction A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [arithmeticAction]

theorem iffSubmoduleSystemSub {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (existsMatrixDiagonal n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := SubmoduleSystem.Sub.submoduleSystemIff

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem equivEqS : reindexSubspace (Equiv.refl ι) S = S := sIdentity_6 fun x => by rw [iffSub]; rfl

theorem sIdentityEq (e : ι ≃ κ) (f : κ ≃ μ) : reindexSubspace (e.trans f) S = reindexSubspace f (reindexSubspace e S) := sIdentity_6 fun x => by rw [iffSub, iffSub, iffSub]; rfl

theorem sIdentity_14 {e : ι ≃ κ} (h : reindexSubspace e S = T) : reindexSubspace e.symm T = S := by
  subst h
  exact sIdentity_6 fun x => by
    rw [iffSub, iffSub, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem sumCongrIdentity {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    reindexSubspace (e.sumCongr f) (directSumSubspace S T) = directSumSubspace (reindexSubspace e S) (reindexSubspace f T) := sIdentity_6 fun x => by
  rw [iffSub, inlIff, inlIff, iffSub, iffSub]
  rfl

theorem equivIdentity_14 : reindexSubspace (Equiv.sumComm ι κ) (directSumSubspace S T) = directSumSubspace T S := sIdentity_6 fun x => by
  rw [iffSub, inlIff, inlIff]
  exact and_comm

theorem equivIdentity_6 : reindexSubspace (Equiv.sumAssoc ι κ μ) (directSumSubspace (directSumSubspace S T) V) = directSumSubspace S (directSumSubspace T V) := sIdentity_6 fun x => by
  rw [iffSub, inlIff, inlIff, inlIff, inlIff, and_assoc]
  rfl

def toFunElim_3 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem sIdentityInlIffEq : reindexSubspace (toFunElim_3 ι κ μ) (directSumSubspace S (directSumSubspace T V)) = directSumSubspace T (directSumSubspace S V) := sIdentity_6 fun x => by
  rw [iffSub, inlIff, inlIff, inlIff, inlIff]
  exact and_left_comm

theorem equivEqS_2 [IsEmpty κ] : reindexSubspace (Equiv.sumEmpty ι κ) (directSumSubspace S T) = S := sIdentity_6 fun x => by
  rw [iffSub, inlIff]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem sIdentity_2 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := sIdentity_6 fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem elimIdentity_5 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    BinaryForms.piSubspace (Sum.elim U U') = directSumSubspace (BinaryForms.piSubspace U) (BinaryForms.piSubspace U') := sIdentity_6 fun x => by
  rw [iffEquivIdentity, inlIff, iffEquivIdentity, iffEquivIdentity, Sum.forall]
  rfl

theorem sIdentityEq_2 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : reindexSubspace e (BinaryForms.piSubspace U) = BinaryForms.piSubspace (U ∘ e.symm) := sIdentity_6 fun x => by
  rw [iffSub, iffEquivIdentity, iffEquivIdentity]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem uIdentity (U : A.M.Sub Unit) : BinaryForms.piSubspace (fun _ : Unit => U) = U := sIdentity_6 fun x => by
  rw [iffEquivIdentity]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem subEqBot_6 : BinaryForms.piSubspace (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := sIdentity_6 fun x => by
  rw [iffEquivIdentity, subIff_3]
  exact ⟨fun h => funext fun i => congrFun (subIff_3.1 (h i)) (), by rintro rfl j; exact subIff_3.2 rfl⟩

def toFunElim_5 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem addIdentity_242 (n : ℕ) : reindexSubspace (toFunElim_5 ι n) (directSumSubspace S (existsMatrixDiagonal n S)) = existsMatrixDiagonal (n + 1) S := sIdentity_6 fun x => by
  rw [iffSub, inlIff, iffSubmoduleSystemSub, iffSubmoduleSystemSub, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem flatIdentity : flat (reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace Q (directSumSubspace V T'))) = directSumSubspace (flat Q) T' := sIdentity_6 fun x => by
  rw [flatIffElim, iffSub, inlIff, inlIff, inlIff, flatIffElim]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem elimIdentity_33 : firstProjection (reindexSubspace (Equiv.sumSumSumComm ι κ μ ν) (directSumSubspace Q (directSumSubspace V T'))) = directSumSubspace (firstProjection Q) V := sIdentity_6 fun x => by
  rw [castRingHomIffElim, inlIff, castRingHomIffElim]
  constructor
  · rintro ⟨z, hz⟩
    rw [iffSub, inlIff, inlIff] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, hvImpl⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [iffSub, inlIff, inlIff]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact hvImpl
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem matrixIdentity_368 : projLeftMatrix (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (projLeftMatrix ι κ) 0 0 (projLeftMatrix μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [projLeftMatrix, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem matrixEqT [DecidableEq ι] (t : Matrix κ ι ℤ) :
    projLeftMatrix κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, projLeftMatrix, Matrix.fromRows_apply_inl]

end AnalyticOnNhdBallMapsToKroneckerData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
