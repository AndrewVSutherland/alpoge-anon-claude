module
public import P.Framework.GaussianModels.StepRankIntegrals.GaussianRealSub
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.FromColsISupSumTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{u} K} {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

theorem valueNonneg_5 (A : M.Sub ρ) : 0 ≤ rank A := ENNReal.toReal_nonneg
theorem powLePowLeftSuccLeSuccLe {A B : M.Sub ρ} (h : A ≤ B) : rank A ≤ rank B := RealValuedLattice.strictMonotoneLe h

theorem relBound_5 (t : Matrix ρ' ρ K) (A B : M.Sub ρ) :
    RealValuedLattice.rel (L := M.Sub ρ') (A.map t) (B.map t) ≤ RealValuedLattice.rel A B := by
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, ← FiniteMassSubmoduleSystem.relIdentity_4]
  exact ENNReal.toReal_mono (FiniteMassSubmoduleSystem.relDistinct _ _) (M.relBound_5 t A B)

theorem infLeInfRightComapSubmodule (t : Matrix ρ' ρ K) {A B : M.Sub ρ} (h : B ≤ A) :
    rank (M := M) (A.map t) - rank (M := M) (B.map t) ≤ rank A - rank B := by
  have e := relBound_5 (M := M) t A B
  simp only [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq, inf_eq_right.2 h, inf_eq_right.2 (SubmoduleSystem.Sub.monoIdentity t h)] at e
  exact e

theorem subBound_3 (t : Matrix ρ' ρ K) (A : M.Sub ρ) : rank (M := M) (A.map t) ≤ rank A := FiniteMassSubmoduleSystem.subBound_3 t A

theorem addZero [DecidableEq ρ] {t : Matrix ρ' ρ K} {s : Matrix ρ ρ' K} (h : s * t = 1) (A : M.Sub ρ) :
    rank (M := M) (A.map t) = rank A := by
  rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker t A, SubmoduleSystem.Sub.comapSubmoduleEqBot h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

section
omit [Fintype κ] [Fintype κ']
theorem scalarColumnImageBound_5 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) (i : κ) :
    columnImage (fun j => (v j i : K)) (U i) ≤ columnSpan v U :=
  le_iSup (fun i => SubmoduleSystem.Sub.columnImage (fun j => (v j i : K)) (U i)) i

theorem sBound_10 {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit} {S : M.Sub ρ}
    (h : ∀ i, columnImage (fun j => (v j i : K)) (U i) ≤ S) : columnSpan v U ≤ S := iSup_le h

theorem monotoneInProof_11 (v : Matrix ρ κ ℤ) : Monotone (columnSpan (M := M) v) := fun _ _ h =>
  sBound_10 fun i => (SubmoduleSystem.Sub.scalarColumnImageInclusion _ (h i)).trans (scalarColumnImageBound_5 v _ i)

theorem leBotIffSBound (v : Matrix ρ κ ℤ) : columnSpan (M := M) v ⊥ = ⊥ :=
  le_bot_iff.1 (sBound_10 fun _ => (SubmoduleSystem.Sub.subEqBot_2 _).le)

theorem topIdentity_27 [DecidableEq ρ] {v : Matrix ρ κ ℤ} {U : κ → M.Sub Unit}
    (h : ∀ j, ∃ i, U i = ⊤ ∧ ∀ j', v j' i = if j' = j then 1 else 0) : columnSpan v U = ⊤ := by
  choose f hf using h
  refine top_unique (le_trans (SubmoduleSystem.Sub.xMembership_4.2 fun x _ => ?_) (iSup_le fun j => scalarColumnImageBound_5 v U (f j)))
  rw [FiniteMassSubmoduleSystem.ofFiniteSupUnivEqISupEq]
  have e : x = ∑ j, fun j' => ((v j' (f j) : ℤ) : K) • x j := by
    funext j'
    simp [Finset.sum_apply, hf]
  rw [e]
  exact Submodule.sum_mem_iSup fun j => SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨x j, by rw [(hf j).1]; exact SubmoduleSystem.Sub.xMemSub _, rfl⟩

theorem topIdentityImp [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hvImpl : GaussianRealCondition v) : columnSpan (M := M) v ⊤ = ⊤ :=
  topIdentity_27 fun j => (hvImpl j).imp fun _ hi => ⟨rfl, hi⟩

theorem mulIdentity_349 (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    (columnSpan v U).map (intMatrixCast K p) = columnSpan (p * v) U := by
  simp only [columnSpan, FiniteMassSubmoduleSystem.submoduleSystemEqSub, SubmoduleSystem.Sub.scalarColumnImageIdentity_3]
  congr 1
  funext i
  congr 1
  funext j
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem matrixEqInl_2 (v : Matrix ρ κ ℤ) (v' : Matrix ρ κ' ℤ) (U : κ ⊕ κ' → M.Sub Unit) :
    columnSpan (Matrix.fromCols v v') U = columnSpan v (fun i => U (.inl i)) ⊔ columnSpan v' fun i => U (.inr i) := by
  simp only [columnSpan, iSup_sum, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

theorem matrixEqBot_8 (U : κ → M.Sub Unit) : columnSpan (0 : Matrix ρ κ ℤ) U = ⊥ :=
  le_bot_iff.1 <| sBound_10 fun i => by
    show (U i).map _ ≤ ⊥
    convert (SubmoduleSystem.Sub.matrixEqBot (U i)).le using 2
    ext
    simp

theorem matrixEqMul_24 {q : K} (hq : q ≠ 0) (w : ρ → K) (U : M.Sub Unit) : columnImage (fun j => q * w j) U = columnImage w U := by
  have e : (Matrix.of fun j (_ : Unit) => q * w j) = q • Matrix.of fun j (_ : Unit) => w j := by ext; simp
  simp only [SubmoduleSystem.Sub.columnImage]
  rw [e, SubmoduleSystem.Sub.smulMemMapSmulEq (IsUnit.mk0 q hq)]
end

private theorem submoduleSystemIdentity_58 (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    columnSpan v U = (SubmoduleSystem.Sub.pi U).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
  FiniteMassSubmoduleSystem.submoduleSystemIdentity_2 (intMatrixCast K v) U

theorem relBound_75 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    RealValuedLattice.rel (columnSpan v U) (columnSpan v V) ≤ ∑ i, RealValuedLattice.rel (U i) (V i) := by
  rw [submoduleSystemIdentity_58, submoduleSystemIdentity_58]
  refine (relBound_5 _ _ _).trans ?_
  rw [← FiniteMassSubmoduleSystem.relIdentity_4, M.relIdentity_12, ENNReal.toReal_sum fun _ _ => FiniteMassSubmoduleSystem.relDistinct _ _]
  exact (Finset.sum_congr rfl fun i _ => FiniteMassSubmoduleSystem.relIdentity_4 _ _).le

theorem subLeRel (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) :
    rank (columnSpan v U) - rank (columnSpan v V) ≤ ∑ i, RealValuedLattice.rel (U i) (V i) := by
  have e := relBound_75 v U V
  simp only [RealValuedLattice.rel, FiniteMassSubmoduleSystem.subCardEq] at e ⊢
  linarith [powLePowLeftSuccLeSuccLe (M := M) (inf_le_right : columnSpan v U ⊓ columnSpan v V ≤ columnSpan v V)]

theorem subLeSum_2 (v : Matrix ρ κ ℤ) (U V : κ → M.Sub Unit) (h : V ≤ U) :
    rank (columnSpan v U) - rank (columnSpan v V) ≤ ∑ i, (rank (U i) - rank (V i)) :=
  (subLeRel v U V).trans_eq <| Finset.sum_congr rfl fun i _ => by
    rw [RealValuedLattice.rel, inf_eq_right.2 (h i)]; rfl

theorem matrixEqSum_8 [DecidableEq ρ] (U : ρ → M.Sub Unit) :
    rank (columnSpan (1 : Matrix ρ ρ ℤ) U) = ∑ j, rank (U j) := by
  rw [submoduleSystemIdentity_58, addZero (s := Matrix.of fun (p : Unit × ρ) k => ((1 : Matrix ρ ρ ℤ) k p.2 : K)),
    FiniteMassSubmoduleSystem.submoduleSystemEqSum]
  ext ⟨⟨⟩, j⟩ ⟨⟨⟩, j'⟩
  simp [Matrix.mul_apply, Matrix.one_apply, @eq_comm _ j']

omit [Fintype κ'] in
theorem mulBoundInProof_94 (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ) {U : κ → M.Sub Unit} {U' : κ' → M.Sub Unit}
    (h : ∀ i i', q i i' ≠ 0 → U' i' ≤ U i) : columnSpan (v * q) U' ≤ columnSpan v U :=
  sBound_10 fun i' => SubmoduleSystem.Sub.xMembership_4.2 fun x hx => by
    obtain ⟨y, hy, hxy⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
    have e : x = ∑ i, fun j => (v j i : K) • ((q i i' : K) • y) := by
      rw [hxy]
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply, Finset.sum_smul, mul_smul]
    rw [e]
    refine (columnSpan v U).1.sum_mem fun i _ => ?_
    by_cases hq : q i i' = 0
    · convert (columnSpan v U).1.zero_mem using 1; funext j; simp [hq]
    · exact SubmoduleSystem.Sub.xMembership_4.1 (scalarColumnImageBound_5 v U i) _ (SubmoduleSystem.Sub.scalarColumnImageIff.2
        ⟨_, SubmoduleSystem.Sub.xMembership_4.1 (h i i' hq) _ ((U' i').1.smul_mem (q i i' : K) hy), rfl⟩)

section Blocks
omit [Fintype κ] [Fintype κ']
variable [DecidableEq ρ] [DecidableEq ρ'] (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
  (U : κ ⊕ κ' → M.Sub Unit)

omit [DecidableEq ρ'] in
private theorem matrixIdentity_602 (V : κ → M.Sub Unit) :
    rank (columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) V) = rank (columnSpan v V) := by
  have e : Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = Matrix.fromRows (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ' ρ ℤ) * v := by
    rw [Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [e, ← mulIdentity_349, addZero (s := intMatrixCast K (Matrix.fromCols (1 : Matrix ρ ρ ℤ) (0 : Matrix ρ ρ' ℤ)))]
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

theorem inlLeMatrix : rank (columnSpan v fun i => U (.inl i)) + rank (columnSpan v' fun i => U (.inr i)) ≤
    rank (columnSpan (Matrix.fromBlocks v w 0 v') U) := by
  set X := columnSpan (Matrix.fromBlocks v w 0 v') U
  let P : Matrix ρ' (ρ ⊕ ρ') ℤ := Matrix.fromCols 0 1
  have hP : P * Matrix.fromBlocks v w 0 v' = Matrix.fromCols 0 v' := by
    ext i (j | j) <;> simp [P, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hP0 : P * Matrix.fromRows v (0 : Matrix ρ' κ ℤ) = 0 := by
    ext i j
    simp [P, Matrix.mul_apply, Fintype.sum_sum_type]
  have hmapImpl : X.map (intMatrixCast K P) = columnSpan v' fun i => U (.inr i) := by
    rw [mulIdentity_349, hP, matrixEqInl_2, matrixEqBot_8, bot_sup_eq]
  have hkerImpl : columnSpan (Matrix.fromRows v (0 : Matrix ρ' κ ℤ)) (fun i => U (.inl i)) ≤
      X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast K P) ⊥ := by
    refine le_inf (sBound_10 fun i => ?_) (SubmoduleSystem.Sub.comapSubmoduleIff.1 (by rw [mulIdentity_349, hP0, matrixEqBot_8]))
    have e : (fun j => ((Matrix.fromRows v (0 : Matrix ρ' κ ℤ) j i : ℤ) : K)) =
        fun j => ((Matrix.fromBlocks v w 0 v' j (.inl i) : ℤ) : K) := by
      funext j; cases j <;> simp
    rw [e]; exact scalarColumnImageBound_5 _ U (.inl i)
  have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast K P) X
  rw [hmapImpl] at this
  linarith [powLePowLeftSuccLeSuccLe hkerImpl, matrixIdentity_602 (ρ' := ρ') v fun i => U (.inl i)]

theorem matrixEqInl_3 : rank (columnSpan (Matrix.fromBlocks v 0 0 v') U) =
    rank (columnSpan v fun i => U (.inl i)) + rank (columnSpan v' fun i => U (.inr i)) := by
  refine le_antisymm ((powLePowLeftSuccLeSuccLe (sBound_10 ?_)).trans (FiniteMassSubmoduleSystem.rank_directSum _ _).le) (inlLeMatrix v 0 v' U)
  intro i
  refine SubmoduleSystem.Sub.xMembership_4.2 fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := SubmoduleSystem.Sub.scalarColumnImageIff.1 hx
  subst hxy
  refine SubmoduleSystem.Sub.directSumSubmodulesIffInl.2 ⟨?_, ?_⟩ <;> rcases i with i | i
  · exact SubmoduleSystem.Sub.xMembership_4.1 (scalarColumnImageBound_5 v _ i) _ (SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨y, hy, by funext j; simp⟩)
  · convert (columnSpan v fun i => U (.inl i)).1.zero_mem using 1; funext j; simp
  · convert (columnSpan v' fun i => U (.inr i)).1.zero_mem using 1; funext j; simp
  · exact SubmoduleSystem.Sub.xMembership_4.1 (scalarColumnImageBound_5 v' _ i) _ (SubmoduleSystem.Sub.scalarColumnImageIff.2 ⟨y, hy, by funext j; simp⟩)
end Blocks

end ArithmeticProofFramework.FromColsISupSumTheory
