module

public import P.Framework.GaussianModelRealization.GaussianModels.AevalIff
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

section detNeZero_2
variable {M : SubmoduleSystem.{0} ℚ} {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem scalarColumnImageInclusion (v : σ → ℚ) {U U' : M.Sub Unit} (h : U ≤ U') : columnImage v U ≤ columnImage v U' :=
  monoIdentity _ h

theorem scalarColumnImageIdentity (v : σ → ℚ) (U U' : M.Sub Unit) : columnImage v (U ⊔ U') = columnImage v U ⊔ columnImage v U' :=
  Sub.subDirectSumSubmodules _ _ _

theorem scalarColumnImageBound (v : σ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow σ U := by
  have h := arithmeticActionSumMemLe (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rw [nIdentity] at h
  exact h

theorem scalarColumnImageEqBot (U : M.Sub Unit) : columnImage (fun _ : σ => (0 : ℚ)) U = ⊥ :=
  le_bot_iff.1 <| comapSubmoduleIff_3.2 <| le_top.trans (comapSubmoduleEqTop (ι := Unit) (⊥ : M.Sub σ)).ge

theorem spanBound_2 {U U' : M.Sub Unit} (h : U ≤ U') : pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.aevalMemSubmodule_3.2 fun i => h (Sub.aevalMemSubmodule_3.1 hx i)

theorem scalarColumnImageBound_4 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    columnImage (fun m => q m i) (U i) ≤ detNeZero_2 q U :=
  le_sup (f := fun i => columnImage (fun m => q m i) (U i)) (mem_univ i)

theorem supMonoFunLe (q : Matrix σ ι ℚ) {U U' : ι → M.Sub Unit} (h : ∀ i, U i ≤ U' i) :
    detNeZero_2 q U ≤ detNeZero_2 q U' :=
  sup_mono_fun fun i _ => scalarColumnImageInclusion _ (h i)

theorem bBoundSpanBoundLe (q : Matrix σ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    detNeZero_2 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (scalarColumnImageBound _ _).trans (spanBound_2 (h i))

theorem scalarColumnImageBound_6 (v : σ → ℚ) (U K : M.Sub Unit) : columnImage v (U ⊔ K) ≤ columnImage v U ⊔ pow σ K :=
  (scalarColumnImageIdentity v U K).le.trans (sup_le_sup_left (scalarColumnImageBound v K) _)

theorem leAntisymmSupLeEq_4 {q q' : Matrix σ ι ℚ} {U U' : ι → M.Sub Unit} {T : M.Sub σ}
    (h : ∀ i, columnImage (fun m => q m i) (U i) ⊔ T = columnImage (fun m => q' m i) (U' i) ⊔ T) :
    detNeZero_2 q U ⊔ T = detNeZero_2 q' U' ⊔ T := by
  refine le_antisymm ?_ ?_ <;> refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (scalarColumnImageBound_4 _ _ i) _))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (scalarColumnImageBound_4 _ _ i) _))

theorem matrixIdentity_68 (q : Matrix σ ι ℚ) (q' : Matrix σ κ ℚ) (U : ι → M.Sub Unit)
    (U' : κ → M.Sub Unit) :
    detNeZero_2 (Matrix.fromCols q q') (Sum.elim U U') = detNeZero_2 q U ⊔ detNeZero_2 q' U' := by
  rw [detNeZero_2, ← univ_disjSum_univ, sup_disjSum]
  rfl

variable [DecidableEq σ]

theorem matrixIdentity_109 (K : M.Sub Unit) : mvPolynomialIffEval (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine aEqB fun x => ?_
  rw [mvPolynomialIffEval, infIff, Sub.aevalMemSubmodule_3]
  refine forall_congr' fun k => ?_
  simp only [mem_univ, true_implies]
  have e := arithmeticActionIdentity_10 (W := M.W) (fun _ : Unit => k) (Matrix.of fun _ m => (1 : Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ i hi => Matrix.one_apply_ne hi.symm) x
  exact submoduleSystemIffArithmeticAction.trans (e ▸ Iff.rfl)

theorem matrixIdentity_65 (U : M.Sub Unit) : detNeZero_2 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (bBoundSpanBoundLe _ fun _ => le_rfl) ?_
  rw [← matrixIdentity_109, mvPolynomialIffEval]
  refine univLeB (A := fun _ => U) (B := detNeZero_2 (1 : Matrix σ σ ℚ) fun _ => U)
    (fun j => Matrix.of fun _ m => (1 : Matrix σ σ ℚ) j m)
    (fun j => Matrix.of fun m _ => (1 : Matrix σ σ ℚ) m j) ?_
    fun j => scalarColumnImageBound_4 (1 : Matrix σ σ ℚ) (fun _ => U) j
  refine Matrix.ext fun a b => ?_
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]

theorem leAntisymmSupLeEq (U K : M.Sub Unit) : pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (spanBound_2 le_sup_left) (spanBound_2 le_sup_right))
  rw [← matrixIdentity_65, ← matrixIdentity_65 (U := U)]
  exact Finset.sup_le fun i _ => (scalarColumnImageBound_6 (fun m => (1 : Matrix σ σ ℚ) m i) U K).trans
    (sup_le_sup_right (scalarColumnImageBound_4 (1 : Matrix σ σ ℚ) (fun _ => U) i) _)
end detNeZero_2

section rel
variable (M : MeasuredSubmoduleSystem.{0} ℚ) {ι σ : Type} [Fintype ι] [Fintype σ]

theorem relBound_12 (A B C : M.toSubmoduleSystem.Sub σ) : M.rel (A ⊔ B) C ≤ M.rel A C + M.rel B C :=
  (M.relBound_2 _ (C ⊔ B) _).trans (add_le_add (M.relLeENNReal A C B) (M.relIdentity_7 B C).le)

theorem relBound_61 {J : Type} (s : Finset J) (A : J → M.toSubmoduleSystem.Sub σ) (C : M.toSubmoduleSystem.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (relBound_12 M _ _ _).trans (add_le_add le_rfl ih)

theorem relBound_28 (q : Matrix σ ι ℚ) (U X : ι → M.toSubmoduleSystem.Sub Unit) {T : M.toSubmoduleSystem.Sub σ}
    (h : ∀ i, columnImage (fun m => q m i) (X i) ≤ T) : M.rel (detNeZero_2 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (relBound_61 M _ _ _).trans <| sum_le_sum fun i _ =>
    (M.relBound _ (h i)).trans (M.relBound_5 _ _ _)
end rel

section logPos
variable {M : CompleteMeasuredSubmoduleSystem.{0} ℚ} {A B : M.toSubmoduleSystem.Sub Unit} (W : SubReadSurjReadData M A B)
  {ι σ : Type} [Fintype ι] [Fintype σ]

omit [Fintype ι] in
theorem readEqSup (hBA : B ≤ A) (q : Matrix σ ι ℚ) {U : ι → M.toSubmoduleSystem.Sub Unit} (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) (s : Finset ι) :
    W.read σ ((s.sup fun i => columnImage (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => columnImage (fun m => q m i) (W.read Unit (U i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [W.hReadEqBot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.hTBound _ _ _ le_sup_right
      (sup_le ((scalarColumnImageBound _ _).trans (spanBound_2 (hA j))) (spanBound_2 hBA)) le_sup_right
      (sup_le (Finset.sup_le fun i _ => (scalarColumnImageBound _ _).trans (spanBound_2 (hA i))) (spanBound_2 hBA)),
      ih]
    congr 1
    exact W.matrixSub_6 _ (U j) (by rw [nIdentity]; exact hB j) (by rw [nIdentity]; exact hA j)

theorem readEqRel_2 (hBA : B ≤ A) (v : Matrix σ ι ℤ) {U : ι → M.toSubmoduleSystem.Sub Unit}
    (hB : ∀ i, B ≤ U i)
    (hA : ∀ i, U i ≤ A) : FiniteMassSubmoduleSystem.rank (columnSpan v fun i => W.read Unit (U i)) =
      (M.rel (detNeZero_2 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.relIdentity_15 σ _ _ le_sup_right (sup_le (bBoundSpanBoundLe _ hA) (spanBound_2 hBA)) le_rfl
      (spanBound_2 hBA),
    W.hReadEqBot, detNeZero_2, readEqSup W hBA _ hB hA univ, FiniteMassSubmoduleSystem.rank, columnSpan, sup_univ_eq_iSup]
  rfl
end logPos

section rangeWittVector
variable {C R : Type} [Preorder C] [Preorder R] {r r' : PreorderMatrixColTagData C R} {ρ : PreorderSubMonotoneTagData r}
  {ρ' : PreorderSubMonotoneTagData r'} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem lowIdentity_4 (ρ : PreorderSubMonotoneTagData r) (k : R) : ρ.low (fun _ : Unit => k) = ρ.K k := by
  simp [PreorderSubMonotoneTagData.low]

theorem basicEmptyGt (k : R) :
    PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have h := PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k) (ν := Empty) (μ := σ)
    (Empty.elim : Empty → C) (Empty.elim : Empty → R) 0 0 0
  rwa [sIdentity_2 (_ ⊓ _) ⊥, sIdentity_2 (_ ⊓ _) ⊥, Sub.subEqBot_2, Sub.subEqBot_2, bot_sup_eq,
    bot_sup_eq, lowIdentity_4, lowIdentity_4] at h

theorem univInductionOnGt {k : R} (q : Matrix σ ι ℚ) {U : ι → ρ.Sub Unit} {U' : ι → ρ'.Sub Unit}
    (h : ∀ i, PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k) Unit (U i) (U' i)) :
    PreorderSubMonotoneTagData.SubInfinitePlaceBasicTagCases ρ ρ' (fun _ : Unit => k) σ (detNeZero_2 q U ⊔ pow σ (ρ.K k))
      (detNeZero_2 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [detNeZero_2, detNeZero_2]
  generalize (univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using basicEmptyGt k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right (columnImage _ (U j)),
      sup_sup_distrib_right (columnImage _ (U' j))]
    have hj := (h j).map (Matrix.of fun m (_ : Unit) => q m j)
    rw [lowIdentity_4, lowIdentity_4] at hj
    exact hj.sup ih
end rangeWittVector

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
