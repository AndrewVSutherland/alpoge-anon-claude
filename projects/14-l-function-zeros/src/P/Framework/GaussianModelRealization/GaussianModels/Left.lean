module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagPreorder
public import P.Framework.GaussianModelRealization.GaussianModels.SubSumMatrixCases
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2
import P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt
import P.Framework.GaussianModelRealization.GaussianModels.SingleIdentityCondition

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

section subFinrank
variable {M : SubmoduleSystem.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem scalarColumnImageBound_4 (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) (i : ι) :
    columnImage (fun m => q m i) (U i) ≤ detNeZero_2 q U :=
  BotSupEqIntegrableOnExpMulIicTheory.scalarColumnImageBound_4 q U i

theorem bBound_7 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {B : M.Sub μ}
    (h : ∀ i, columnImage (fun m => q m i) (U i) ≤ B) : detNeZero_2 q U ≤ B :=
  Finset.sup_le fun i _ => h i

theorem scalarColumnImageIff {v : μ → ℚ} {U : M.Sub Unit} {x} :
    x ∈ (columnImage v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y :=
  SubmoduleSystem.Sub.scalarColumnImageIff

theorem arithmeticActionIdentity_82 {q : Matrix μ ι ℚ} {U : ι → M.Sub Unit} {x} :
    x ∈ (detNeZero_2 q U).1 ↔ ∃ y : ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arithmeticAction M.W q y := by
  classical
  constructor
  · intro hx
    have hle : detNeZero_2 q U ≤ (univ.inf fun i => (U i).comap (matrixInProof_76 ℚ fun _ : Unit => i)).map q := by
      refine bBound_7 fun i => fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := scalarColumnImageIff.1 hx
      refine ⟨Pi.single i y, infIff.2 fun j _ => comapSubmoduleIff_4.2 ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hy
        · simp only [Pi.single_eq_of_ne h]; exact (U j).1.zero_mem
      · funext m; simp [arithmeticActionEqSum, Pi.single_apply]
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y, fun i => comapSubmoduleIff_4.1 (infIff.1 hy i (mem_univ i)), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    have : arithmeticAction M.W q y = ∑ i, fun m => q m i • y i := by
      funext m; simp [arithmeticActionEqSum, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => scalarColumnImageBound_4 q U i (scalarColumnImageIff.2 ⟨y i, hy i, rfl⟩)

theorem subIff_7 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (mvPolynomialIffEval p K).1 ↔ ∀ k, (fun _ => arithmeticAction M.W p x k) ∈ (K k).1 := by
  simp only [FlatRealization.mvPolynomialIffEval, infIff, mem_univ, true_implies]
  rfl

theorem matrixIdentity_109 [DecidableEq μ] (K : M.Sub Unit) :
    mvPolynomialIffEval (1 : Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  aEqB fun x => by simp only [TagReadTheory.subIff_7, arithmeticActionEqEval, aevalMemSubmodule_3]

theorem matrixIdentity_65 [DecidableEq μ] (U : μ → M.Sub Unit) : detNeZero_2 (1 : Matrix μ μ ℚ) U = mvPolynomialIffEval 1 U :=
  aEqB fun x => by simp [TagReadTheory.arithmeticActionIdentity_82, TagReadTheory.subIff_7, arithmeticActionEqEval]

theorem subEqTop_3 : pow μ (⊤ : M.Sub Unit) = ⊤ :=
  SubmoduleSystem.Sub.subEqTop_3

theorem spanBound_2 {U V : M.Sub Unit} (h : U ≤ V) : pow μ U ≤ pow μ V :=
  BotSupEqIntegrableOnExpMulIicTheory.spanBound_2 h

theorem scalarColumnImageBound (v : μ → ℚ) (U : M.Sub Unit) : columnImage v U ≤ pow μ U :=
  BotSupEqIntegrableOnExpMulIicTheory.scalarColumnImageBound v U

theorem scalarColumnImageIdentity (v : μ → ℚ) (U V : M.Sub Unit) : columnImage v (U ⊔ V) = columnImage v U ⊔ columnImage v V :=
  BotSupEqIntegrableOnExpMulIicTheory.scalarColumnImageIdentity v U V

theorem bBoundSpanBoundLe (q : Matrix μ ι ℚ) {U : ι → M.Sub Unit} {A : M.Sub Unit} (h : ∀ i, U i ≤ A) :
    detNeZero_2 q U ≤ pow μ A :=
  BotSupEqIntegrableOnExpMulIicTheory.bBoundSpanBoundLe q h

theorem matrixIdentity_68 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    detNeZero_2 (Matrix.fromCols q q') (Sum.elim U U') = detNeZero_2 q U ⊔ detNeZero_2 q' U' :=
  BotSupEqIntegrableOnExpMulIicTheory.matrixIdentity_68 q q' U U'

theorem matrixIdentity_195 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit)
    (K' : κ' → M.Sub Unit) :
    mvPolynomialIffEval (Matrix.fromRows p p') (Sum.elim K K') = mvPolynomialIffEval p K ⊓ mvPolynomialIffEval p' K' :=
  aEqB fun x => by
    simp only [TagReadTheory.subIff_7, arithmeticActionEqElim, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      SubmoduleSystem.Sub.iffIff]

theorem topIdentity_7 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : mvPolynomialIffEval p K = ⊤ := by
  rw [FlatRealization.mvPolynomialIffEval, Finset.univ_eq_empty, Finset.inf_empty]

theorem bBoundSumSmulLe (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) {U : ι → M.Sub Unit}
    {U' : ι' → M.Sub Unit} {K : M.Sub Unit}
    (h : ∀ i, ∃ (c : ι' → ℚ), (∀ m, q m i = ∑ j, q' m j * c j) ∧
      ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    detNeZero_2 q U ≤ detNeZero_2 q' U' ⊔ pow μ K := by
  refine bBound_7 fun i x hx => ?_
  obtain ⟨c, hq, hc⟩ := h i
  obtain ⟨y, hy, rfl⟩ := scalarColumnImageIff.1 hx
  have e : (fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m
    simp only [hq m, Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h0 : c j = 0
  · simp [h0]
  refine Submodule.smul_mem _ _ ?_
  refine ((SubmoduleSystem.Sub.monoIdentity _ (hc j h0)).trans ?_) (scalarColumnImageIff.2 ⟨y, hy, rfl⟩)
  exact (SubmoduleSystem.Sub.subDirectSumSubmodules _ _ _).le.trans (sup_le_sup (scalarColumnImageBound_4 q' U' j) (scalarColumnImageBound _ K))

def left (κ : Type) [Fintype κ] (S : M.Sub ι) : M.Sub (ι × κ) :=
  univ.inf fun k : κ => S.comap (matrixInProof_76 ℚ fun i => (i, k))
def right (ι : Type) [Fintype ι] (T : M.Sub κ) : M.Sub (ι × κ) :=
  univ.inf fun i : ι => T.comap (matrixInProof_76 ℚ fun k => (i, k))

theorem iffMemUnivForallTrueLeft {S : M.Sub ι} {x} : x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp [left, infIff, arithmeticActionIdentity_19]
theorem iffMemUnivForallTrueLeft_2 {T : M.Sub κ} {x} : x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp [right, infIff, arithmeticActionIdentity_19]

theorem singleIdentityIdentity_2 (S : M.Sub ι) (T : M.Sub κ) : S.rectProd T = left κ S ⊓ right ι T :=
  aEqB fun x => by simp only [KernelsElementsTheory.iffAndCongrSwap, SubmoduleSystem.Sub.iffIff, iffMemUnivForallTrueLeft, iffMemUnivForallTrueLeft_2]

omit [Fintype μ] in
theorem arithmeticActionIdentity_116 [DecidableEq κ] (t : Matrix μ ι ℚ) (x : ι × κ → M.W) (p : μ × κ) :
    arithmeticAction M.W (t ⊗ₖ (1 : Matrix κ κ ℚ)) x p = arithmeticAction M.W t (fun i => x (i, p.2)) p.1 := by
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype μ] in
theorem arithmeticActionIdentity_115 [DecidableEq ι] (t : Matrix μ κ ℚ) (x : ι × κ → M.W) (p : ι × μ) :
    arithmeticAction M.W ((1 : Matrix ι ι ℚ) ⊗ₖ t) x p = arithmeticAction M.W t (fun k => x (p.1, k)) p.2 := by
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]

theorem matrixIdentity_382 [DecidableEq μ'] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    left μ' (mvPolynomialIffEval p K) = mvPolynomialIffEval (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun k => K k.1 :=
  aEqB fun x => by
    simp only [iffMemUnivForallTrueLeft, TagReadTheory.subIff_7, arithmeticActionIdentity_116, Prod.forall]
    exact forall_comm

theorem matrixIdentity_369 [DecidableEq μ] (p : Matrix κ μ' ℚ) (K : κ → M.Sub Unit) :
    right μ (mvPolynomialIffEval p K) = mvPolynomialIffEval ((1 : Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  aEqB fun x => by simp only [iffMemUnivForallTrueLeft_2, TagReadTheory.subIff_7, arithmeticActionIdentity_115, Prod.forall]

theorem matrixIdentity_328 [DecidableEq μ'] (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    left μ' (detNeZero_2 q U) = detNeZero_2 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine aEqB fun x => ?_
  simp only [iffMemUnivForallTrueLeft, TagReadTheory.arithmeticActionIdentity_82]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.2 p.1, fun p => hy p.2 p.1,
      funext fun p => by rw [arithmeticActionIdentity_116]; exact congrFun (hx p.2) p.1⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun m => arithmeticActionIdentity_116 q y (m, k)⟩

theorem matrixIdentity_282 [DecidableEq μ] (q : Matrix μ' ι ℚ) (U : ι → M.Sub Unit) :
    right μ (detNeZero_2 q U) = detNeZero_2 ((1 : Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine aEqB fun x => ?_
  simp only [iffMemUnivForallTrueLeft_2, TagReadTheory.arithmeticActionIdentity_82]
  constructor
  · intro h
    choose y hy hx using h
    exact ⟨fun p => y p.1 p.2, fun p => hy p.1 p.2,
      funext fun p => by rw [arithmeticActionIdentity_115]; exact congrFun (hx p.1) p.2⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨fun k => y (i, k), fun k => hy (i, k), funext fun m => arithmeticActionIdentity_115 q y (i, m)⟩
end subFinrank

theorem subEqBot_16 {M : FiniteMassSubmoduleSystem.{0} ℚ} {B : Set (M.Sub Unit)} {ι : Type} [Fintype ι] {S : M.Sub ι}
    (h : SubSumMatrixCases B ι S) : ∃ (κ : Type) (_ : Fintype κ) (U : κ → M.Sub Unit),
      (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧ ((∃ q, S = detNeZero_2 q U) ∨ ∃ p, S = mvPolynomialIffEval p U) := by
  cases h with
  | sum v U hU =>
    exact ⟨_, inferInstance, U, fun k => (hU k).imp_right Or.inl,
      Or.inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | ker v U hU =>
    refine ⟨_, inferInstance, Sum.elim U fun _ => ⊥, ?_, Or.inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      · exact (hU i).imp_right Or.inl
      · exact Or.inr (Or.inr rfl)
    rw [matrixIdentity_195, ← matrixIdentity_65, FlatRealization.detNeZero_2, Finset.sup_univ_eq_iSup]
    congr 1
    · exact iSup_congr fun i => congrArg (columnImage · (U i)) (funext fun m => by
        simp [Matrix.one_apply, Pi.single_apply])
    · exact aEqB fun x => by
        simp [TagReadTheory.subIff_7, submoduleSystemIffArithmeticAction, subIff_3, funext_iff]

end ArithmeticProofFramework.FlatRealization.TagReadTheory
