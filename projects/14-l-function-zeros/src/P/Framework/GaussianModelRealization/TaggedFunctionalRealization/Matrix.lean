module

public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Length
public import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.AppIdentity
public import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

open Matrix
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.PreorderBlockTheory

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R] (r : PreorderMatrixColTagData C R)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

open Classical in
def mvPolynomialInProof_507 (R : Type) (a : C) : MatrixAttributeFromColsData C R := ⟨fun c => if c = a then 1 else 0, 0⟩
open Classical in
def mvPolynomialInProof_107 (C : Type) (b : R) : MatrixAttributeFromColsData C R := ⟨fun _ => 1, of fun k _ => if k = b then 1 else 0⟩

theorem monotoneInProof_42 : Monotone (mvPolynomialInProof_507 R : C → MatrixAttributeFromColsData C R) := by
  classical
  intro a a' h
  refine ⟨single a' a 1, 0, fun c' c hc => by simp_all [single_apply], fun _ _ hg => by simp at hg,
    ?_, by simp [mvPolynomialInProof_507]⟩
  ext c
  simp [mvPolynomialInProof_507, vecMul, dotProduct, single_apply, ite_and] <;> grind

theorem monotoneMvPolynomial_9 : Monotone (mvPolynomialInProof_107 C : R → MatrixAttributeFromColsData C R) := by
  classical
  intro b b' h
  refine ⟨1, single b' b 1, fun c' c hc => by simp_all [one_apply],
    fun e' e he => by simp_all [single_apply], by simp [mvPolynomialInProof_107], ?_⟩
  ext k c
  simp [mvPolynomialInProof_107, mul_apply, single_apply, one_apply] <;> grind

theorem mvPolynomialEqZero_49 (a : ι → C) : algebraMapIdentity r (mvPolynomialInProof_507 R ∘ a) = 0 := by
  have : isIntegralToSubring (mvPolynomialInProof_507 R ∘ a) = 0 := by ext x y; simp [isIntegralToSubring, mvPolynomialInProof_507]
  rw [algebraMapIdentity, this, r.zero]

section split
variable [DecidableEq ι] [DecidableEq κ] (a : ι → C) (b : κ → R) (t : Matrix κ ι ℚ)

def valuationLtOne_7 : Matrix ((ι ⊕ κ) × R ⊕ κ × R) ((ι ⊕ κ) × C) ℚ :=
  fromRows (isIntegralToSubring (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)))
    (matrixAckMembership (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)) (fromCols t 1))
def matrixInProof_15 : Matrix (κ ⊕ κ × R ⊕ κ × R) (ι ⊕ κ × C) ℚ :=
  fromBlocks t 0 0 (fromRows (isIntegralToSubring (mvPolynomialInProof_107 C ∘ b)) (matrixAckMembership (mvPolynomialInProof_107 C ∘ b) 1))

theorem elimBound_14 : r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valuationLtOne_7 a b t) ≤
    r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (matrixInProof_15 (C := C) b t) := by
  classical
  refine mulLeMax r (of fun x y => match x, y with
      | .inl (.inr k, e), .inl l => if l = k ∧ e = b k then -1 else 0
      | .inl (.inr k, e), .inr (.inr (l, f)) => if l = k ∧ e = b k ∧ f = e then 1 else 0
      | .inr (k, e), .inr (.inr (l, f)) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | .inl i, (.inl j, c) => if i = j ∧ c = a j then 1 else 0
      | .inr (k, d), (.inl j, c) => if d = c ∧ c = a j then t k j else 0
      | .inr (k, d), (.inr l, c) => if k = l ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (⟨_ | k, e⟩ | ⟨k, e⟩) (l | ⟨l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro (i | ⟨k, d⟩) ⟨_ | _, c⟩ h <;> simp_all
  · ext (⟨_ | k, e⟩ | ⟨k, e⟩) ⟨j | l, c⟩ <;>
      simp [valuationLtOne_7, matrixInProof_15, isIntegralToSubring, matrixAckMembership, mvPolynomialInProof_507, mvPolynomialInProof_107, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem elimMatrix_5 : r.N (Sum.elim b (Sum.elim Prod.snd Prod.snd)) (Sum.elim a Prod.snd)
      (matrixInProof_15 (C := C) b t) ≤
    r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (valuationLtOne_7 a b t) := by
  classical
  refine mulLeMax r (of fun x y => match x, y with
      | .inl k, .inr (l, e) => if l = k ∧ e = b k then 1 else 0
      | .inl k, .inl (.inr l, e) => if l = k ∧ e = b k then -1 else 0
      | .inr (.inl (k, e)), .inr (l, f) => if l = k ∧ f = e ∧ e = b k then 1 else 0
      | .inr (.inr (k, e)), .inr (l, f) => if l = k ∧ f = e then 1 else 0
      | _, _ => 0)
    (of fun x y => match x, y with
      | (.inl j, c), .inl i => if j = i ∧ c = a i then 1 else 0
      | (.inr k, c), .inl i => if c = a i then -t k i else 0
      | (.inr l, d), .inr (k, c) => if l = k ∧ d = c then 1 else 0
      | _, _ => 0) ?_ ?_ ?_
  · rintro (k | ⟨k, e⟩ | ⟨k, e⟩) (⟨_ | l, f⟩ | ⟨l, f⟩) h <;> simp_all
  · rintro ⟨_ | _, c⟩ (i | ⟨k, d⟩) h <;> simp_all
  · ext (k | ⟨k, e⟩ | ⟨k, e⟩) (i | ⟨l, c⟩) <;>
      simp [valuationLtOne_7, matrixInProof_15, isIntegralToSubring, matrixAckMembership, mvPolynomialInProof_507, mvPolynomialInProof_107, mul_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, ite_and, one_apply] <;> grind

theorem elimEqMvPolynomial_2 : lengthInProof r (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)) (fromCols t 1) =
    r.N b a t + lengthInProof r (mvPolynomialInProof_107 C ∘ b) (1 : Matrix κ κ ℚ) := by
  have e : submoduleMembership_2 r (Sum.elim (mvPolynomialInProof_507 R ∘ a) (mvPolynomialInProof_107 C ∘ b)) (fromCols t 1) =
      r.N b a t + submoduleMembership_2 r (mvPolynomialInProof_107 C ∘ b) 1 :=
    ((elimBound_14 r a b t).antisymm (elimMatrix_5 r a b t)).trans
      (r.block b _ a _ t _ 0).1
  rw [lengthInProof, lengthInProof, e, elimEqAdd_5, mvPolynomialEqZero_49, zero_add, add_tsub_assoc_of_le (submoduleMembershipBound r _ _)]
end split

theorem hcolsMatrix_2 : Nonempty (PreorderSubMonotoneTagData r) := by
  classical
  obtain ⟨M, U, hU, -, hM⟩ := (rankBoundElimIdentity r).surjectiveEqRel
  have evalDistinctSubMembership {ι κ : Type} [Fintype ι] [Fintype κ] (τ : ι → MatrixAttributeFromColsData C R) (q : Matrix κ ι ℚ) :
      FiniteMassSubmoduleSystem.rank (detNeZero_2 q (U ∘ τ)) = lengthInProof r τ q := by
    rw [detNeZero_2, Finset.sup_univ_eq_iSup]
    exact hM τ q
  refine ⟨⟨M.toCompleteMeasuredSubmoduleSystem, U ∘ mvPolynomialInProof_507 R, U ∘ mvPolynomialInProof_107 C, hU.comp monotoneInProof_42, hU.comp monotoneMvPolynomial_9,
    fun a b p q => ?_⟩⟩
  simp only [Function.comp_assoc]
  have e : ∀ K : _ → M.Sub Unit, mvPolynomialIffEval p K = (detNeZero_2 1 K).comap p := fun K => by
    rw [matrixIdentity_65, comapSubmoduleEqMul, Matrix.one_mul]
  rw [e, ← MeasuredSubmoduleSystem.relIdentity_6, mulIdentity_217, ← MeasuredSubmoduleSystem.relIdentity,
    ← ENNReal.toReal_eq_toReal_iff' (FiniteMassSubmoduleSystem.relDistinct _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal,
    FiniteMassSubmoduleSystem.relEqSub le_sup_right, ← matrixIdentity_68, ← Sum.comp_elim, evalDistinctSubMembership, evalDistinctSubMembership,
    elimEqMvPolynomial_2]
  simp

end ArithmeticProofFramework.FlatRealization.PreorderBlockTheory
