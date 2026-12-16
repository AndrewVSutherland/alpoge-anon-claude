module
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.IdealInclusion
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.MvPolynomial

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.WordSumSumSumCommTheory
open ArithmeticGaussianGeometry

variable {A : ArithmeticGaussianGeometry} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem logUnivIdentity_3 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : logRowSupportCost (q • g) = logRowSupportCost g := by
  simp only [logRowSupportCost, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem logUnivIdentity (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : logRowSupportCost (g.submatrix f id) = logRowSupportCost g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem matrixEqAdd_9 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    logRowSupportCost (Matrix.fromRows g g') = logRowSupportCost g + logRowSupportCost g' := by
  simp only [logRowSupportCost, Fintype.sum_sum_type]
  rfl

private theorem filterIdentity_52 {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem filterIdentity_51 {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem logUnivIdentity_5 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    logRowSupportCost (Matrix.fromBlocks g 0 0 g') = logRowSupportCost g + logRowSupportCost g' := by
  simp only [logRowSupportCost, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (filterIdentity_52 (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (filterIdentity_51 (fun i => by simp) (fun i => by exact Iff.rfl))

theorem logUnivEqCard [DecidableEq ι] : logRowSupportCost (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [logRowSupportCost, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem injectiveMatrix_23 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem injectiveSubmatrix {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

structure MatrixDetNumberFieldCondition (A : ArithmeticGaussianGeometry) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [hIntegrableOnGtRel_2 : Fintype κ₁]
  [hIntegrableOnGtRel : Fintype κ₂]
  S : A.M.Sub ι
  word : A.IsStepGenerated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] MatrixDetNumberFieldCondition.fin MatrixDetNumberFieldCondition.hIntegrableOnGtRel_2 MatrixDetNumberFieldCondition.hIntegrableOnGtRel

namespace MatrixDetNumberFieldCondition
variable (p p' : MatrixDetNumberFieldCondition A)

theorem evalDistinct_17 : A.IsStepGenerated (rationalImage p.g p.S) := subInProof_16 _ p.word
def valuationSubringInProof_27 : subsemiringDep A := idealInclusion p.S p.word
def subsemiringDep_23 : subsemiringDep A :=
  idealInclusion (firstProjection (rationalImage p.g p.S)) (subInProof_16 _ p.evalDistinct_17) + idealInclusion (flat (rationalImage p.g p.S)) (comapSubmoduleSub _ p.evalDistinct_17)
def val : ℝ := A.globalImageDefect p.g p.S + A.globalImageDefect (projLeftMatrix p.κ₁ p.κ₂) (rationalImage p.g p.S) - FiniteMassSubmoduleSystem.rank p.S * Real.log p.R - logRowSupportCost p.g

def evalIff (q : ℕ) (hq : 1 ≤ q) : MatrixDetNumberFieldCondition A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem subsemiringDepEqIdealInclusion {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : rationalImage p.g p.S = X) (h : A.IsStepGenerated X) :
    p.subsemiringDep_23 = idealInclusion (firstProjection X) (subInProof_16 _ h) + idealInclusion (flat X) (comapSubmoduleSub _ h) := by
  subst e; rfl

theorem evalIffEqSubsemiringDep (q : ℕ) (hq : 1 ≤ q) : (p.evalIff q hq).subsemiringDep_23 = p.subsemiringDep_23 :=
  ((p.evalIff q hq).subsemiringDepEqIdealInclusion (evalDistinctIdentity_8 (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.evalDistinct_17).trans rfl

theorem evalIffIdentity_15 (q : ℕ) (hq : 1 ≤ q) : (p.evalIff q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.globalImageDefect ((q : ℤ) • p.g) p.S + A.globalImageDefect (projLeftMatrix p.κ₁ p.κ₂) (rationalImage ((q : ℤ) • p.g) p.S) -
      FiniteMassSubmoduleSystem.rank p.S * Real.log ((q * p.R : ℕ) : ℝ) - logRowSupportCost ((q : ℤ) • p.g) = p.val
  rw [evalDistinctIdentity_3 hq p.inj p.word, evalDistinctIdentity_8 (show (q : ℤ) ≠ 0 by omega), logUnivIdentity_3 (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev mvPolynomialIffEval : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem injectiveMatrix_10 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPolynomialIffEval p').symm id).mulVec := by
  intro x y h
  have h₁ := injectiveSubmatrix (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.mvPolynomialIffEval p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : MatrixDetNumberFieldCondition A where
  S := directSumSubspace p.S p'.S
  word := submoduleSystemDirectSumSubmodules p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPolynomialIffEval p').symm id
  inj := p.injectiveMatrix_10 p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.mvPolynomialIffEval p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem evalDistinctIdentity_17 (h : p'.R = p.R) :
    rationalImage (p.add p' h).g (p.add p' h).S = reindexSubspace (p.mvPolynomialIffEval p') (directSumSubspace (rationalImage p.g p.S) (rationalImage p'.g p'.S)) := by
  show rationalImage ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPolynomialIffEval p').symm id) (directSumSubspace p.S p'.S) = _
  rw [evalDistinctIdentity_7, evalDistinctIdentity_5]

theorem subsemiringDepIdentity (h : p'.R = p.R) : (p.add p' h).subsemiringDep_23 = p.subsemiringDep_23 + p'.subsemiringDep_23 := by
  have e₁ : firstProjection (rationalImage (p.add p' h).g (p.add p' h).S) = directSumSubspace (firstProjection (rationalImage p.g p.S)) (firstProjection (rationalImage p'.g p'.S)) :=
    (congrArg firstProjection (p.evalDistinctIdentity_17 p' h)).trans (elimIdentity_30 _ _)
  have e₂ : flat (rationalImage (p.add p' h).g (p.add p' h).S) = directSumSubspace (flat (rationalImage p.g p.S)) (flat (rationalImage p'.g p'.S)) :=
    (congrArg flat (p.evalDistinctIdentity_17 p' h)).trans (flatIdentity_7 _ _)
  calc (p.add p' h).subsemiringDep_23
      = idealInclusion (directSumSubspace (firstProjection (rationalImage p.g p.S)) (firstProjection (rationalImage p'.g p'.S)))
          (submoduleSystemDirectSumSubmodules (subInProof_16 _ p.evalDistinct_17) (subInProof_16 _ p'.evalDistinct_17)) +
        idealInclusion (directSumSubspace (flat (rationalImage p.g p.S)) (flat (rationalImage p'.g p'.S)))
          (submoduleSystemDirectSumSubmodules (comapSubmoduleSub _ p.evalDistinct_17) (comapSubmoduleSub _ p'.evalDistinct_17)) :=
        congrArg₂ (· + ·) (clsIdentity e₁ _ _) (clsIdentity e₂ _ _)
    _ = p.subsemiringDep_23 + p'.subsemiringDep_23 := by
        rw [idealInclusionIdentity_13 (subInProof_16 _ p.evalDistinct_17) (subInProof_16 _ p'.evalDistinct_17),
          idealInclusionIdentity_13 (comapSubmoduleSub _ p.evalDistinct_17) (comapSubmoduleSub _ p'.evalDistinct_17)]
        exact add_add_add_comm _ _ _ _

theorem matrixIdentity_541 : projLeftMatrix (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (projLeftMatrix p.κ₁ p.κ₂) 0 0 (projLeftMatrix p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.mvPolynomialIffEval p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [projLeftMatrix, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem addNePadicValRat (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.globalImageDefect (p.add p' h).g (p.add p' h).S = A.globalImageDefect p.g p.S + A.globalImageDefect p'.g p'.S := by
    have e := submatrixIdentity_10 (Equiv.refl _) (p.mvPolynomialIffEval p') (Matrix.fromBlocks p.g 0 0 p'.g) (directSumSubspace p.S p'.S)
    rw [equivEqS, matrixEqAdd_11 _ _ p.word p'.word] at e
    exact e
  have t₂ : A.globalImageDefect (projLeftMatrix (p.add p' h).κ₁ (p.add p' h).κ₂) (rationalImage (p.add p' h).g (p.add p' h).S) =
      A.globalImageDefect (projLeftMatrix p.κ₁ p.κ₂) (rationalImage p.g p.S) + A.globalImageDefect (projLeftMatrix p'.κ₁ p'.κ₂) (rationalImage p'.g p'.S) := by
    have e := submatrixIdentity_10 (p.mvPolynomialIffEval p') (Equiv.refl _)
      (Matrix.fromBlocks (projLeftMatrix p.κ₁ p.κ₂) 0 0 (projLeftMatrix p'.κ₁ p'.κ₂)) (directSumSubspace (rationalImage p.g p.S) (rationalImage p'.g p'.S))
    rw [matrixEqAdd_11 _ _ p.evalDistinct_17 p'.evalDistinct_17, ← matrixIdentity_541, ← evalDistinctIdentity_17 p p' h] at e
    exact e
  have l : FiniteMassSubmoduleSystem.rank (p.add p' h).S = FiniteMassSubmoduleSystem.rank p.S + FiniteMassSubmoduleSystem.rank p'.S := FiniteMassSubmoduleSystem.rank_directSum p.S p'.S
  have m : logRowSupportCost (p.add p' h).g = logRowSupportCost p.g + logRowSupportCost p'.g :=
    (logUnivIdentity _ (p.mvPolynomialIffEval p').symm).trans (logUnivIdentity_5 _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end MatrixDetNumberFieldCondition

def submoduleInProof_28 (a b : subsemiringDep A) (v : ℝ) : Prop := ∃ p : MatrixDetNumberFieldCondition A, p.valuationSubringInProof_27 = a ∧ p.subsemiringDep_23 = b ∧ v ≤ p.val

theorem submoduleInProof_28.mono {a b : subsemiringDep A} {v v' : ℝ} (h : submoduleInProof_28 a b v) (hvImpl : v' ≤ v) : submoduleInProof_28 a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, hvImpl.trans h₃⟩

theorem submoduleInProof_28.add {a b a' b' : subsemiringDep A} {v v' : ℝ} (h : submoduleInProof_28 a b v) (h' : submoduleInProof_28 a' b' v') : submoduleInProof_28 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, hvImpl⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.evalIff p.R p.one_le).R = (p.evalIff p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.evalIff p'.R p'.one_le).add (p'.evalIff p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact idealInclusionIdentity_13 p.word p'.word _
  · rw [MatrixDetNumberFieldCondition.subsemiringDepIdentity, MatrixDetNumberFieldCondition.evalIffEqSubsemiringDep, MatrixDetNumberFieldCondition.evalIffEqSubsemiringDep]
  · rw [MatrixDetNumberFieldCondition.addNePadicValRat, MatrixDetNumberFieldCondition.evalIffIdentity_15, MatrixDetNumberFieldCondition.evalIffIdentity_15]
    linarith

private theorem logIdentity_69 (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem submoduleInProof_28.evalDistinct {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.IsStepGenerated S) :
    submoduleInProof_28 (idealInclusion S h) (idealInclusion (ArithmeticGaussianGeometry.rationalImage g S) (subInProof_16 _ h)) (A.globalImageDefect g S - FiniteMassSubmoduleSystem.rank S * Real.log (maxEntryNatAbs g) - logRowSupportCost g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : MatrixDetNumberFieldCondition A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := injectiveSubmatrix hg f
      R := max 1 (maxEntryNatAbs g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : ArithmeticGaussianGeometry.rationalImage p.g p.S = reindexSubspace f.symm (ArithmeticGaussianGeometry.rationalImage g S) := evalDistinctIdentity_7 g f.symm S
  have e₁ : firstProjection (ArithmeticGaussianGeometry.rationalImage p.g p.S) = ArithmeticGaussianGeometry.rationalImage g S := by
    rw [hI]
    refine sIdentity_6 fun y => ?_
    rw [castRingHomIffElim]
    constructor
    · rintro ⟨z, hz⟩
      exact (iffSub.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, iffSub.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show idealInclusion (firstProjection (ArithmeticGaussianGeometry.rationalImage p.g p.S)) _ + idealInclusion (flat (ArithmeticGaussianGeometry.rationalImage p.g p.S)) _ = _
    rw [idealInclusionEqZero (comapSubmoduleSub _ p.evalDistinct_17), add_zero, clsIdentity e₁ _ (subInProof_16 _ h)]
  · have t : A.globalImageDefect p.g p.S = A.globalImageDefect g S := by
      have e := submatrixIdentity_10 (Equiv.refl ι) f.symm g S
      rw [equivEqS] at e
      exact e
    have hn : 0 ≤ A.globalImageDefect (projLeftMatrix κ Empty) (ArithmeticGaussianGeometry.rationalImage p.g p.S) := valueNonneg_29 _ p.evalDistinct_17
    show _ ≤ A.globalImageDefect p.g p.S + A.globalImageDefect (projLeftMatrix κ Empty) (ArithmeticGaussianGeometry.rationalImage p.g p.S) - FiniteMassSubmoduleSystem.rank S * Real.log ((max 1 (maxEntryNatAbs g) : ℕ) : ℝ) -
      logRowSupportCost (g.submatrix f id)
    rw [t, logIdentity_69, logUnivIdentity]
    linarith

theorem submoduleInProof_28.aevalEqRange {S : A.M.Sub (ι ⊕ κ)} (h : A.IsStepGenerated S) :
    submoduleInProof_28 (idealInclusion S h) (idealInclusion (flat S) (comapSubmoduleSub _ h) + idealInclusion (firstProjection S) (subInProof_16 _ h))
      (A.globalImageDefect (projLeftMatrix ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : MatrixDetNumberFieldCondition A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := injectiveMatrix_23
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : ArithmeticGaussianGeometry.rationalImage p.g p.S = S := evalDistinctEqS S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.subsemiringDepEqIdealInclusion e h]
    exact add_comm _ _
  · have t := valueNonneg_29 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.globalImageDefect (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.globalImageDefect (projLeftMatrix ι κ) (ArithmeticGaussianGeometry.rationalImage p.g p.S) -
      FiniteMassSubmoduleSystem.rank S * Real.log ((1 : ℕ) : ℝ) - logRowSupportCost (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, logUnivEqCard, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem submoduleInProof_28.reflImpl (c : subsemiringDep A) : ∃ w, submoduleInProof_28 c c w := by
  classical
  induction c using subsemiringDep.adjoinEqTop with
  | h ι S h =>
    have o := submoduleInProof_28.evalDistinct (injectiveMatrix_23 (ι := ι)) h
    rw [clsIdentity (evalDistinctEqS S) _ h] at o
    exact ⟨_, o⟩

theorem submoduleInProof_28.aevalIff : submoduleInProof_28 (0 : subsemiringDep A) 0 0 := by
  have o := submoduleInProof_28.evalDistinct (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (subInProof_21 (A := A))
  rw [idealInclusionEqZero (subInProof_16 _ subInProof_21)] at o
  refine o.mono ?_
  have t := valueNonneg_29 (0 : Matrix Empty Empty ℤ) (subInProof_21 (A := A))
  simp only [maxEntryNatAbs, logRowSupportCost, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem submoduleInProof_28.valuationLeSize {a b : subsemiringDep A} {v : ℝ} (h : submoduleInProof_28 a b v) (n : ℕ) : submoduleInProof_28 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (submoduleInProof_28.aevalIff : submoduleInProof_28 (0 : subsemiringDep A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end ArithmeticProofFramework.WordSumSumSumCommTheory
