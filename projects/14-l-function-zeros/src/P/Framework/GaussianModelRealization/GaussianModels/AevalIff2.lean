module

public import P.Framework.GaussianModelRealization.GaussianModels.EvalDistinctCondition

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I I' : Finset BinaryIndex} (w : MatrixTagMatrixData r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem tagInProof_8 : TagMatrixCondition_5 w.A.r w.B.r w.r := w.mul

theorem aevalIff_25 {u : w.A.C} (hu : PullAddSubmonoidCondition w.A u) (u' : w.B.C) :
    w.r.TagMatrixCondition (u, u') (w.A.pc PartitionPath.zero, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [leRfl_13 _, w.aevalIff_25 x b u' hx hs]

theorem aevalIff_28 (u : w.A.C) {u' : w.B.C} (hu : PullAddSubmonoidCondition w.B u') :
    w.r.TagMatrixCondition (u, u') (u, w.B.pc PartitionPath.zero) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [leRfl_13 _, w.aevalIff_28 x b u hx hs]

theorem extendCondAevalIff_2 {τ : w.A.R} (hτ : AevalIffCondition w.A τ) (τ' : w.B.R) :
    w.r.TagMatrixCondition_2 (τ, τ') (w.A.pr PartitionPath.zero, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [leRfl_15 _, w.extendCondAevalIff_2 x b τ' hx hs]

theorem extendCondAevalIff_3 (τ : w.A.R) {τ' : w.B.R} (hτ : AevalIffCondition w.B τ') :
    w.r.TagMatrixCondition_2 (τ, τ') (τ, w.B.pr PartitionPath.zero) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [leRfl_15 _, w.extendCondAevalIff_3 x b τ hx hs]

theorem subMembershipEqOne {I : Finset BinaryIndex} (F : InjectiveIdentityMatrixAgreeTagData r₀ I) :
    F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 fun _ => F.pc PartitionPath.zero)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using filterLeMul_2 F Unit

theorem aevalIffGt_4 :
    RankMatrixCondition w.A w.r (fun u => (u, w.B.pc PartitionPath.zero)) fun τ => (τ, w.B.pr PartitionPath.zero) := by
  refine ⟨w.matrixInProof_95, fun b a m => ?_, fun u hu => aevalIff_25 w hu _, fun τ hτ => extendCondAevalIff_2 w hτ _⟩
  have h := w.mul b a m (subMembership 0 fun _ : Unit => w.B.pr PartitionPath.zero)
    (subMembership 0 fun _ => w.B.pc PartitionPath.zero) (1 : Matrix Unit Unit ℚ)
  rw [subMembershipEqOne, mul_one] at h
  refine .trans ?_ ((PreorderMatrixColTagData.reindexImpl _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, subMembership]

theorem aevalIffGt :
    RankMatrixCondition w.B w.r (fun u => (w.A.pc PartitionPath.zero, u)) fun τ => (w.A.pr PartitionPath.zero, τ) := by
  refine ⟨w.matrixInProof_95, fun b a m => ?_, fun u hu => aevalIff_28 w _ hu, fun τ hτ => extendCondAevalIff_3 w _ hτ⟩
  have h := w.mul (subMembership 0 fun _ : Unit => w.A.pr PartitionPath.zero) (subMembership 0 fun _ => w.A.pc PartitionPath.zero)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [subMembershipEqOne, one_mul] at h
  refine .trans ?_ ((PreorderMatrixColTagData.reindexImpl _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, subMembership]

variable {w} {ρ : PreorderSubMonotoneTagData w.r}
  (W : AddMonoidAlgebraCondition ρ (w.A.pc PartitionPath.zero, w.B.pc PartitionPath.zero) (w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, PullAddSubmonoidCondition w.A (a i)) (ha' : ∀ i, PullAddSubmonoidCondition w.B (a' i)) (hb : ∀ k, AevalIffCondition w.A (b k))
  (hb' : ∀ k, AevalIffCondition w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem evalDistinctAevalIff : FiniteMassSubmoduleSystem.rank (M := W.N) ((detNeZero_2 q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)).rectProd
      (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k)) := by
  classical
  rw [singleIdentityIdentity_2, matrixIdentity_328, matrixIdentity_369, evalDistinctSubMembership_2 (fun i => aevalIff_25 w (ha i.1) (w.B.pc _))
    (fun k => extendCondAevalIff_3 w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (aevalIffGt_4 w).evalDistinctSubMembership W ha, (aevalIffGt w).subMembershipMatrix W hb',
    TagMatrixCondition_5.subMembership (tagInProof_8 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    TagMatrixCondition_5.subMembership (tagInProof_8 w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', filterLeMul_2 w.B]
  ring

include hb ha' in
theorem aevalIffSingleIdentity : FiniteMassSubmoduleSystem.rank (M := W.N) ((mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)).rectProd
      (detNeZero_2 q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i)) := by
  classical
  rw [singleIdentityIdentity_2, matrixIdentity_382, matrixIdentity_282, inf_comm, evalDistinctSubMembership_2
    (fun i => aevalIff_28 w (w.A.pc _) (ha' i.2)) (fun k => extendCondAevalIff_2 w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (aevalIffGt_4 w).subMembershipMatrix W hb,
    (aevalIffGt w).evalDistinctSubMembership W ha',
    TagMatrixCondition_5.subMembership (tagInProof_8 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    TagMatrixCondition_5.subMembership (tagInProof_8 w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', filterLeMul_2 w.A]
  ring

include ha ha' in
theorem evalDistinctAevalIff_2 : FiniteMassSubmoduleSystem.rank (M := W.N) ((detNeZero_2 q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)).rectProd
      (detNeZero_2 q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q fun i => evalDistinct W (a i, w.B.pc PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q' fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.TagMatrixCondition (a i.1, w.B.pc PartitionPath.zero) _ := fun i => aevalIff_25 w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.TagMatrixCondition (w.A.pc PartitionPath.zero, a' i.2) _ := fun i => aevalIff_28 w _ (ha' i.2)
  have hJImpl := evalDistinctSubMembership (a := elimInProof_63 (w.A.pc PartitionPath.zero) (w.B.pc PartitionPath.zero) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := FiniteMassSubmoduleSystem.rank_sup_add_rank_inf
    (detNeZero_2 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => evalDistinct W (a i.1, w.B.pc PartitionPath.zero))
    (detNeZero_2 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => evalDistinct W (w.A.pc PartitionPath.zero, a' i.2))
  rw [show (fun i => evalDistinct W (elimInProof_63 (w.A.pc PartitionPath.zero) (w.B.pc PartitionPath.zero) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => evalDistinct W (a i.1, w.B.pc PartitionPath.zero))
        (fun i : μ × ι' => evalDistinct W (w.A.pc PartitionPath.zero, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), matrixIdentity_68, subMembershipIdentity_15 w.matrixInProof_95 (tagInProof_8 w)
      (extendCondEqExp w.A ha q) (extendCondEqExp w.B ha' q') (filterLeMul_2 w.A μ) (filterLeMul_2 w.B μ')
      (fun i => aevalIff_25 w (ha i)) fun u j => aevalIff_28 w u (ha' j)] at hJImpl
  rw [evalDistinctSubMembership hA _ W, evalDistinctSubMembership hB _ W,
    TagMatrixCondition_5.subMembership (tagInProof_8 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    TagMatrixCondition_5.subMembership (tagInProof_8 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    filterLeMul_2 w.A, filterLeMul_2 w.B] at hm
  rw [singleIdentityIdentity_2, matrixIdentity_328, matrixIdentity_282, (aevalIffGt_4 w).evalDistinctSubMembership W ha, (aevalIffGt w).evalDistinctSubMembership W ha']
  linarith

include hb hb' in
theorem aevalIffSingleIdentity_2 : FiniteMassSubmoduleSystem.rank (M := W.N) ((mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)).rectProd
      (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k))) =
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (b k, w.B.pr PartitionPath.zero)) *
      FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p' fun k => cardEqLinearMap W (w.A.pr PartitionPath.zero, b' k)) := by
  classical
  have hJImpl : ∀ k, w.r.TagMatrixCondition_2 (elimInProof_63 (w.A.pr PartitionPath.zero) (w.B.pr PartitionPath.zero) b b' μ μ' k)
      (w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero) := by
    rintro (k | k); exacts [extendCondAevalIff_2 w (hb k.1) _, extendCondAevalIff_3 w _ (hb' k.2)]
  rw [singleIdentityIdentity_2, matrixIdentity_382, matrixIdentity_369, ← matrixIdentity_195, show Sum.elim _ _ =
      fun k => cardEqLinearMap W (elimInProof_63 (w.A.pr PartitionPath.zero) (w.B.pr PartitionPath.zero) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    subMembershipMatrix hJImpl, ← Matrix.one_kronecker_one,
    TagMatrixCondition_5.subMembership (tagInProof_8 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    subMembershipIdentity_11 w.matrixInProof_95 (tagInProof_8 w) (aevalIff_20 w.A hb p) (aevalIff_20 w.B hb' p') (filterLeMul_2 w.A μ)
      (filterLeMul_2 w.B μ') (fun k => extendCondAevalIff_2 w (hb k)) fun τ k => extendCondAevalIff_3 w τ (hb' k),
    (aevalIffGt_4 w).subMembershipMatrix W hb, (aevalIffGt w).subMembershipMatrix W hb', filterLeMul_2 w.A, filterLeMul_2 w.B]
  ring

theorem singleIdentityEqFinrank {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, EvalDistinctCondition (F := w.A) (fun u => (u, w.B.pc PartitionPath.zero))
      (fun τ => (τ, w.B.pr PartitionPath.zero)) W (U i))
    (hU' : ∀ i, EvalDistinctCondition (F := w.B) (fun u => (w.A.pc PartitionPath.zero, u))
      (fun τ => (w.A.pr PartitionPath.zero, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = detNeZero_2 q U) ∨ ∃ p, S = mvPolynomialIffEval p U)
    (hT : (∃ q, T = detNeZero_2 q U') ∨ ∃ p, T = mvPolynomialIffEval p U') :
    FiniteMassSubmoduleSystem.rank (M := W.N) (S.rectProd T) = FiniteMassSubmoduleSystem.rank S * FiniteMassSubmoduleSystem.rank T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := matrixEqEvalDistinct_3 hU q
    obtain ⟨a', q', ha', e'⟩ := matrixEqEvalDistinct_3 hU' q'
    rw [e, e', evalDistinctAevalIff_2 W ha ha']
  · obtain ⟨a, q, ha, e⟩ := matrixEqEvalDistinct_3 hU q
    obtain ⟨b', p', hb', e'⟩ := matrixIdentity_365 hU' p'
    rw [e, e', evalDistinctAevalIff W ha hb']
  · obtain ⟨b, p, hb, e⟩ := matrixIdentity_365 hU p
    obtain ⟨a', q', ha', e'⟩ := matrixEqEvalDistinct_3 hU' q'
    rw [e, e', aevalIffSingleIdentity W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := matrixIdentity_365 hU p
    obtain ⟨b', p', hb', e'⟩ := matrixIdentity_365 hU' p'
    rw [e, e', aevalIffSingleIdentity_2 W hb hb']

def tagInProof_4 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def IsCMCondition (I I' : Finset BinaryIndex) : Type := {p : PartitionPath BinaryIndex × PartitionPath BinaryIndex // TagCondition I p.1 ∧ TagCondition I' p.2}

def pullTag_2 (I I' : Finset BinaryIndex) (ρ₀ : PreorderSubMonotoneTagData r₀) :=
  ρ₀.pull (tagInProof_4 fun p : IsCMCondition I I' => p.1.1.add p.1.2)
    (tagInProof_4 fun p : IsCMCondition I I' => p.1.1.add p.1.2)

def pullTag (ρ : PreorderSubMonotoneTagData w.r) :=
  ρ.pull (tagInProof_4 fun p : IsCMCondition I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (tagInProof_4 fun p : IsCMCondition I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def IsCMCondition.aevalIff (I I' : Finset BinaryIndex) : IsCMCondition I I' :=
  ⟨(PartitionPath.zero, PartitionPath.zero), aevalIff_10 I, aevalIff_10 I'⟩

theorem integralIdentityIdentity_2 (ρ₀ : PreorderSubMonotoneTagData r₀) (ρ : PreorderSubMonotoneTagData w.r) :
    SrcSubMembershipConstSrcData (ρ := pullTag_2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩ ⟨IsCMCondition.aevalIff I I', 0⟩
      (ρ₀.U ⟨PartitionPath.zero, 0⟩ ⊔ ρ₀.K ⟨PartitionPath.zero, 0⟩) (ρ₀.K ⟨PartitionPath.zero, 0⟩)
      (ρ.U ⟨(w.A.pc PartitionPath.zero, w.B.pc PartitionPath.zero), 0⟩ ⊔
        ρ.K ⟨(w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero), 0⟩)
      (ρ.K ⟨(w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero), 0⟩) := by
  have e : PartitionPath.zero.add PartitionPath.zero = PartitionPath.zero := (aevalIffEqX _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : PreorderSubMonotoneTagData r₀} (m : AevalIffStepReadTagData ρ₀)

theorem readCondition_2 {x : PartitionPath BinaryIndex} (hx : x.IsNonnegativeFiltration) (γ : ℝ → IsCMCondition I I') (h₀ : γ 0 = IsCMCondition.aevalIff I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = aevalIffEvalIff x y) (b : ℝ) :
    ReadCondition (ρ := pullTag_2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.aevalEqRange ⟨(w.A.pr PartitionPath.zero, w.B.pr PartitionPath.zero), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (pullTag_2 I I' ρ₀).aevalEqRange ⟨IsCMCondition.aevalIff I I', 0⟩ γ 0 b = subInProof_75 ρ₀ x 0 b := by
    rw [subInProof_75, ← funext hγ, ← (aevalIffEqX PartitionPath.zero).1]; rfl
  rw [m.step x hx b, ← e]
  exact SrcSubMembershipConstSrcData.aevalEqRange (ρ := pullTag_2 I I' ρ₀) (ρ' := pullTag ρ) (by rw [h₀]; exact integralIdentityIdentity_2 ρ₀ ρ) b

theorem existsSubReadCondition_2 (h : MatrixMoveTagData r₀) {S : m.W.N.Sub μ} (hS : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I) μ S) :
    ∃ S' : W.N.Sub μ, ReadCondition (ρ := pullTag_2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, EvalDistinctCondition (F := w.A) (fun u => (u, w.B.pc PartitionPath.zero))
          (fun τ => (τ, w.B.pr PartitionPath.zero)) W (U k)) ∧
        ((∃ q, S' = detNeZero_2 q U) ∨ ∃ p, S' = mvPolynomialIffEval p U) := by
  refine (integralIdentityIdentity_2 ρ₀ ρ).logEqExp (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, readCondition_2 W m hx (fun y => ⟨(aevalIffEvalIff x y, PartitionPath.zero),
    TagCondition.aevalIffEvalIff ⟨hx, hI⟩ y, aevalIff_10 I'⟩) (Subtype.ext (by simp
    [IsCMCondition.aevalIff, aevalIffEvalIff])) (fun y => (aevalIffEqX _).1) b,
    (aevalIffGt_4 w).readGt_3 W h ⟨hx, hI⟩ b⟩

theorem existsSubReadCondition (h : MatrixMoveTagData r₀) {T : m.W.N.Sub μ} (hT : SubSumMatrixCases (stepSubspacesOn PartitionPath.IsNonnegativeFiltration m.F I') μ T) :
    ∃ T' : W.N.Sub μ, ReadCondition (ρ := pullTag_2 I I' ρ₀) (ρ' := pullTag ρ) ⟨IsCMCondition.aevalIff I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, EvalDistinctCondition (F := w.B) (fun u => (w.A.pc PartitionPath.zero, u))
          (fun τ => (w.A.pr PartitionPath.zero, τ)) W (U k)) ∧
        ((∃ q, T' = detNeZero_2 q U) ∨ ∃ p, T' = mvPolynomialIffEval p U) := by
  refine (integralIdentityIdentity_2 ρ₀ ρ).logEqExp (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, readCondition_2 W m hx (fun y => ⟨(PartitionPath.zero, aevalIffEvalIff x y), aevalIff_10 I,
    TagCondition.aevalIffEvalIff ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [IsCMCondition.aevalIff, aevalIffEvalIff])) (fun y => (aevalIffEqX _).2) b,
    (aevalIffGt w).readGt_3 W h ⟨hx, hI⟩ b⟩

end ArithmeticProofFramework.FlatRealization.TagReadTheory
