module

public import P.Framework.GaussianModelRealization.GaussianModels.ComapSubmodule
public import P.Framework.GaussianModelRealization.GaussianModels.TagLeSupOfLeLeft
public import P.Framework.GaussianModelRealization.GaussianModels.GramRead

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagReadTheory
open SubmoduleSystem.Sub

variable {r₀ : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} (F : InjectiveIdentityMatrixAgreeTagData r₀ I)
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def PullAddSubmonoidCondition (u : F.C) : Prop := u = F.pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ u = F.injectiveIdentity x b
def AevalIffCondition (τ : F.R) : Prop := τ = F.pr PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ τ = F.sτ x b

theorem filterLeMul_2 (μ : Type) [Fintype μ] [DecidableEq μ] :
    (F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 fun _ => F.pc PartitionPath.zero)
      (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ := by
  have h := F.extendCondEqExp (ι := Empty) (ρ := μ) Empty.elim 0 0 le_rfl fun i => i.elim
  rwa [← PreorderMatrixColTagData.reindexImpl _ _ _ _ (Equiv.emptySum Empty μ).symm (Equiv.refl _), Real.exp_zero,
    sub_self, zero_mul, zero_add] at h

theorem extendCondEqExp [DecidableEq μ] {a : ι → F.C} (ha : ∀ i, PullAddSubmonoidCondition F (a i)) (v : Matrix μ ι ℚ) :
    ElimMatrixCondition_3 F.r (F.pc PartitionPath.zero) (F.pr PartitionPath.zero) a v :=
  fun c hc => F.extendCondEqExp a v c hc ha

theorem aevalIff_20 [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, AevalIffCondition F (b k)) (v : Matrix κ μ ℚ) :
    ElimMatrixCondition_2 F.r (F.pc PartitionPath.zero) (F.pr PartitionPath.zero) b v :=
  fun c hc => F.aevalIff_20 b v c hc hb

structure RankMatrixCondition {C R : Type} (r : CardMonoCondition C R) (traceEqZero : F.C → C) (fr : F.R → R) : Prop where
  matrixInProof_95 : r.LocSubmoduleCondition_2
  powIdentity_26 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag F.R) (a : ι → Tag F.C)
    (m : Matrix κ ι ℚ), r.N (Tag.map fr ∘ b) (Tag.map traceEqZero ∘ a) m = F.r.N b a m
  inrExtendCond_3 : ∀ u, PullAddSubmonoidCondition F u → r.TagMatrixCondition (traceEqZero u) (traceEqZero (F.pc PartitionPath.zero))
  inrExtendCond : ∀ τ, AevalIffCondition F τ → r.TagMatrixCondition_2 (fr τ) (fr (F.pr PartitionPath.zero))

variable {F} {C R : Type} {r : CardMonoCondition C R} {traceEqZero : F.C → C} {fr : F.R → R} {ρ : PreorderSubMonotoneTagData r}

def EvalDistinctCondition (traceEqZero : F.C → C) (fr : F.R → R) {c₀ : C} {t₀ : R} (W : AddMonoidAlgebraCondition ρ c₀ t₀)
    (U : W.N.Sub Unit) : Prop :=
  U = ⊥ ∨ U = ⊤ ∨ ∃ u τ, PullAddSubmonoidCondition F u ∧ AevalIffCondition F τ ∧ U = evalDistinct W (traceEqZero u) ∧ U = cardEqLinearMap W (fr τ)

theorem unfoldEqInProof_3 (b : ℝ) : gaussianRealReal_2 0 b = 0 ∨ gaussianRealReal_2 0 b = 1 := by
  unfold gaussianRealReal_2
  rcases le_or_gt b 0 with h | h
  · simp [h]
  · simp [h.not_ge]

namespace RankMatrixCondition
variable (E : RankMatrixCondition F r traceEqZero fr) (W : AddMonoidAlgebraCondition ρ (traceEqZero (F.pc PartitionPath.zero)) (fr (F.pr PartitionPath.zero)))
include E

theorem ackMembershipEqExp (b : Tag F.R) (a : Tag F.C) : r.ackMembership (b.map fr) (a.map traceEqZero) = F.r.ackMembership b a :=
  congrArg _ (E.powIdentity_26 (fun _ : Unit => b) (fun _ : Unit => a) 1)

theorem evalDistinctSubMembership {a : ι → F.C} (ha : ∀ i, PullAddSubmonoidCondition F (a i)) (q : Matrix μ ι ℚ) :
    FiniteMassSubmoduleSystem.rank (M := W.N) (detNeZero_2 q fun i => evalDistinct W (traceEqZero (a i))) =
      F.r.N (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 a) q := by
  rw [TagReadTheory.evalDistinctSubMembership (W := W) (fun i => E.inrExtendCond_3 _ (ha i)) q]
  exact congrArg _ (E.powIdentity_26 (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 a) q)

theorem subMembershipMatrix [DecidableEq μ] {b : κ → F.R} (hb : ∀ k, AevalIffCondition F (b k)) (p : Matrix κ μ ℚ) :
    FiniteMassSubmoduleSystem.rank (M := W.N) (mvPolynomialIffEval p fun k => cardEqLinearMap W (fr (b k))) =
      Fintype.card μ - F.r.N (subMembership 0 b) (subMembership 0 fun _ => F.pc PartitionPath.zero) p := by
  rw [TagReadTheory.subMembershipMatrix (W := W) (fun k => E.inrExtendCond _ (hb k)) p, ← filterLeMul_2 F μ]
  exact congrArg₂ (fun s t : ℝ≥0 => (s : ℝ) - t)
    (E.powIdentity_26 (subMembership 0 fun _ => F.pr PartitionPath.zero) (subMembership 0 fun _ => F.pc PartitionPath.zero) 1)
    (E.powIdentity_26 (subMembership 0 b) (subMembership 0 fun _ => F.pc PartitionPath.zero) p)

theorem subEqCard : FiniteMassSubmoduleSystem.rank (⊤ : W.N.Sub Unit) = 1 := by
  have h := E.subMembershipMatrix W (b := Empty.elim) (fun k => k.elim) (0 : Matrix Empty Unit ℚ)
  simpa [mvPolynomialIffEval, F.r.zero] using h

theorem arithmeticActionAevalIdentity (h : MatrixMoveTagData r₀) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition r (fun (_ : Bool) y => traceEqZero (F.pc (aevalIffEvalIff x y))) (fun _ y => fr (F.pr (aevalIffEvalIff x y)))
      fun _ _ => PartitionPath.entropyProfilePairing I x x := by
  obtain ⟨q, ξ, r', hF, hG, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix
  refine ⟨q, ξ, r', hF, hG, fun b a m => ?_⟩
  rw [← hN]
  exact (E.powIdentity_26 _ _ m).trans (F.agree (fun k => ⟨aevalIffEvalIff x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aevalIffEvalIff x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.aevalIffEvalIff _) fun _ => hx.aevalIffEvalIff _)

theorem readGt_3 (h : MatrixMoveTagData r₀) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) :
    EvalDistinctCondition traceEqZero fr W (W.read Unit
      (ρ.aevalEqRange ⟨fr (F.pr PartitionPath.zero), 0⟩ (fun y => traceEqZero (F.pc (aevalIffEvalIff x y))) 0 b)) := by
  have hI := E.arithmeticActionAevalIdentity h hx
  have hc : ∀ _ : Bool, traceEqZero (F.pc (aevalIffEvalIff x 0)) = traceEqZero (F.pc PartitionPath.zero) := fun _ => by simp [aevalIffEvalIff]
  have hr : ∀ _ : Bool, fr (F.pr (aevalIffEvalIff x 0)) = fr (F.pr PartitionPath.zero) := fun _ => by simp [aevalIffEvalIff]
  rcases (Real.sqrt_nonneg (PartitionPath.entropyProfilePairing I x x)).eq_or_lt with hσ | hσ
  · obtain ⟨h1, h2⟩ := leSupRightLeRflLe ρ ⟨fr (F.pr PartitionPath.zero), 0⟩ (fun y => traceEqZero (F.pc (aevalIffEvalIff x y))) 0 b
    have hl := readEqRel_3 W le_sup_right (S := ρ.aevalEqRange _ _ 0 b) (by rwa [SubmoduleSystem.Sub.nIdentity])
      (by simpa [aevalIffEvalIff, SubmoduleSystem.Sub.nIdentity] using h2)
    rw [SubmoduleSystem.Sub.nIdentity, hI.relEqENNReal_8 hc hr ρ true, ← hσ, Real.exp_zero, one_mul] at hl
    rcases unfoldEqInProof_3 b with ht | ht <;> rw [ht, ENNReal.toReal_ofReal (by norm_num)] at hl
    · exact Or.inl (FiniteMassSubmoduleSystem.aEqB_4 bot_le (by rw [hl, FiniteMassSubmoduleSystem.rank_bot])).symm
    · exact Or.inr (Or.inl (FiniteMassSubmoduleSystem.aEqB_4 le_top (by rw [hl, E.subEqCard W])))
  have hs : 0 < valuationBound_22 I x := hσ
  have hG := Real.sqrt_pos.mp hσ
  have hscImpl := F.source x b hx hs
  have eqnCutSubIff := F.target x b hx hs
  refine .inr (.inr ⟨_, _, .inr ⟨x, b, hx, hs, rfl⟩, .inr ⟨x, b, hx, hs, rfl⟩, ?_, ?_⟩)
  · rw [← hI.supLeBelowEq hc hr ρ E.matrixInProof_95 true hG ⟨E.inrExtendCond_3 _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.ackMembershipEqExp _ _).trans_le (hscImpl.kill y hy), hscImpl.mass.trans_eq (E.ackMembershipEqExp _ _).symm⟩ 0]
    rfl
  · rw [← hI.aboveBelowEq hc hr ρ E.matrixInProof_95 true hG ⟨E.inrExtendCond _ (.inr ⟨x, b, hx, hs, rfl⟩),
      fun y hy => (E.ackMembershipEqExp _ _).trans_le (eqnCutSubIff.kill y hy), eqnCutSubIff.mass.trans_eq (E.ackMembershipEqExp _ _).symm⟩ 0]
    rfl
end RankMatrixCondition

variable {W : AddMonoidAlgebraCondition ρ (traceEqZero (F.pc PartitionPath.zero)) (fr (F.pr PartitionPath.zero))}

theorem matrixEqEvalDistinct_3 {U : ι → W.N.Sub Unit} (hU : ∀ i, EvalDistinctCondition traceEqZero fr W (U i)) (q : Matrix μ ι ℚ) :
    ∃ (a : ι → F.C) (q' : Matrix μ ι ℚ), (∀ i, PullAddSubmonoidCondition F (a i)) ∧
      detNeZero_2 q U = detNeZero_2 q' fun i => evalDistinct W (traceEqZero (a i)) := by
  have : ∀ i, ∃ u v, PullAddSubmonoidCondition F u ∧ columnImage (fun m => q m i) (U i) = columnImage v (evalDistinct W (traceEqZero u)) := fun i => by
    rcases hU i with h | h | ⟨u, -, hu, -, h, -⟩
    · exact ⟨_, 0, .inl rfl, by rw [h, columnImage, SubmoduleSystem.Sub.subEqBot_2]; exact (SubmoduleSystem.Sub.matrixEqBot _).symm⟩
    · exact ⟨_, _, .inl rfl, by rw [h, evalDistinctEqTop]⟩
    · exact ⟨u, _, hu, by rw [h]⟩
  choose a v ha hvImpl using this
  exact ⟨a, Matrix.of fun m i => v i m, ha, Finset.sup_congr rfl fun i _ => hvImpl i⟩

theorem matrixIdentity_365 {K : κ → W.N.Sub Unit} (hK : ∀ k, EvalDistinctCondition traceEqZero fr W (K k)) (p : Matrix κ μ ℚ) :
    ∃ (b : κ → F.R) (p' : Matrix κ μ ℚ), (∀ k, AevalIffCondition F (b k)) ∧
      mvPolynomialIffEval p K = mvPolynomialIffEval p' fun k => cardEqLinearMap W (fr (b k)) := by
  have : ∀ k, ∃ (τ : F.R) (v : μ → ℚ), AevalIffCondition F τ ∧
      comap (fun _ m => p k m) (K k) = comap (fun _ m => v m) (cardEqLinearMap W (fr τ)) := fun k => by
    rcases hK k with h | h | ⟨-, τ, -, hτ, -, h⟩
    · exact ⟨_, _, .inl rfl, by rw [h, botIdentity_18]⟩
    · exact ⟨_, 0, .inl rfl, by rw [h]; exact (SubmoduleSystem.Sub.subEqTop_2 _).trans (SubmoduleSystem.Sub.comapSubmoduleEqTop _).symm⟩
    · exact ⟨τ, _, hτ, by rw [h]⟩
  choose b v hb hvImpl using this
  exact ⟨b, Matrix.of fun k m => v k m, hb, Finset.inf_congr rfl fun k _ => hvImpl k⟩

end ArithmeticProofFramework.FlatRealization.TagReadTheory
