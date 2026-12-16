import P.FixedDegreeWittMethod.LocalValuationBounds.SizeSum
import P.AbcRelativeForms.PadicValuations.LogSize
import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatement

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.E.MonicCondition Arithmetic.V.UniformlyEncardCondition Loc Loc.AddSubgroupMonoEqZeroOfNegEqZeroOf Loc.SizedImpl Loc.EpFinsetProdTheory CharPElimination IntegerPointTransfer IntegerPointTransfer.MvPolynomialIsHomogeneousCondition_22 BlowupSubstitution NatDegreeXLeCoreTheory

section
variable {α : Type} [Primcodable α] {f g h : α → ℕ}

theorem computableGtLog (hf : Computable f) : Computable fun a => Nat.log 2 (f a) := by
  have pow : Primrec₂ fun (_ k : ℕ) => 2 ^ k :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp₂ (Primrec₂.const 2) Primrec₂.right
  refine ((Primrec.nat_findGreatest (p := fun n k => 2 ^ k ≤ n) Primrec.id
    (Primrec.nat_le.comp₂ pow Primrec₂.left)).to_comp.of_eq fun n => ?_).comp hf
  exact Nat.findGreatest_eq_iff.2 ⟨Nat.log_le_self 2 n, fun h => Nat.pow_log_le_self 2 fun e => h (by simp [e]),
    fun j hj _ => (Nat.lt_pow_of_log_lt one_lt_two hj).not_ge⟩

theorem computableGt_191 (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable fun a => natDegreeMvPolynomial (f a) (g a) (h a) := by
  have key : ∀ G c k : ℕ, Nat.rec (motive := fun _ => ℕ) c (fun _ IH => 2 * c + (G + 1) * IH) k = natDegreeMvPolynomial G c k := by
    intro G c k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => 2 * c + (G + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => 2 * g q.1 + (f q.1 + 1) * q.2.2 :=
    coeffIdentity (coeffMemW (computableGtC 2) (hg.comp Computable.fst))
      (coeffMemW (coeffIdentity (hf.comp Computable.fst) (computableGtC 1)) (Computable.snd.comp Computable.snd))
  exact (Computable.nat_rec (h := fun a p => 2 * g a + (f a + 1) * p.2) hh hg step.to₂).of_eq fun _ => key _ _ _

end

theorem computableInl : Computable (vIdentity_12 inlInProof_14) ∧ Computable₂ (factorialVIdentityVIdentity inlInProof_14) ∧ Computable arithmeticSubmoduleMatrix_25 ∧
    Computable sizeSum_8 ∧ Computable (logFactorial_4 sizeSum_4) := by
  have step : ∀ {F F' : ℕ → ℕ} {P : Prop}, (∀ g, F g = F' g) → Computable F' → (Computable F → P) → P :=
    fun e h k => k (h.of_eq fun g => (e g).symm)
  refine step (leMulSelf_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (leMulSelf.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (arithmeticSubmoduleMatrix_47.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum_9.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum_7.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum_2.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum_3.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum_6.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum_5.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizeSum.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (subringInProof_173.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (subringInProof_157.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (sizedInProof_11.eq_1 subringInProof_157) ?_ fun _ => ?_
  rotate_left
  refine step (sizedInProof_8.eq_1 subringInProof_157) ?_ fun _ => ?_
  rotate_left
  refine step (equivRefl_7.eq_1 arithmeticSubmoduleMatrix_30) ?_ fun _ => ?_
  rotate_left
  refine step (equivRefl_8.eq_1 arithmeticSubmoduleMatrix_30 sizeSum) ?_ fun _ => ?_
  rotate_left
  refine step (equivRefl_9.eq_1 arithmeticSubmoduleMatrix_30 (sizedInProof_11 subringInProof_157) (sizedInProof_8 subringInProof_157) sizeSum) ?_ fun _ => ?_
  rotate_left
  refine step (factorialInProof_75.eq_1 arithmeticSubmoduleMatrix_30 (sizedInProof_11 subringInProof_157) (sizedInProof_8 subringInProof_157) sizeSum) ?_ fun _ => ?_
  rotate_left
  refine step (vIdentity_26.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (vIdentity_22.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (vIdentity_12.eq_1 inlInProof_14) ?_ fun _ => ?_
  rotate_left
  refine step (succMaxLe.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (towerConstantsLamIdentity.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (arithmeticSubmoduleMatrix_25.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (factorialInProof_33.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (factorialInProof_116.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (coeCastHom.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (factorialInProof_117.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (factorialInProof_129.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (elimInProof_12.eq_1) ?_ fun _ => ?_
  rotate_left
  refine step (elimLog_2.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine step (powLeAdd.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine step (elimLogLog.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine step (logFactorial_4.eq_1 sizeSum_4) ?_ fun _ => ?_
  rotate_left
  refine ⟨?_, Computable₂.mk ?_, ?_, ?_, ?_⟩
  all_goals
    try delta factorialVIdentityVIdentity factorialVIdentity totalDegreeNatDegree arithmeticSubmoduleMatrix_24 factorialInProof_79 sizeMvPolynomial arithmeticSubmoduleMatrix_14 arithmeticSubmoduleMatrix_17 arithmeticSubmoduleMatrix_6 arithmeticSubmoduleMatrix_16 arithmeticSubmoduleMatrix_13
    try delta sizeSum_8 subringInProof_150 arithmeticSubmoduleMatrix_26 epInProof k2Impl arithmeticSubmoduleMatrix_22 HomSuccSubOneTheory.bound logPowBound_2 arithmeticSubmoduleMatrix_32
    repeat' first
      | with_reducible assumption
      | with_reducible exact depEqQ_2
      | with_reducible exact Computable.fst
      | with_reducible exact Computable.snd
      | with_reducible exact computableGtC _
      | with_reducible apply coeffIdentity
      | with_reducible apply coeffMemW
      | with_reducible apply computableGtPow
      | with_reducible apply computableGtFactorial_4
      | with_reducible apply computableGtLog
      | with_reducible apply computableGt_191
      | with_reducible apply computableGtPow_10 computableInProof_51
      | with_reducible refine Computable.comp (by with_reducible assumption) ?_
      | delta sizeSum_4 equivReflIooCarrier arithmeticSubmoduleMatrix_30 inlInProof_14

theorem denNeZero_3 {size : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hs : Computable size) (ht : Computable₂ finrankBound_3) :
    Computable₂ (finrankBoundSize size finrankBound_3) :=
  Computable₂.mk (coeffMemW (coeffIdentity (ht.comp (hs.comp Computable.fst) Computable.snd) (computableGtC 1)) (hs.comp Computable.fst))

theorem computableInProof_44 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : Computable (f ∘ g) := hf.comp hg

theorem computableGtSize_2 {B : ℕ → ℕ} {size : ℕ → ℕ → ℕ} (hB : Computable B) (hs : Computable₂ size) :
    Computable₂ fun g m => (B (size g m) + 1) * size g m := Computable₂.mk (coeffMemW (coeffIdentity (hB.comp hs) (computableGtC 1)) hs)

end Arithmetic.WittVectorMethod.ArithmeticCondition_3

namespace Arithmetic.WittVectorMethod
open ArithmeticCondition_3

def jumpBaseBound : ℕ → ℕ → ℕ := logSize_3 E.constantZero sizeSum_4 sizeSum_8

theorem abcStatementSharpInequalityAt_5 (d n : ℕ) : AbcStatement.SharpInequalityAt d (1 / (n + 1)) (jumpBaseBound d n) := abcStatementSharpInequalityAt_4 sizeSum_10 d n

theorem computableInProof_19 : Computable₂ jumpBaseBound := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := computableInl
  delta jumpBaseBound logSize_3 vIdentityInl logFactorialLog
  exact computableFinrankBound_2 (computableInProof_44 (computableInProof_44 (computableInProof_44 h₀ h₂) h₃) h₄)
    (denNeZero_3 h₄ (denNeZero_3 h₃ (denNeZero_3 h₂ (computableGtSize_2
      (E.PosMatrixSubData.arithmeticInProof_105.2 E.ConstantFamily.comparisonConstantDiagonal E.auxiliaryConstant E.ConstantFamily.ncardCard_2 E.PosMatrixSubData.arithmeticInProof_105.1) h₁))))

theorem abcStatement_5 : AbcStatement.ComputableSharpInequalityAtCondition := ⟨jumpBaseBound, computableInProof_19, abcStatementSharpInequalityAt_5⟩

end Arithmetic.WittVectorMethod
