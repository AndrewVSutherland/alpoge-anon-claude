module
public import P.AbcRelativeForms.PadicValuations.FinrankBoundTower
public import P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc

@[expose] public section

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.NumberFieldSide Arithmetic.WittVectorMethod.NumberFieldSide.FuncCoordsTheory

section Calculus
variable {α : Type} [Primcodable α]

theorem depEqQ_2 : Computable fun a : ℕ => a := Computable.id

theorem computableGtFactorial_4 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) k = k.factorial := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (fun x => (k + 1) * x) ih
  have step : Computable fun q : α × ℕ × ℕ => (q.2.1 + 1) * q.2.2 :=
    coeffMemW (coeffIdentity (Computable.fst.comp Computable.snd) (computableGtC 1)) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec (h := fun _ p => (p.1 + 1) * p.2) hf (computableGtC 1) step.to₂).of_eq fun _ => key _

theorem computableGtPow_10 {G : ℕ → ℕ} {m n : α → ℕ} (hG : Computable G) (hm : Computable m) (hn : Computable n) :
    Computable fun a => G^[m a] (n a) := by
  have key : ∀ k a : ℕ, Nat.rec (motive := fun _ => ℕ) a (fun _ IH => G IH) k = G^[k] a := by
    intro k a
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G k a).symm
  exact (Computable.nat_rec (h := fun _ p => G p.2) hm hn
    (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ => key _ _

theorem computableGtRange_15 {f : ℕ → ℕ} (hf : Computable f) : Computable fun b => ∑ i ∈ Finset.range (b + 1), f i := by
  have key : ∀ k : ℕ, Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + f y) k = ∑ i ∈ Finset.range k, f i := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg (fun x => x + f k) ih).trans (Finset.sum_range_succ f k).symm
  have step : Computable fun q : ℕ × ℕ × ℕ => q.2.2 + f q.2.1 :=
    coeffIdentity (Computable.snd.comp Computable.snd) (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec (h := fun _ p => p.2 + f p.1) (coeffIdentity depEqQ_2 (computableGtC 1)) (computableGtC 0) step.to₂).of_eq
    fun b => key (b + 1)

end Calculus

theorem computableFinrankBound_3 {G : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hG : Computable G) (ht : Computable₂ finrankBound_3) :
    Computable₂ (finrankBound_11 G finrankBound_3) := by
  have key : ∀ s b j : ℕ, j ≤ s → Nat.rec (motive := fun _ => ℕ) (G (G^[4 * s] b))
      (fun y IH => finrankBound_3 (G (G^[4 * (s - (y + 1))] b)) (2 * IH) + 4 * IH + 2 * G (G (G^[4 * (s - (y + 1))] b))) j =
      finrankBound_11 G finrankBound_3 j (G^[4 * (s - j)] b) := by
    intro s b j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro h
      have e : 4 + 4 * (s - (j + 1)) = 4 * (s - j) := by omega
      have e' : G^[4] (G^[4 * (s - (j + 1))] b) = G^[4 * (s - j)] b := by rw [← Function.iterate_add_apply, e]
      rw [finrankBound_11, e']
      exact congrArg (fun x => finrankBound_3 (G (G^[4 * (s - (j + 1))] b)) (2 * x) + 4 * x +
        2 * G (G (G^[4 * (s - (j + 1))] b))) (ih (by omega))
  have hs : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 := Computable.fst.comp Computable.fst
  have hb : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.2 := Computable.snd.comp Computable.fst
  have hy : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 := Computable.fst.comp Computable.snd
  have hq : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.2 := Computable.snd.comp Computable.snd
  have hsub : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 - (q.2.1 + 1) :=
    Primrec.nat_sub.to_comp.comp hs (coeffIdentity hy (computableGtC 1))
  have hβ : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2) :=
    hG.comp (computableGtPow_10 hG (coeffMemW (computableGtC 4) hsub) hb)
  have step : Computable fun q : (ℕ × ℕ) × ℕ × ℕ => finrankBound_3 (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) (2 * q.2.2) +
      4 * q.2.2 + 2 * G (G (G^[4 * (q.1.1 - (q.2.1 + 1))] q.1.2)) :=
    coeffIdentity (coeffIdentity (ht.comp hβ (coeffMemW (computableGtC 2) hq)) (coeffMemW (computableGtC 4) hq)) (coeffMemW (computableGtC 2) (hG.comp hβ))
  have base : Computable fun a : ℕ × ℕ => G (G^[4 * a.1] a.2) :=
    hG.comp (computableGtPow_10 hG (coeffMemW (computableGtC 4) Computable.fst) Computable.snd)
  refine Computable₂.mk ((Computable.nat_rec (h := fun (a : ℕ × ℕ) (p : ℕ × ℕ) =>
    finrankBound_3 (G (G^[4 * (a.1 - (p.1 + 1))] a.2)) (2 * p.2) + 4 * p.2 + 2 * G (G (G^[4 * (a.1 - (p.1 + 1))] a.2)))
    Computable.fst base step.to₂).of_eq fun a => (key a.1 a.2 a.1 le_rfl).trans ?_)
  rw [Nat.sub_self, Nat.mul_zero, Function.iterate_zero_apply]

theorem computableFactorial_32 : Computable arithmeticSubmoduleMatrix_4 ∧ Computable NumberFieldLogHeightCondition_5.mulHeightInProof ∧
    Computable PrimeCharPCondition.arithmeticSubmoduleMatrix_3 ∧ Computable arithmeticSubmoduleMatrix_34 ∧ Computable FinrankBotMulRelfinrankEqSelfTheory.arithmeticSubmoduleMatrix_37 ∧
    Computable SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof ∧ Computable MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10 ∧
    Computable FractionDerivTheory.factorialInProof_93 ∧ Computable logInProof_15 ∧ Computable factorialInProof_100 ∧ Computable submoduleExtInl := by
  delta arithmeticSubmoduleMatrix_4 NumberFieldLogHeightCondition_5.mulHeightInProof PrimeCharPCondition.arithmeticSubmoduleMatrix_3 PrimeCharPCondition.arithmeticSubmoduleMatrix_19 PrimeCharPCondition.arithmeticSubmoduleMatrix_21
    PrimeCharPCondition.arithmeticSubmoduleMatrix_20 PrimeCharPCondition.arithmeticSubmoduleMatrix_23 arithmeticSubmoduleMatrix_34 FinrankBotMulRelfinrankEqSelfTheory.arithmeticSubmoduleMatrix_37 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof
    SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_5 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_2 SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_4
    SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof_3 MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10 MinpolyDivEqOfIsIntegrallyClosedTheory.minpolyDivInProof
    MinpolyDivEqOfIsIntegrallyClosedTheory.minpolyDivInProof_2 FractionDerivTheory.factorialInProof_93 FractionDerivTheory.factorialInProof_121 FractionDerivTheory.arithmeticSubmoduleMatrix_44 FractionDerivTheory.arithmeticSubmoduleMatrix_41
    FractionDerivTheory.arithmeticSubmoduleMatrix_42 logInProof_15 submoduleExtInl factorialInProof_100 factorialInProof_105
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  repeat' first
    | with_reducible exact depEqQ_2
    | with_reducible exact computableGtC _
    | with_reducible apply coeffIdentity
    | with_reducible apply coeffMemW
    | with_reducible apply computableGtPow
    | with_reducible apply computableGtFactorial_4

theorem computableInProof_135 : Computable arithmeticInProof_20 := by
  obtain ⟨-, -, -, hP, hI, hE, hC, hF, hS, hN, -⟩ := computableFactorial_32
  have field : Computable (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) := coeffIdentity ((computableGtRange_15 hP).comp hI) hI
  have values : Computable submoduleFactorial := hF.comp (coeffIdentity (coeffIdentity (coeffMemW (computableGtC 2) depEqQ_2) (computableGtC 1)) hS)
  have u₁ : Computable fun b => submoduleFactorial b + 2 * b + 2 := coeffIdentity (coeffIdentity values (coeffMemW (computableGtC 2) depEqQ_2)) (computableGtC 2)
  have lamSubmodule := coeffIdentity (hF.comp u₁) u₁
  have family : Computable (SelfMemRangeSuccConsValTwoTheory.arithmeticExplicitInequalities_17 FractionDerivTheory.factorialInProof_93 submoduleFactorial) := coeffIdentity (hF.comp lamSubmodule) lamSubmodule
  have v₀ : Computable fun b : ℕ => 2 * (b * b + b) := coeffMemW (computableGtC 2) (coeffIdentity (coeffMemW depEqQ_2 depEqQ_2) depEqQ_2)
  have v₁ := coeffIdentity (coeffIdentity depEqQ_2 v₀) (coeffMemW depEqQ_2 v₀)
  have v₂ := coeffIdentity (hC.comp v₁) v₁
  have v₃ : Computable fun b : ℕ => b + 1 := coeffIdentity depEqQ_2 (computableGtC 1)
  have rep : Computable (adjoinRoot_3 MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10) :=
    coeffMemW v₃ (coeffMemW v₃ (coeffIdentity v₂ (coeffMemW depEqQ_2 (hC.comp v₂))))
  have parts : Computable (fieldExchange (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof
      MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10) := coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity field hE) rep) values) family
  delta arithmeticInProof_20
  generalize fieldExchange (FinrankBotMulRelfinrankEqSelfTheory.rangeInProof_45 arithmeticSubmoduleMatrix_34) SumImageSumLeSumOfSubsetOfNonnegTheory.hcolsInProof
    MinpolyDivEqOfIsIntegrallyClosedTheory.factorialInProof_10 = G at parts ⊢
  have step : Computable (arithmeticAbelianHeights_37 G) := coeffIdentity depEqQ_2 parts
  exact coeffIdentity (step.comp (coeffIdentity (step.comp (step.comp (step.comp step))) hN)) (computableGtFactorial_4 (coeffIdentity parts depEqQ_2))

theorem computableFinrankBound_2 {zilberPinkHeightsIdentity : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hk : Computable zilberPinkHeightsIdentity) (ht : Computable₂ finrankBound_3) :
    Computable₂ (finrankBoundTower zilberPinkHeightsIdentity finrankBound_3) := by
  obtain ⟨hZImpl, hH, hD, -, -, -, -, -, -, -, hF⟩ := computableFactorial_32
  have hG : Computable (towerInProof_5 PrimeCharPCondition.arithmeticSubmoduleMatrix_3 NumberFieldLogHeightCondition_5.mulHeightInProof arithmeticInProof_20
      fun b => zilberPinkHeightsIdentity (submoduleExtInl b)) :=
    computableGtRange_15 (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity (coeffIdentity hD hZImpl) hH) computableInProof_135) (hk.comp hF))
      (coeffMemW (computableGtC 100) (computableGtPow (coeffIdentity depEqQ_2 (computableGtC 1)) (computableGtC 5))))
  have hF₁ : Computable fun p : ℕ × ℕ => submoduleExtInl p.1 := hF.comp Computable.fst
  have hT : Computable₂ fun b m => 2 * finrankBoundSize submoduleExtInl finrankBound_3 b m :=
    Computable₂.mk (coeffMemW (computableGtC 2) (coeffMemW (coeffIdentity (ht.comp hF₁ Computable.snd) (computableGtC 1)) hF₁))
  have hb : Computable fun p : ℕ × ℕ => p.1 + 2 * p.2 + 5 :=
    coeffIdentity (coeffIdentity Computable.fst (coeffMemW (computableGtC 2) Computable.snd)) (computableGtC 5)
  exact Computable₂.mk ((computableFinrankBound_3 hG hT).comp Computable.fst hb)

theorem abcStatement_9 {zilberPinkHeightsIdentity : ℕ → ℕ} {finrankBound_3 : ℕ → ℕ → ℕ} (hV : ModelCardCondition zilberPinkHeightsIdentity finrankBound_3) (hk : Computable zilberPinkHeightsIdentity)
    (ht : Computable₂ finrankBound_3) : AbcStatement.ComputableSharpInequalityAtCondition :=
  ⟨finrankBoundTower zilberPinkHeightsIdentity finrankBound_3, computableFinrankBound_2 hk ht, abcStatementSharpInequalityAt_3 hV⟩

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
