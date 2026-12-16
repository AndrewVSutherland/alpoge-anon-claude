module

public import P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import P.Framework.TensorValuations.DyadicCycleApproximation.EdgeSignType
import P.Framework.TensorValuations.DyadicCycleApproximation.ToFunEn

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory

variable {V P Y : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [Fintype Y]
  [DecidableEq Y]

def filterInProof_3 (π : Equiv.Perm V) (Y : Type) [DecidableEq Y] (x : V → Y × Y) : ℚ :=
  if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0

theorem filterGt_4 (π : Equiv.Perm V) :
    MaxCondition (filterInProof_3 π Y) (logIdentity (fun v b => cond b (π v) v) fun _ => Y) := by
  refine MaxCondition.intermediateFieldGt (fun v x => if π v = v → x.2 = x.1 then 1 else 0)
    (fun v x e => if e = v then x.2 else x.1) fun x => ?_
  simp only [filterInProof_3, logIdentity, cond_false, cond_true, if_pos, Int.cast_ite, Int.cast_one,
    Int.cast_zero, Fintype.prod_boole, ite_zero_mul_ite_zero, mul_one]
  congr 1
  grind

omit [DecidableEq V] [Fintype Y] in
theorem filterIdentity_9 (π : Equiv.Perm V) {W : Type} [DecidableEq W] {n : ℕ} (e : W ≃ (Fin n → Y))
    (x : V → W × W) :
    tensorPower n (filterInProof_3 π Y) (fun v i => (e (x v).1 i, e (x v).2 i)) = filterInProof_3 π W x := by
  simp only [tensorPower, filterInProof_3, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun h v => e.injective (funext fun i => h i v), fun h i v => by rw [h v]⟩

omit [DecidableEq V] in
theorem minBound_4 (π : Equiv.Perm V) (S : V → Prop) [DecidablePred S] :
    #{v | ¬ (S v ↔ S (π v))} ≤ 2 * min #{v | S v} #{v | ¬ S v} := by
  classical
  have key (T : V → Prop) [DecidablePred T] : #{v | ¬ (T v ↔ T (π v))} ≤ 2 * #{v | T v} := by
    have hc : #{v | T (π v)} = #{v | T v} := card_equiv π (by simp)
    refine (card_le_card fun v hvImpl => ?_).trans ((card_union_le {v | T v} {v | T (π v)}).trans ?_)
    · simp at hvImpl ⊢; tauto
    · omega
  have h1 := key S
  have h2 := key fun v => ¬ S v
  simp only [not_iff_not] at h2
  omega

theorem filterInProof_22 {O : MemConstMaxMaxData} (h : ¬ MaxCondition_2 O) [Nonempty V] (en : P → Bool → V) {β : ℕ}
    (hexpImpl : ∀ (S : V → Prop) [DecidablePred S],
      β * min #{u | S u} #{u | ¬ S u} ≤ 2 * #{p | ¬ (S (en p false) ↔ S (en p true))})
    (π : Equiv.Perm V) :
    MemExpCondition O (filterInProof_3 π (Fin (2 ^ β))) (edgeInProof en (Fin (2 ^ 4))) := by
  refine MemExpCondition.expBound_12 integralInProof_13 valueNeZero_144 fun F hF => ?_
  have hc := sumLeEn h (fun v b => cond b (π v) v) en (fun _ => (β : ℝ)) (fun _ => 4)
    (fun S _ => ?_) F hF
  · have h1 := F.finrankBound (filterGt_4 (Y := Fin (2 ^ β)) π).finrankBound id
    have h2 := F.finrankBound (logIdentityGt (en := en) (Y := Fin (2 ^ 4))).finrankBound id
    rw [F.logIdentity] at h1 h2
    simp only [← sum_mul, ← mul_sum, id, cond_false, cond_true, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow] at h1 h2 hc
    nlinarith [Real.log_nonneg one_le_two]
  · simp only [sum_const, nsmul_eq_mul, cond_false, cond_true]
    norm_cast
    nlinarith [minBound_4 π S, hexpImpl S]

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.UnusedVariablesUnusedSectionVarsTheory
