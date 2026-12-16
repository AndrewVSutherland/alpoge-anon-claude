module

public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.SInfIntegral

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def SInfDataProtectedConditionCondition (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : SInfData V, ProtectedCondition w.evalEqSum T

namespace SInfDataProtectedConditionCondition

theorem evalEqSum (z : SInfData V) : SInfDataProtectedConditionCondition z.evalEqSum := ⟨z, MaxCondition.reflImpl _, MaxCondition.reflImpl _⟩

theorem congr (h : SInfDataProtectedConditionCondition S) (e : ProtectedCondition S T) : SInfDataProtectedConditionCondition T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem lamNeZero (h : SInfDataProtectedConditionCondition T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.finrankBound.lamNeZero w.valueNeZero_31

theorem valuationLeMul (h : SInfDataProtectedConditionCondition T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.valuationLeMul w.valuationLeMul

private theorem sumEqSubmodule {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    SInfDataProtectedConditionCondition (integralInProof (X := fun i _ => Fin (n i + 1)) fun i => equalityTensor (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, ProtectedCondition.of_isomorphic
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem integralInProof {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, SInfDataProtectedConditionCondition (T i)) :
    SInfDataProtectedConditionCondition (integralInProof T) := by
  choose w hw using h
  refine ((sumEqSubmodule (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (ProtectedCondition.of_isomorphic (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨MaxCondition.integralInProof fun i => (hw i).1, MaxCondition.integralInProof fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem finrankEqSubmodule (h : SInfDataProtectedConditionCondition T) (n : ℕ) : SInfDataProtectedConditionCondition (tensorPower n T) :=
  SInfDataProtectedConditionCondition.integralInProof fun _ => h

protected theorem kroneckerMapEqTrace (hS : SInfDataProtectedConditionCondition S) (hT : SInfDataProtectedConditionCondition T) : SInfDataProtectedConditionCondition (tensorKroneckerProduct S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (SInfDataProtectedConditionCondition.integralInProof (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨MaxCondition.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      MaxCondition.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [integralInProof, Fintype.prod_bool]; rfl⟩

protected theorem existsEqSuccOfNeZeroCardNeZero {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    SInfDataProtectedConditionCondition (equalityTensor (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((SInfDataProtectedConditionCondition.evalEqSum ⟨1, fun _ => S, fun _ => n⟩).congr
    (singleIdentity_10 (equalityTensor (A := Fin (n + 1)) S))).congr
    ⟨embeddingNonemptyOfCardLe S ?_, embeddingNonemptyOfCardLe S ?_⟩ <;> simp [hn]

end SInfDataProtectedConditionCondition
end ArithmeticProofFramework.FlatRealization
