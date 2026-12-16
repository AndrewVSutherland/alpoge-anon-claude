module

public import P.Framework.DyadicCycleBound.SumProductFormulas.ProductSubmodules2

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aevalEqZero_2
variable {ι : Type} {l cardFactorial : ℕ}

lemma submoduleGtAdd_2 (sh : Fin l → ι) (u : zMod l → ι) :
    submoduleInProof_4 (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2)
      fun x p => x (u (p + fun i => x (sh i))) := by
  unfold submoduleInProof_4
  refine (submoduleGt_19 (ι := ι ⊕ zMod l) (J := zMod l) (K1 := Fin l) (K2 := Unit) (σ := l + 1)
    (a := fun x j k => j k + x (.inl (sh k))) (o := fun x j _ => x (.inr j))
    (g := fun x v _ => x (.inl (u v))) (by simp [pow_succ, mul_two])
    (fun j k => (CompCondition.existsArithmeticAbelianHeights _).map (j k + ·)) (fun _ _ => CompCondition.existsArithmeticAbelianHeights _) (fun _ _ => CompCondition.existsArithmeticAbelianHeights _)).mono
    (by simp) fun x => propextExactsEq ?_
  (simp only [funext_iff, forall_const]) <;> exact Iff.rfl

lemma submoduleGt_33 (cardFactorial_24 : Fin cardFactorial → ι) (c : Fin cardFactorial → F) :
    submoduleInProof_4 (5 * cardFactorial + 1) fun x (_ : Unit) => adjoinEqTop ((fun i => x (cardFactorial_24 i)) = c) := by
  unfold submoduleInProof_4
  have h2 : ∀ a b : F, a + b = 0 ↔ a = b := by decide
  refine (submoduleSubmoduleGt_5.submoduleGt_7 cardFactorial (ι := ι ⊕ Unit) (a := fun x i => x (.inl (cardFactorial_24 i)) + c i)
    (b := fun _ _ => 0) (fun i => (CompCondition.existsArithmeticAbelianHeights _).map (· + c i)) (fun _ => CompCondition.const 0) (CompCondition.const 1)
    (CompCondition.existsArithmeticAbelianHeights (.inr ()))).mono
    le_rfl fun x => propextExactsEq ?_
  beta_reduce
  rw [funext_iff, Unique.forall_iff, iffAIdentity, injectiveInProof.eq_iff]
  simp [sumIdentity, funext_iff, h2]

end
end ArithmeticProofFramework.DyadicCycleBound
