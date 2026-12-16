import P.EffectiveAbelianVarieties.TraceHeightBounds.NameLevel
import P.EffectiveAbelianVarieties.TraceHeightBounds.LtOfLtOfLeUnfold

namespace ExplicitAbelianVarieties

open IsWeightedHomogeneousLogHeightTheory

def factorialInProof_184 (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (sumRangeBound e C g N (factorialInProof_87 g k N d) + 1) * factorialInProof_87 g k N d

def NatAbsComputableCondition : Prop :=
  (∀ e C, (MvPolynomialCardCondition_3 e C → ∀ g k N n, FactorialCondition_6 g N →
      NumberFieldRingHomCondition_2 g k N n (factorialRange_5 e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => factorialRange_5 e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, FactorialCondition_6 g N → (∀ t ≤ factorialInProof_87 g k N d, MvPolynomialCardCondition_16 t (e t) (C t)) →
      NumberFieldRingHomCondition_2 g k N d (factorialInProof_184 e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => factorialInProof_184 e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem levelFunProp : NatAbsComputableCondition := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => factorialRangeBound h level k n, fun he hC =>
    computableGtFactorialRange he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => factorialInProof_146 level fun _ _ L _ _ _ _ o η deg _ algebraMapGt _ =>
      ((ltOfLtOfLeUnfold_5 e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial algebraMapGt,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => factorialInProof_87 x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold factorialInProof_87
    fun_prop
  exact ComputableAlgebraicNumbers.affineHeightIdeal.mul (ComputableAlgebraicNumbers.affineHeightIdeal.add (computableGt_26 (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end ExplicitAbelianVarieties
