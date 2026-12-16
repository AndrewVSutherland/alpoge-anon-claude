import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.CoeffMemW
import P.EffectiveAbelianVarieties.ThetaCharacteristics.SymOne

namespace submoduleInProof_12.H

open NumberField AlgebraicNumberSetting AllData Matrix Complex

def subgroupEquiv_3 (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem MvPolynomialValuationCondition.comapIffValuation_2 (h : MvPolynomialValuationCondition f) : subgroupEquiv_3 f := ⟨h.1, h.2.1⟩

theorem subgroupEquivGtK (k : ℕ) : subgroupEquiv_3 fun _ => k := ⟨.const _, monotone_const⟩

theorem subgroupEquivGtN : subgroupEquiv_3 fun n => n := ⟨.id, monotone_id⟩

theorem subgroupEquiv_3.add (h : subgroupEquiv_3 f) (k : subgroupEquiv_3 g) : subgroupEquiv_3 fun n => f n + g n := ⟨FinprodEqOneOfForallEqOneSqrtLeIffTheory.coeffIdentity h.1 k.1, h.2.add k.2⟩

theorem subgroupEquiv_3.mul (h : subgroupEquiv_3 f) (k : subgroupEquiv_3 g) : subgroupEquiv_3 fun n => f n * g n :=
  ⟨FinprodEqOneOfForallEqOneSqrtLeIffTheory.coeffMemW h.1 k.1, fun _ _ e => Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem subgroupEquiv_3.pow (h : subgroupEquiv_3 f) (k : subgroupEquiv_3 g) : subgroupEquiv_3 fun n => (f n + 1) ^ g n :=
  ⟨FinprodEqOneOfForallEqOneSqrtLeIffTheory.computableGtPow (FinprodEqOneOfForallEqOneSqrtLeIffTheory.coeffIdentity h.1 (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (k.2 e))⟩

theorem subgroupEquiv_3.comp (h : subgroupEquiv_3 f) (k : subgroupEquiv_3 g) : subgroupEquiv_3 fun n => f (g n) := ⟨h.1.comp k.1, h.2.comp k.2⟩

theorem MvPolynomialValuationCondition.at (h : MvPolynomialValuationCondition f) (k : subgroupEquiv_3 g) : subgroupEquiv_3 fun n => f (g n) := h.comapIffValuation_2.comp k

theorem subgroupEquiv_3.cbImpl (h : subgroupEquiv_3 f) (k : ∀ n, n < f n) : MvPolynomialValuationCondition f := ⟨h.1, h.2, k⟩

theorem subgroupEquiv_3.addGt_14 (h : subgroupEquiv_3 f) : MvPolynomialValuationCondition fun n => f n + n + 1 :=
  ((h.add subgroupEquivGtN).add (subgroupEquivGtK 1)).cbImpl fun n => by omega

variable {L : snocLast} [NumberField L] {m n : ℕ}
end submoduleInProof_12.H
