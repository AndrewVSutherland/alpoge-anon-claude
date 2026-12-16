module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

namespace ComputableCondition_86

theorem computableGtAdd_15 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun p : ℕ × ℕ => T (p.1 + 1) p.2 :=
  hT.comp (Primrec.succ.to_comp.comp Computable.fst) Computable.snd

theorem computableInProof_140 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (arithmeticExplicitInequalities_5 T) := by
  have hq : Computable fun p : ℕ × ℕ => 3 * p.1 :=
    (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst).to_comp
  exact Primrec.nat_mul.to_comp.comp hq (computableGtAdd_15 hT)

theorem computableInProof_114 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (arithmeticExplicitInequalities_12 T) :=
  hT.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)).to_comp
    (Computable.const 3)

end ComputableCondition_86

open ComputableCondition_86 in
theorem computableCondition_75 : ComputableCondition_86 := fun _ hT =>
  ⟨computableInProof_140 hT, computableInProof_114 hT⟩

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
