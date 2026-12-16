module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition

@[expose] public section

namespace Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl

namespace ComputableCondition_77

theorem computableGt_125 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_12 T x.1 :=
  hT.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.fst)
    (Primrec.const 1)).to_comp (Computable.const 3)

theorem computableGtAdd_22 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => 8 * x.1 * (arithmeticExplicitInequalities_12 T x.1 + 1) :=
  Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.comp (Primrec.const 8) Primrec.fst).to_comp
    (Computable.succ.comp (computableGt_125 hT))

theorem computableGt_244 (hB : ComputableCondition_68) {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable fun x : ℕ × ℕ × ℕ => arithmeticExplicitInequalities_20 x.1 x.2.1 (arithmeticExplicitInequalities_12 T x.1) := by
  have hg : Computable fun x : ℕ × ℕ × ℕ => (x.1, x.2.1, arithmeticExplicitInequalities_12 T x.1) :=
    Computable.fst.pair ((Computable.fst.comp Computable.snd).pair (computableGt_125 hT))
  exact Computable.of_eq (hB.comp hg) fun _ => rfl

end ComputableCondition_77

open ComputableCondition_77 in
theorem computableCondition_33 :
    ∀ (_ : ComputableCondition_50) (_ : ComputableCondition_68), ComputableCondition_77 := by
  intro hS hB T hT
  exact (hS.comp (Computable.fst.pair ((Computable.fst.comp Computable.snd).pair
    ((Computable.snd.comp Computable.snd).pair ((computableGtAdd_22 hT).pair (computableGt_244 hB hT)))))).of_eq
    fun _ => rfl

end Arithmetic.PolynomialAbcCorollaries.ExplicitInequalitiesImpl
