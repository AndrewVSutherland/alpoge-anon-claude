module
public import P.ExplicitAbcCorollaries.PrimrecConstants.ComputableCondition4

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace ComputableCondition_97

theorem computableGtAdd_14 (a b : ℕ) : Computable fun j : ℕ => a * j + b :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const a) Primrec.id)
    (Primrec.const b)).to_comp

theorem computableGtMul_5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun j => f j * g j :=
  Primrec.nat_mul.to_comp.comp hf hg

end ComputableCondition_97

open ComputableCondition_97 in
theorem computableConst_3 : ComputableCondition_97 := by
  intro K hK
  have hk : Computable fun j : ℕ => K (5 * j + 4) := hK.comp (computableGtAdd_14 5 4)
  have hk2Impl : Computable fun j : ℕ => K (5 * j + 4) * K (5 * j + 4) := computableGtMul_5 hk hk
  have hPowLeT_2 := computableGtMul_5 hk2Impl hk2Impl
  have h := computableGtMul_5 (computableGtMul_5 (Computable.const 16) hPowLeT_2) (computableGtAdd_14 10 11)
  refine h.of_eq fun j => ?_
  simp only [arithmeticExplicitInequalities_14]
  ring

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
