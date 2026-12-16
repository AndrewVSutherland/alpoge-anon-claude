module
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ComputableCondition3
public import P.ExplicitAbcCorollaries.PowerFreeValueCounts.ArithmeticSubmoduleMatrix

@[expose] public section

namespace Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl

namespace ComputableCondition_106

variable {α : Type*} [Primcodable α]

theorem computableGt_5 : Computable₂ fun a b : ℕ => a * b := Primrec.nat_mul.to_comp

theorem computableGt_6 : Computable₂ fun a b : ℕ => a + b := Primrec.nat_add.to_comp

theorem computableGt_7 : Computable₂ fun a n : ℕ => a ^ n := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.primrecInProof.to_comp

theorem computableGtFactorial_2 : Computable Nat.factorial := Arithmetic.WittVectorMethod.ExplicitInequalitiesImpl.primrecFactorial.to_comp

theorem computableGt_156 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) {d H j : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hj : Computable j) :
    Computable fun a => arithmeticExplicitInequalities_4 T (d a) (H a) (j a) := by
  have hT' : Computable fun a => T (d a + 1) (j a) :=
    hT.comp (computableGt_6.comp hd (Computable.const 1)) hj
  have h : Computable fun a => 3 ^ (d a * T (d a + 1) (j a) * (1 + H a)) :=
    computableGt_7.comp (Computable.const 3)
      (computableGt_5.comp (computableGt_5.comp hd hT') (computableGt_6.comp (Computable.const 1) hH))
  exact h.of_eq fun _ => rfl

theorem computableInProof_103 {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable₂ (factorialInProof_60 T) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
  have h : Computable fun p : ℕ × ℕ =>
      arithmeticExplicitInequalities_4 T p.1 (Nat.factorial (p.1 + 1)) p.2 + 1 :=
    computableGt_6.comp
      (computableGt_156 hT hk
        (computableGtFactorial_2.comp (computableGt_6.comp hk (Computable.const 1))) Computable.snd)
      (Computable.const 1)
  exact h.of_eq fun _ => rfl

end ComputableCondition_106

open ComputableCondition_106 in
theorem computableCondition_54 : ComputableCondition_106 := by
  intro T hT
  have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hj : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
  have aevalEqEvalEval := computableGt_156 hT hd hH hj
  have hshift := computableInProof_103 hT
  refine ⟨aevalEqEvalEval, hshift, ?_, ?_⟩
  · have hk : Computable fun p : ℕ × ℕ => p.1 := Computable.fst
    have h : Computable fun p : ℕ × ℕ =>
        factorialInProof_60 T p.1 (2 * p.2 + 1) ^ 2 * (p.1 + 1) ^ (2 * p.1) :=
      computableGt_5.comp
        (computableGt_7.comp
          (hshift.comp hk
            (computableGt_6.comp (computableGt_5.comp (Computable.const 2) Computable.snd)
              (Computable.const 1)))
          (Computable.const 2))
        (computableGt_7.comp (computableGt_6.comp hk (Computable.const 1))
          (computableGt_5.comp (Computable.const 2) hk))
    exact h.of_eq fun _ => rfl
  · have h : Computable fun x : ℕ × ℕ × ℕ =>
        (x.1 + 1) * x.2.1 * arithmeticExplicitInequalities_4 T x.1 x.2.1 x.2.2 :=
      computableGt_5.comp
        (computableGt_5.comp (computableGt_6.comp hd (Computable.const 1)) hH) aevalEqEvalEval
    exact h.of_eq fun _ => rfl

end Arithmetic.IntegerAbcCorollaries.ExplicitInequalitiesImpl
