module
public import P.SzpiroConjecture.DiophantineCorollaries.CorollariesCondition
public import P.SzpiroConjecture.ExplicitConstants.PrimrecToComp

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computableGt_6 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computableGt_5 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computableGt_199 : Computable fun p : ℕ × ℕ => maxRangeFactorial p.1 :=
  primrecToComp_4.1.comp Computable.fst

private theorem computableInProof_92 : Computable₂ integralMultipleIndexBound :=
  show Computable fun p : ℕ × ℕ => (p.2 + corollariesInProof_13) * maxRangeFactorial p.1 from
    computableGt_5 (computableGt_6 Computable.snd (Computable.const _)) computableGt_199

private theorem computableInProof_141 : Computable₂ sIntegralMultipleConstant :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + corollariesInProof_13) * maxRangeFactorial p.1 from
    computableGt_5
      (computableGt_6 (computableGt_5 (Computable.const 7) Computable.snd) (Computable.const _))
      computableGt_199

private theorem computableInProof_72 : Computable₂ primitiveDivisorThreshold :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * maxRangeFactorial p.1 * (2 * p.2 + 20) + 1) + 1 from
    computableGt_6 (computableGt_5 (Computable.const 2)
      (computableGt_6 (computableGt_5 (computableGt_5 (Computable.const 8)
        computableGt_199)
        (computableGt_6 (computableGt_5 (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem computableCondition_144 : ComputableCondition_98 :=
  ⟨computableInProof_92, computableInProof_141,
    computableInProof_72⟩

end Corollaries
