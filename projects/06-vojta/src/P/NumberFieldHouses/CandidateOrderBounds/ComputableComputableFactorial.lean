import P.NumberFieldHouses.CandidateOrderBounds.ComputableRangeCondition
import P.AbcPolynomialMethod.AbcNullCertificates.ComputableFactorial

namespace Arithmetic.AllDegreesForm.BinaryForms
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCondition

namespace ComputableRangeCondition

theorem computableGtA : Computable fun n : ℕ => n :=
  Computable.id

theorem computableGt_6 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n :=
  (Primrec.nat_add.to_comp : Computable₂ ((· + ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computableGt_5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n :=
  (Primrec.nat_mul.to_comp : Computable₂ ((· * ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computableGtSearchProcedure {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n - g n :=
  (Primrec.nat_sub.to_comp : Computable₂ ((· - ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem computableGt_118 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n / g n :=
  (Primrec.nat_div.to_comp : Computable₂ ((· / ·) : ℕ → ℕ → ℕ)).comp hf hg

theorem primrecInProof : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem computableGt_7 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n :=
  primrecInProof.to_comp.comp hf hg

theorem primrecFactorial : Primrec Nat.factorial := by
  have hstepImpl : Primrec₂ fun (k acc : ℕ) => (k + 1) * acc :=
    Primrec.nat_mul.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 1)) Primrec₂.right
  refine (Primrec.nat_rec₁ 1 hstepImpl).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

theorem computableGtFactorial_2 {f : ℕ → ℕ} (hf : Computable f) : Computable fun n => (f n).factorial :=
  primrecFactorial.to_comp.comp hf

end ComputableRangeCondition

open ComputableRangeCondition in
theorem computableComputableFactorial : ComputableRangeCondition := by
  intro B hB
  have hD := computableInProof_13 3
  have hK := computableFactorial_15 3
  simp only [rangeInProof_24, factorialInProof_48, maxCandidateOrder_2, arithmeticAllDegreesForm_5, arithmeticAbelianHeights_8, cardInProof, cardMaxCandidateOrder, maxCandidateOrder, submoduleMaxBeta, submoduleMaxBeta_2,
    submoduleInProof_77, submoduleMaxBeta_4, totalDegreeNatDegree, submoduleMaxBeta_3, submoduleMaxBeta_5, modularFormCard.submoduleInProof_26, constantHConstantC, arithmeticAllDegreesForm_9, E.constantH, E.constantC, ConstantTuple.constantSizeC]
  repeat' with_reducible first
    | exact Computable.const _
    | exact computableGtA
    | apply computableGtFactorial_2
    | apply computableGt_6
    | apply computableGt_5
    | apply computableGtSearchProcedure
    | apply computableGt_118
    | apply computableGt_7
    | apply Computable.comp hB
    | apply Computable.comp hD
    | apply Computable.comp hK

end Arithmetic.AllDegreesForm.BinaryForms
